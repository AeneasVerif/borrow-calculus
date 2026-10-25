module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyCapabilities

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem env_chain_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {n : Nat} {Ωs : List BC.Env} (hlen : Ωs.length = n + 1)
    (hzero : ∀ p ∈ Ωs[0].bindings, p.2.WellFormedV D Δ)
    (hstep : ∀ k (hk : k < n),
      (∀ p ∈ Ωs[k].bindings, p.2.WellFormedV D Δ) →
      ∀ p ∈ Ωs[k + 1].bindings, p.2.WellFormedV D Δ) :
    ∀ k (hk : k ≤ n), ∀ p ∈ Ωs[k].bindings, p.2.WellFormedV D Δ := by
  intro k
  induction k with
  | zero => intro hk; exact hzero
  | succ k ih => intro hk; exact hstep k (by omega) (ih (by omega))

/-- Transport the actual operand derivation and derive, rather than assume,
well-formedness of its result and every intermediate source environment. The
environments are transported exactly; the result only approximates the
instantiated generic result (`CopyApprox`): a copy of a value of a copy-selected
type variable copies its instantiation. -/
theorem evalOp_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Ω Ω' : BC.Env} {op : BC.Operand} {τ : BC.Value}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hwf : ∀ υ : BC.Value, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hmove : ∀ υ : BC.Value, υ.isMoveable D Δ_d → (υ.subst σ).isMoveable D Δ)
    (hcopy : ∀ υ υ', BC.Copy D Δ_d υ υ' →
      ∃ υ_a, BC.Copy D Δ (υ.subst σ) υ_a ∧ CopyApprox D Δ Γ υ_a (υ'.subst σ))
    (h : BC.EvalOp D Δ_d Ξ Ω op τ Ω') :
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_d) →
    ∃ τ_a, BC.EvalOp D Δ Γ (substEnv σ Ω) (op.subst σ) τ_a (substEnv σ Ω') ∧
      CopyApprox D Δ Γ τ_a (τ.subst σ) ∧
      τ.WellFormedV D Δ_d ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_d := by
  have hL : σ.lft = σ.applyLft := by rfl
  induction h with
  | move hop ha hmv hwrite =>
      subst hop
      intro hw
      have hτ := envAccess_wellFormed hw ha
      refine ⟨_, ?_, .refl rfl, hτ, envWrite_wellFormed hD hwrite (envAccess_read ha) hw
        (.bot rfl (.refl rfl))⟩
      simp only [BC.Operand.subst]
      exact .move rfl (by simpa only [substCapa] using envAccess_subst hm hlive ha)
        (hmove _ hmv) (by simpa only [BC.Value.subst] using envWrite_subst hwrite)
  | copy hop ha hc he =>
      subst hop; subst he
      intro hw
      obtain ⟨τ_a, hc_a, happrox⟩ := hcopy _ _ hc
      refine ⟨τ_a, ?_, happrox, copy_wellFormed hc (envAccess_wellFormed hw ha), hw⟩
      simp only [BC.Operand.subst]
      exact .copy rfl (by simpa only [substCapa] using envAccess_subst hm hlive ha)
        hc_a rfl
  | lit hop hτ he =>
      subst hop; subst hτ; subst he
      intro hw
      refine ⟨_, ?_, .refl rfl, ?_, hw⟩
      · simp only [BC.Operand.subst, BC.Literal.Val.toType, BC.Value.subst]
        exact .lit rfl rfl rfl
      · exact ⟨trivial, by simp only [BC.Literal.Val.toType, BC.Value.WellFormedL]⟩
  | literalValue hop hτ he =>
      subst hop; subst hτ; subst he
      intro hw
      refine ⟨_, ?_, .refl rfl, ?_, hw⟩
      · simp only [BC.Operand.subst, BC.Value.subst]
        exact .literalValue rfl rfl rfl
      · exact ⟨trivial, by simp only [BC.Value.WellFormedL]⟩
  | tuple hop hτ henv hzero hlast htypes hs ih =>
      subst hop; subst hτ
      rename_i Ω Ω' ops τs Ωs
      intro hw
      have hstates := env_chain_wellFormed henv (hzero ▸ hw)
        (fun k hk hprev => (ih k hk hprev).choose_spec.2.2.2)
      have hvals : ∀ υ ∈ τs, υ.WellFormedV D Δ_d := by
        intro υ hυ
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
        exact (ih k (by omega) (hstates k (by omega))).choose_spec.2.2.1
      have htup : (BC.Value.tuple τs).WellFormedV D Δ_d :=
        BC.Value.WellFormedV.tuple_iff.mpr hvals
      classical
      let τs_a : List BC.Value := List.ofFn fun i : Fin ops.length =>
        (ih i.val i.isLt (hstates i.val (by omega))).choose
      refine ⟨.tuple τs_a, ?_, ?_, htup, hlast ▸ hstates ops.length (by omega)⟩
      · simp only [BC.Operand.subst]
        refine .tuple (Ωs := Ωs.map (substEnv σ)) rfl rfl
          (by simpa using henv) ?_ ?_ (by simp [τs_a]) ?_
        · simpa only [List.getElem_map] using congrArg (substEnv σ) hzero
        · simpa only [List.getElem_map, List.length_map] using congrArg (substEnv σ) hlast
        · intro k hk
          have hk' : k < ops.length := by simpa using hk
          simpa [τs_a] using
            (ih k hk' (hstates k (by omega))).choose_spec.1
      · simp only [BC.Value.subst]
        refine .tuple rfl rfl (by simp [τs_a, htypes]) fun k hk => ?_
        have hk' : k < ops.length := by simpa [τs_a] using hk
        simpa [τs_a] using (ih k hk' (hstates k (by omega))).choose_spec.2.1
  | cons hop hτ hd hn hα hty hαlive hargsWF
      henv hzero hlast htypes hs hf hlenf hcompat ih =>
      subst hop; subst hτ
      rename_i Ω Ω' T n αs τargs ops υs τf Ωs T_d
      intro hw
      have hstates := env_chain_wellFormed henv (hzero ▸ hw)
        (fun k hk hprev => (ih k hk hprev).choose_spec.2.2.2)
      have hvals : ∀ υ ∈ υs, υ.WellFormedV D Δ_d := by
        intro υ hυ
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
        exact (ih k (by omega) (hstates k (by omega))).choose_spec.2.2.1
      have hfields : ∀ k (hk : k < υs.length), τf[k].WellFormedL D Δ_d := by
        intro k hk
        exact ((hcompat k hk).wellFormedL_iff hD
            (((hcompat k hk).closed_iff hD).mpr (hvals _ (List.getElem_mem hk)).1)).mpr
            (hvals _ (List.getElem_mem hk)).toL
      classical
      let υs_a : List BC.Value := List.ofFn fun i : Fin ops.length =>
        (ih i.val i.isLt (hstates i.val (by omega))).choose
      have hspec : ∀ k (hk : k < ops.length),
          BC.EvalOp D Δ Γ (substEnv σ Ωs[k]) (ops[k].subst σ)
            (ih k hk (hstates k (by omega))).choose (substEnv σ Ωs[k + 1]) ∧
          CopyApprox D Δ Γ (ih k hk (hstates k (by omega))).choose (υs[k].subst σ) :=
        fun k hk => ⟨(ih k hk (hstates k (by omega))).choose_spec.1,
          (ih k hk (hstates k (by omega))).choose_spec.2.1⟩
      have hcompat_a : ∀ k (hk : k < ops.length),
          BC.Compat D (τf[k].subst σ) (ih k hk (hstates k (by omega))).choose := by
        intro k hk
        have hk' : k < υs.length := by omega
        have hwv := hvals _ (List.getElem_mem hk')
        have hc₀ := compat_subst_wfl hD (substClosed_of_wellFormed hwf) (hfields k hk')
          hwv.toL (hcompat k hk')
        exact hc₀.trans ((hspec k hk).2.wellFormed_compat (hwf _ hwv.toWF).toV).2
      refine ⟨.cons T n (τargs.map (BC.Value.subst σ)) υs_a, ?_, ?_, ?_,
        hlast ▸ hstates ops.length (by omega)⟩
      · simp only [BC.Operand.subst, hL]
        refine .cons (Ωs := Ωs.map (substEnv σ)) (τf := τf.map (BC.Value.subst σ))
          (υs := υs_a)
          rfl rfl
          hd hn (by simpa using hα) (by simpa using hty) ?_ ?_
          (by simpa using henv) ?_ ?_ (by simp [υs_a]) ?_ ?_
          (by simp [υs_a]; omega) ?_
        · intro α ha
          obtain ⟨β, hb, rfl⟩ := List.mem_map.mp ha
          exact hlive β (hαlive β hb)
        · intro υ hυ
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hυ
          exact hwf v (hargsWF v hv)
        · simpa only [List.getElem_map] using congrArg (substEnv σ) hzero
        · simpa only [List.getElem_map, List.length_map] using congrArg (substEnv σ) hlast
        · intro k hk
          have hk' : k < ops.length := by simpa using hk
          simpa [υs_a] using (hspec k hk').1
        · rw [← hf, fieldTypes_subst (σ := σ) (n := n) hD hd (Nat.le_of_eq hty), List.map_map,
            List.map_map]
          rfl
        · intro k hk
          have hk' : k < ops.length := by simpa [υs_a] using hk
          simpa [υs_a] using hcompat_a k hk'
      · simp only [BC.Value.subst]
        refine .cons rfl rfl (by simp [υs_a, htypes]) fun k hk => ?_
        have hk' : k < ops.length := by simpa [υs_a] using hk
        simpa [υs_a] using (hspec k hk').2
      · have hfold : BC.Compat D (.cons T n τargs υs)
            (.adt T ((αs.map some).map BC.LftVar.ofOpt) τargs) := by
          exact .consAdt rfl rfl hd (by simpa using hα.symm) rfl
            (fun j hj => .refl rfl) hn hf hlenf (fun k hk => (hcompat k hk).symm)
        have hconsC : (BC.Value.cons T n τargs υs).Closed :=
          ⟨BC.Values.LC_iff.mpr (fun v hv => (hargsWF v hv).closed),
            BC.Values.LC_iff.mpr (fun υ hυ => (hvals υ hυ).1)⟩
        refine ⟨hconsC, ?_⟩
        apply (hfold.wellFormedL_iff hD hconsC).mpr
        simp only [BC.Value.WellFormedL]
        exact ⟨⟨T_d, hd, by simpa using hα, hty⟩, fun v hv => (hargsWF v hv).toL⟩

end BorrowCheck.LLBCA.Call

end
