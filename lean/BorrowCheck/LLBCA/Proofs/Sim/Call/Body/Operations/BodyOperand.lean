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
well-formedness of its result and every intermediate source environment. -/
theorem evalOp_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Ω Ω' : BC.Env} {op : BC.Operand} {τ : BC.Value}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hwf : ∀ υ : BC.Value, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hmove : ∀ υ : BC.Value, υ.isMoveable D Δ_d → (υ.subst σ).isMoveable D Δ)
    (hcopy : ∀ υ υ', BC.Copy Δ_d υ υ' → BC.Copy Δ (υ.subst σ) (υ'.subst σ))
    (h : BC.EvalOp D Δ_d Ξ Ω op τ Ω') :
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_d) →
    BC.EvalOp D Δ Γ (substEnv σ Ω) (op.subst σ) (τ.subst σ) (substEnv σ Ω') ∧
      τ.WellFormedV D Δ_d ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_d := by
  have hL : σ.lft = σ.applyLft := by rfl
  induction h with
  | move hop ha hmv hwrite =>
      subst hop
      intro hw
      have hτ := envAccess_wellFormed hw ha
      refine ⟨?_, hτ, envWrite_wellFormed hD hwrite (envAccess_read ha) hw
        (.bot rfl (.refl rfl)) (BC.Value.WellFormedCS.bot_iff.mpr hτ.toCS)⟩
      simp only [BC.Operand.subst]
      exact .move rfl (by simpa only [substCapa] using envAccess_subst hm hlive ha)
        (hmove _ hmv) (by simpa only [BC.Value.subst] using envWrite_subst hwrite)
  | copy hop ha hc he =>
      subst hop; subst he
      intro hw
      refine ⟨?_, copy_wellFormed hc (envAccess_wellFormed hw ha), hw⟩
      simp only [BC.Operand.subst]
      exact .copy rfl (by simpa only [substCapa] using envAccess_subst hm hlive ha)
        (hcopy _ _ hc) rfl
  | lit hop hτ he =>
      subst hop; subst hτ; subst he
      intro hw
      refine ⟨?_, ?_, hw⟩
      · simp only [BC.Operand.subst, BC.Literal.Val.toType, BC.Value.subst]
        exact .lit rfl rfl rfl
      · exact ⟨trivial, by simp only [BC.Literal.Val.toType, BC.Value.WellFormedL],
          by simp only [BC.Literal.Val.toType, BC.Value.WellFormedCS.lit_iff]⟩
  | literalValue hop hτ he =>
      subst hop; subst hτ; subst he
      intro hw
      refine ⟨?_, ?_, hw⟩
      · simp only [BC.Operand.subst, BC.Value.subst]
        exact .literalValue rfl rfl rfl
      · exact ⟨trivial, by simp only [BC.Value.WellFormedL],
          by simp only [BC.Value.WellFormedCS.lit_iff]⟩
  | tuple hop hτ henv hzero hlast htypes hs ih =>
      subst hop; subst hτ
      rename_i Ω Ω' ops τs Ωs
      intro hw
      have hstates := env_chain_wellFormed henv (hzero ▸ hw)
        (fun k hk hprev => (ih k hk hprev).2.2)
      have hvals : ∀ υ ∈ τs, υ.WellFormedV D Δ_d := by
        intro υ hυ
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
        exact (ih k (by omega) (hstates k (by omega))).2.1
      have htup : (BC.Value.tuple τs).WellFormedV D Δ_d :=
        BC.Value.WellFormedV.tuple_iff.mpr hvals
      refine ⟨?_, htup,
        hlast ▸ hstates ops.length (by omega)⟩
      simp only [BC.Operand.subst, BC.Value.subst]
      refine .tuple (Ωs := Ωs.map (substEnv σ)) rfl rfl
        (by simpa using henv) ?_ ?_ (by simpa using htypes) ?_
      · simpa only [List.getElem_map] using congrArg (substEnv σ) hzero
      · simpa only [List.getElem_map, List.length_map] using congrArg (substEnv σ) hlast
      · intro k hk
        simpa only [List.getElem_map] using
          (ih k (by simpa using hk) (hstates k (by simpa using Nat.le_of_lt hk))).1
  | cons hop hτ hd hn hα hty hαlive hargsWF
      henv hzero hlast htypes hs hf hlenf hcompat ih =>
      subst hop; subst hτ
      rename_i Ω Ω' T n αs τargs ops υs τf Ωs T_d
      intro hw
      have hstates := env_chain_wellFormed henv (hzero ▸ hw)
        (fun k hk hprev => (ih k hk hprev).2.2)
      have hvals : ∀ υ ∈ υs, υ.WellFormedV D Δ_d := by
        intro υ hυ
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
        exact (ih k (by omega) (hstates k (by omega))).2.1
      have hfields : ∀ k (hk : k < υs.length), τf[k].WellFormedL D Δ_d := by
        intro k hk
        exact ((hcompat k hk).wellFormedL_iff hD
            (((hcompat k hk).closed_iff hD).mpr (hvals _ (List.getElem_mem hk)).1)).mpr
            (hvals _ (List.getElem_mem hk)).toL
      refine ⟨?_, ?_, hlast ▸ hstates ops.length (by omega)⟩
      · simp only [BC.Operand.subst, BC.Value.subst, hL]
        refine .cons (Ωs := Ωs.map (substEnv σ)) (τf := τf.map (BC.Value.subst σ))
          (υs := υs.map (BC.Value.subst σ))
          rfl rfl
          hd hn (by simpa using hα) (by simpa using hty) ?_ ?_
          (by simpa using henv) ?_ ?_ (by simpa using htypes) ?_ ?_
          (by simpa using hlenf) ?_
        · intro α ha
          obtain ⟨β, hb, rfl⟩ := List.mem_map.mp ha
          exact hlive β (hαlive β hb)
        · intro υ hυ
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hυ
          exact hwf v (hargsWF v hv)
        · simpa only [List.getElem_map] using congrArg (substEnv σ) hzero
        · simpa only [List.getElem_map, List.length_map] using congrArg (substEnv σ) hlast
        · intro k hk
          simpa only [List.getElem_map] using
            (ih k (by simpa using hk) (hstates k (by simpa using Nat.le_of_lt hk))).1
        · rw [← hf, fieldTypes_subst (σ := σ) (n := n) hD hd (Nat.le_of_eq hty), List.map_map,
            List.map_map]
          rfl
        · intro k hk
          simpa only [List.getElem_map] using
            compat_subst_wfl hD (substClosed_of_wellFormed hwf) (hfields k (by simpa using hk))
              (hvals _ (List.getElem_mem (by simpa using hk))).toL (hcompat k (by simpa using hk))
      · have hfold : BC.Compat D (.cons T n τargs υs)
            (.adt T ((αs.map some).map BC.LftVar.ofOpt) τargs) := by
          exact .consAdt rfl rfl hd (by simpa using hα.symm) rfl
            (fun j hj => .refl rfl) hn hf hlenf (fun k hk => (hcompat k hk).symm)
        have hconsC : (BC.Value.cons T n τargs υs).Closed :=
          ⟨BC.Values.LC_iff.mpr (fun v hv => (hargsWF v hv).closed),
            BC.Values.LC_iff.mpr (fun υ hυ => (hvals υ hυ).1)⟩
        refine ⟨hconsC, ?_, BC.Value.WellFormedCS.cons_iff.mpr
          ⟨fun v hv => (hargsWF v hv).toCS, fun υ hυ => (hvals υ hυ).toCS⟩⟩
        apply (hfold.wellFormedL_iff hD hconsC).mpr
        simp only [BC.Value.WellFormedL]
        exact ⟨⟨T_d, hd, by simpa using hα, hty⟩, fun v hv => (hargsWF v hv).toL⟩

end BorrowCheck.LLBCA.Call

end
