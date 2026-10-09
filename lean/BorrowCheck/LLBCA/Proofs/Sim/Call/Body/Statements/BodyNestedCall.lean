module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyRvalue
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyInstantiation

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A nested call transports its actual rule premises, including the nested
declaration's input/output substitution. -/
theorem evalCall_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Ω : BC.Env} {p : BC.Place} {f : String}
    {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand} {Out : Set BC.Outcome}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hwf : ∀ υ : BC.Value, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hvalid : ∀ υ : BC.Value, υ.AllLiveLifetimes Ξ → (υ.subst σ).AllLiveLifetimes Γ)
    (hmove : ∀ υ : BC.Value, υ.isMoveable D Δ_d → (υ.subst σ).isMoveable D Δ)
    (hcopy : ∀ υ υ', BC.Copy Δ_d υ υ' → BC.Copy Δ (υ.subst σ) (υ'.subst σ))
    (hsub : ∀ a b : BC.Value, a.WellFormed D Δ_d → b.WellFormed D Δ_d →
      BC.Subtype D Δ_d Ξ ∅ a b → BC.Subtype D Δ Γ ∅ (a.subst σ) (b.subst σ))
    (hforget : ∀ (a : BC.Value) inside, a.WellFormed D Δ_d →
      BC.Forgettable D Δ_d Ξ ∅ inside a → BC.Forgettable D Δ Γ ∅ inside (a.subst σ))
    (hcallable : ∀ a : BC.Value, a.WellFormed D Δ_d → a.Callable D Δ_d Ξ →
      (a.subst σ).Callable D Δ Γ)
    (h : BC.EvalStmt D Δ_d Ξ Ω (.call p f αs τs ops) Out)
    (hw : ∀ q ∈ Ω.bindings, q.2.WellFormed D Δ_d) :
    ∃ Ω', Out = {.abort, .state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ Γ (substEnv σ Ω)
        (.call p f (αs.map σ.applyLft) (τs.map (BC.Value.subst σ))
          (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit Γ (substEnv σ Ω')} ∧
      ∀ q ∈ Ω'.bindings, q.2.WellFormed D Δ_d := by
  cases h with
  | call he hd hα hty hmops hinputs hαlive hargsLive hargsWF
      hconstraints hmv hfg hcl hzero hops hargs hout ha hdrop hc hwrite hOut =>
      injection he with hp hf hαeq hτeq hopeq
      subst hp; subst hf; subst hαeq; subst hτeq; subst hopeq
      rename_i f_d m τ_out τ_dest π_dest Ω' Ωs υs
      have hsteps : ∀ k < m, ∀ op, ops[k]? = some op →
          (∀ q ∈ (Ωs k).bindings, q.2.WellFormed D Δ_d) →
          BC.EvalOp D Δ Γ (substEnv σ (Ωs k)) (op.subst σ) ((υs k).subst σ)
            (substEnv σ (Ωs (k + 1))) ∧
          (υs k).WellFormed D Δ_d ∧
          ∀ q ∈ (Ωs (k + 1)).bindings, q.2.WellFormed D Δ_d := by
        intro k hk op hget hprev
        exact evalOp_subst hD hm hlive hwf hmove hcopy (hops k hk op hget) hprev
      have hstates : ∀ k, k ≤ m → ∀ q ∈ (Ωs k).bindings, q.2.WellFormed D Δ_d := by
        intro k
        induction k with
        | zero => intro hk; exact hzero ▸ hw
        | succ k ih =>
            intro hk
            exact (hsteps k (by omega) ops[k] (List.getElem?_eq_getElem (by omega))
              (ih (by omega))).2.2
      have hvals : ∀ k < m, (υs k).WellFormed D Δ_d := by
        intro k hk
        exact (hsteps k hk ops[k] (List.getElem?_eq_getElem (by omega))
          (hstates k (by omega))).2.1
      have hwdest := envAccess_wellFormed (hstates m (by omega)) ha
      have hwout := (BC.Compat.wellFormed_iff hD hc).mpr hwdest
      have hdecl := hD.2 _ _ hd
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hdecltypes, -⟩ := hdecl
      have houtput : f_d.output.WellFormed D f_d.tyVarCtx :=
        hdecltypes _ (List.mem_append_right _ (List.mem_singleton_self _))
      have houtputEq : τ_out.subst σ =
          f_d.output.substFunDecl f_d (αs.map σ.applyLft) (τs.map (BC.Value.subst σ)) := by
        rw [hout]
        exact substFunDecl_subst_of_wellFormed (Nat.le_of_eq hty.symm) houtput
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      refine ⟨Ω', hOut, ?_, envWrite_wellFormed hD hwrite (envAccess_read ha)
        (hstates m (by omega)) hc⟩
      refine .call (Ωs := fun k => substEnv σ (Ωs k)) (υs := fun k => (υs k).subst σ)
        rfl hd (by simpa using hα) (by simpa using hty)
        (by simpa using hmops) hinputs ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (congrArg (substEnv σ) hzero) ?_ ?_ houtputEq ha'
        (hforget _ false hwdest hdrop) (compat_subst hD hwout.arityOk hc)
        (envWrite_subst hwrite) rfl
      · intro α ha
        obtain ⟨β, hb, rfl⟩ := List.mem_map.mp ha
        exact hlive β (hαlive β hb)
      · intro τ hτ
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hτ
        exact hvalid υ (hargsLive υ hυ)
      · intro τ hτ
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hτ
        exact hwf υ (hargsWF υ hυ)
      · intro c hc
        rw [lftSubst_map, lftSubst_map]
        exact hm.le (hconstraints c hc)
      · intro j τ hj hmj
        obtain ⟨υ, hυ, rfl⟩ := mapped_getElem hj
        exact hmove υ (hmv j υ hυ hmj)
      · intro j τ hj hfj
        obtain ⟨υ, hυ, rfl⟩ := mapped_getElem hj
        exact hforget υ false (hargsWF υ (List.mem_of_getElem? hυ)) (hfg j υ hυ hfj)
      · intro j τ hj hcj
        obtain ⟨υ, hυ, rfl⟩ := mapped_getElem hj
        exact hcallable υ (hargsWF υ (List.mem_of_getElem? hυ)) (hcl j υ hυ hcj)
      · intro k hk op hget
        obtain ⟨op₀, hget₀, rfl⟩ := mapped_getElem hget
        exact (hsteps k hk op₀ hget₀ (hstates k (by omega))).1
      · intro k hk x τ hget
        have hτ : τ.WellFormed D f_d.tyVarCtx := by
          apply hdecltypes
          exact List.mem_append_left _
            (List.mem_map.mpr ⟨(x, τ), List.mem_append_left _ (List.mem_of_getElem? hget), rfl⟩)
        have hs := hargs k hk x τ hget
        have hinst := (BC.Subtype.wellFormed_iff hD hs).mp (hvals k hk)
        have ht := hsub _ _ (hvals k hk) hinst hs
        rwa [substFunDecl_subst_of_wellFormed (Nat.le_of_eq hty.symm) hτ] at ht
  | assign he => cases he
  | abort he => cases he
  | nop he => cases he
  | «return» he => cases he
  | «break» he => cases he
  | «continue» he => cases he
  | free he => cases he
  | switch he => cases he
  | switchSymbolic he => cases he
  | matchCons he => cases he
  | matchAdt he => cases he
  | loop he => cases he
  | callPtr he => cases he

/-- A nested call through a function pointer transports its actual rule
premises: the operands, the callability of the pointer type, and the subtyping
of each argument against the (substituted) parameter type. -/
theorem evalCallPtr_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Ω : BC.Env} {p : BC.Place} {op : BC.Operand}
    {ops : List BC.Operand} {Out : Set BC.Outcome}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hwf : ∀ υ : BC.Value, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hmove : ∀ υ : BC.Value, υ.isMoveable D Δ_d → (υ.subst σ).isMoveable D Δ)
    (hcopy : ∀ υ υ', BC.Copy Δ_d υ υ' → BC.Copy Δ (υ.subst σ) (υ'.subst σ))
    (hsub : ∀ a b : BC.Value, a.WellFormed D Δ_d → b.WellFormed D Δ_d →
      BC.Subtype D Δ_d Ξ ∅ a b → BC.Subtype D Δ Γ ∅ (a.subst σ) (b.subst σ))
    (hforget : ∀ (a : BC.Value) inside, a.WellFormed D Δ_d →
      BC.Forgettable D Δ_d Ξ ∅ inside a → BC.Forgettable D Δ Γ ∅ inside (a.subst σ))
    (hcallable : ∀ a : BC.Value, a.WellFormed D Δ_d → a.Callable D Δ_d Ξ →
      (a.subst σ).Callable D Δ Γ)
    (h : BC.EvalStmt D Δ_d Ξ Ω (.callPtr p op ops) Out)
    (hw : ∀ q ∈ Ω.bindings, q.2.WellFormed D Δ_d) :
    ∃ Ω', Out = {.abort, .state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ Γ (substEnv σ Ω)
        (.callPtr p (op.subst σ) (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit Γ (substEnv σ Ω')} ∧
      ∀ q ∈ Ω'.bindings, q.2.WellFormed D Δ_d := by
  cases h with
  | @callPtr _ _ _ _ p₀ op₀ ops₀ m τ_out τ_dest π_dest Ω' τs Ωs υs
      he hzero hop hcl hmops hmτs hops hargs ha hdrop hc hwrite hOut =>
      injection he with hp hopeq hopseq
      subst hp; subst hopeq; subst hopseq
      have hw₀ : ∀ q ∈ (Ωs 0).bindings, q.2.WellFormed D Δ_d := hzero ▸ hw
      obtain ⟨hop', hwfn, hw₁⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw₀
      rw [BC.Value.WellFormed.fnPtr_iff] at hwfn
      have hsteps : ∀ k < m, ∀ o, ops[k]? = some o →
          (∀ q ∈ (Ωs (k + 1)).bindings, q.2.WellFormed D Δ_d) →
          BC.EvalOp D Δ Γ (substEnv σ (Ωs (k + 1))) (o.subst σ) ((υs k).subst σ)
            (substEnv σ (Ωs (k + 2))) ∧
          (υs k).WellFormed D Δ_d ∧
          ∀ q ∈ (Ωs (k + 2)).bindings, q.2.WellFormed D Δ_d := by
        intro k hk o hget hprev
        exact evalOp_subst hD hm hlive hwf hmove hcopy (hops k hk o hget) hprev
      have hstates : ∀ k, k ≤ m → ∀ q ∈ (Ωs (k + 1)).bindings, q.2.WellFormed D Δ_d := by
        intro k
        induction k with
        | zero => intro _; exact hw₁
        | succ k ih =>
            intro hk
            exact (hsteps k (by omega) ops[k] (List.getElem?_eq_getElem (by omega))
              (ih (by omega))).2.2
      have hvals : ∀ k < m, (υs k).WellFormed D Δ_d := by
        intro k hk
        exact (hsteps k hk ops[k] (List.getElem?_eq_getElem (by omega))
          (hstates k (by omega))).2.1
      have hwdest := envAccess_wellFormed (hstates m le_rfl) ha
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      have hcl' := hcallable _ (BC.Value.WellFormed.fnPtr_iff.mpr hwfn) hcl
      simp only [BC.Value.subst] at hop' hcl'
      refine ⟨Ω', hOut, ?_, envWrite_wellFormed hD hwrite (envAccess_read ha)
        (hstates m le_rfl) hc⟩
      refine .callPtr (Ωs := fun k => substEnv σ (Ωs k)) (υs := fun k => (υs k).subst σ)
        rfl (congrArg (substEnv σ) hzero) hop' hcl' (by simpa using hmops)
        (by simpa using hmτs) ?_ ?_ ha' (hforget _ false hwdest hdrop)
        (compat_subst hD hwfn.2.arityOk hc) (envWrite_subst hwrite) rfl
      · intro k hk o hget
        obtain ⟨o₀, hget₀, rfl⟩ := mapped_getElem hget
        exact (hsteps k hk o₀ hget₀ (hstates k (by omega))).1
      · intro k hk τ_k hget
        obtain ⟨υ, hυ, rfl⟩ := mapped_getElem hget
        exact hsub _ _ (hvals k hk) (hwfn.1 υ (List.mem_of_getElem? hυ)) (hargs k hk υ hυ)
  | assign he => cases he
  | abort he => cases he
  | nop he => cases he
  | «return» he => cases he
  | «break» he => cases he
  | «continue» he => cases he
  | free he => cases he
  | switch he => cases he
  | switchSymbolic he => cases he
  | matchCons he => cases he
  | matchAdt he => cases he
  | loop he => cases he
  | call he => cases he

end BorrowCheck.LLBCA.Call

end
