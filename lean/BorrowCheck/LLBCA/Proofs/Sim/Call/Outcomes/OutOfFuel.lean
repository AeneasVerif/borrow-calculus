module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Outcomes.Abort

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Typed held arguments followed by a leading loop at zero body fuel. -/
theorem outOfFuel_arguments {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {p : BC.Place} {f : String} {f_d : BC.FunDecl}
    {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
    {Ωs : Nat → Env} {υs : Nat → Value} {b tail : BC.Block}
    (hdecl : D.HasFunDecl f f_d) (hwf : f_d.WellFormed D)
    (hlenα : αs.length = f_d.lifetimes.length)
    (hlenτ : τs.length = f_d.typeVars.length)
    (hwargs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (hcall : ∀ j τ_j, τs[j]? = some τ_j → f_d.callableClause j = true →
      BC.Value.Callable D Δ.toBC τ_j ∧ BC.Value.AllLiveLifetimes Γ τ_j)
    (hlenops : ops.length = f_d.inputs.length) (hstart : Ωs 0 = Ω)
    (hsteps : ∀ k < ops.length, ∀ op, ops[k]? = some op →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
        op (υs k)
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1))))
    (htypes : ∀ k < ops.length, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      HasType D Δ Γ ∅ (υs k) (τ.substFunDecl f_d αs τs))
    (hbody : f_d.body = .loop b :: tail) :
    EvalStmt D Δ Γ Ω 1 (.call p f αs τs ops) .outOfFuel := by
  obtain ⟨σ, hσlft, hσty, hfresh⟩ :=
    exists_freshSubst f_d Γ αs τs (Ωs ops.length) hwf.1 hwf.2.1 hlenα hlenτ
  let Ω_c := FunDecl.envCall f_d σ υs
  refine .callBodyStop (m := ops.length) (Ωs := Ωs) (υs := υs)
    (σ := σ) (Γ₁ := Γ.freeze) (Ω_c := Ω_c)
    (Ω_e := Ω_c.pushCallFrame (Ωs ops.length))
    rfl rfl hdecl hlenα hlenτ hwargs hcall rfl hlenops hσlft hσty hstart hsteps
    ?_ hfresh rfl (EnvSubtypeAux.refl _ _) rfl ?_ (Or.inr rfl)
  · intro k hk x τ hget
    exact input_hasType_subst hwf hσlft hσty hget (htypes k hk x τ hget)
  · refine .seqExit (s := .loop (BC.Block.subst σ b))
      (b_tail := BC.Block.subst σ tail) ?_
      Relation.ReflTransGen.refl (.loopOutOfFuel rfl rfl rfl) ?_
    · rw [hbody]
      rfl
    · simp [Outcome.isUnit]

/-- At call fuel1 a callee's leading loop has zero fuel. The resulting
    out-of-fuel outcome is transmitted after evaluating typed nontransparent literal arguments. -/
theorem outOfFuel_literal_arguments {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {p : BC.Place} {f : String} {f_d : BC.FunDecl}
    {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
    {b tail : BC.Block}
    (hdecl : D.HasFunDecl f f_d) (hwf : f_d.WellFormed D)
    (hlenα : αs.length = f_d.lifetimes.length)
    (hlenτ : τs.length = f_d.typeVars.length)
    (hwargs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (hcall : ∀ j τ_j, τs[j]? = some τ_j → f_d.callableClause j = true →
      BC.Value.Callable D Δ.toBC τ_j ∧ BC.Value.AllLiveLifetimes Γ τ_j)
    (hlenops : ops.length = f_d.inputs.length)
    (hliterals : ∀ op ∈ ops, ∃ lv, op = .lit lv)
    (htypes : ∀ k < ops.length, ∀ lv x τ, ops[k]? = some (.lit lv) →
      f_d.inputs[k]? = some (x, τ) →
      HasType D Δ Γ ∅ (.lit none ⟨false, lv⟩) (τ.substFunDecl f_d αs τs))
    (hbody : f_d.body = .loop b :: tail) :
    EvalStmt D Δ Γ Ω 1 (.call p f αs τs ops) .outOfFuel := by
  obtain ⟨σ, hσlft, hσty, hfresh⟩ :=
    exists_freshSubst f_d Γ αs τs Ω hwf.1 hwf.2.1 hlenα hlenτ
  let υs : Nat → Value := fun k =>
    match ops[k]? with
    | some (.lit lv) => .lit none ⟨false, lv⟩
    | _ => .lit none ⟨false, .bool false⟩
  let Ω_c := FunDecl.envCall f_d σ υs
  refine .callBodyStop (m := ops.length) (Ωs := fun _ => Ω) (υs := υs)
    (σ := σ) (Γ₁ := Γ.freeze) (Ω_c := Ω_c) (Ω_e := Ω_c.pushCallFrame Ω)
    rfl rfl hdecl hlenα hlenτ hwargs hcall rfl hlenops hσlft hσty rfl ?_
    ?_ hfresh rfl (EnvSubtypeAux.refl _ _) rfl ?_ (Or.inr rfl)
  · intro k hk op hget
    obtain ⟨lv, rfl⟩ := hliterals op (List.mem_of_getElem? hget)
    exact .lit rfl (by simp [υs, hget]) rfl
  · intro k hk x τ hget
    obtain ⟨lv, hlv⟩ := hliterals ops[k]
      (List.mem_of_getElem? (List.getElem?_eq_getElem hk))
    have hop : ops[k]? = some (.lit lv) := by
      rw [List.getElem?_eq_getElem hk, hlv]
    simpa [υs, hop] using
      input_hasType_subst hwf hσlft hσty hget (htypes k hk lv x τ hop hget)
  · refine .seqExit (s := .loop (BC.Block.subst σ b))
      (b_tail := BC.Block.subst σ tail) ?_
      Relation.ReflTransGen.refl (.loopOutOfFuel rfl rfl rfl) ?_
    · rw [hbody]
      rfl
    · simp [Outcome.isUnit]

end BorrowCheck.LLBCA.Call

end
