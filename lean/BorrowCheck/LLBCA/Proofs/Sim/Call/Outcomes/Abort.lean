module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.InputTyping
public import BorrowCheck.LLBCA.Proofs.Reorganization

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A body beginning with abort borrow-checks without imposing obligations on
    the unreachable tail or on returning inputs/locals. -/
theorem borrowChecks_abort {D : BC.DeclCtx} {f_d : BC.FunDecl} {b : BC.Block}
    (hwf : f_d.WellFormed D) (hbody : f_d.body = .abort :: b) :
    f_d.BorrowChecks D hwf := by
  refine ⟨{.abort}, ?_, fun _ ho => Or.inl ho⟩
  rw [hbody]
  refine .seq (cont := fun o => {o}) rfl Relation.ReflTransGen.refl
    (.abort rfl rfl) ?_ ?_ ?_
  · intro o ho Γ_o Ω_o heq
    have ho' : o = .abort := ho
    rw [ho'] at heq
    cases heq
  · intro o ho hnot
    rfl
  · ext o
    simp

/-- Execute a typed actual held operand chain before an immediately aborting body.
    Freshness is against the bare residual caller; arguments enter envCall once. -/
theorem abort_arguments {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {p : BC.Place} {f : String} {f_d : BC.FunDecl}
    {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
    {Ωs : Nat → Env} {υs : Nat → Value} {b : BC.Block} (n : Nat)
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
    (hbody : f_d.body = .abort :: b) :
    EvalStmt D Δ Γ Ω (n + 1) (.call p f αs τs ops) .abort := by
  obtain ⟨σ, hσlft, hσty, hfresh⟩ :=
    exists_freshSubst f_d Γ αs τs (Ωs ops.length) hwf.1 hwf.2.1 hlenα hlenτ
  let Ω_c := FunDecl.envCall f_d σ υs
  refine .callBodyStop (m := ops.length) (Ωs := Ωs) (υs := υs)
    (σ := σ) (Γ₁ := Γ.freeze) (Ω_c := Ω_c)
    (Ω_e := Ω_c.pushCallFrame (Ωs ops.length))
    rfl rfl hdecl hlenα hlenτ hwargs hcall rfl hlenops hσlft hσty hstart hsteps
    ?_ hfresh rfl (EnvSubtypeAux.refl _ _) rfl ?_ (Or.inl rfl)
  · intro k hk x τ hget
    exact input_hasType_subst hwf hσlft hσty hget (htypes k hk x τ hget)
  · refine .seqExit (b_tail := BC.Block.subst σ b) ?_
      Relation.ReflTransGen.refl (.abort rfl rfl) ?_
    · rw [hbody]
      rfl
    · simp [Outcome.isUnit]

/-- Typed literal operands form a real bare evaluation chain: evaluating one
    neither removes a loan nor needs a previously held argument. -/
theorem abort_literal_arguments {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {p : BC.Place} {f : String} {f_d : BC.FunDecl}
    {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
    {b : BC.Block} (n : Nat)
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
    (hbody : f_d.body = .abort :: b) :
    EvalStmt D Δ Γ Ω (n + 1) (.call p f αs τs ops) .abort := by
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
    ?_ hfresh rfl (EnvSubtypeAux.refl _ _) rfl ?_ (Or.inl rfl)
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
  · refine .seqExit (b_tail := BC.Block.subst σ b) ?_
      Relation.ReflTransGen.refl (.abort rfl rfl) ?_
    · rw [hbody]
      rfl
    · simp [Outcome.isUnit]

/-- An immediately aborting callee with no operands can execute at any positive
    fuel. No callee invariant is needed; every supplied type argument must be
    well formed in the caller's type-variable context. -/
theorem abort_no_arguments {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {p : BC.Place} {f : String} {f_d : BC.FunDecl}
    {αs : List Lifetime} {τs : List BC.Value} {b : BC.Block} (n : Nat)
    (hdecl : D.HasFunDecl f f_d) (hwf : f_d.WellFormed D)
    (hlenα : αs.length = f_d.lifetimes.length)
    (hlenτ : τs.length = f_d.typeVars.length)
    (hwargs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (hcall : ∀ j τ_j, τs[j]? = some τ_j → f_d.callableClause j = true →
      BC.Value.Callable D Δ.toBC τ_j ∧ BC.Value.AllLiveLifetimes Γ τ_j)
    (hinputs : f_d.inputs = []) (hbody : f_d.body = .abort :: b) :
    EvalStmt D Δ Γ Ω (n + 1) (.call p f αs τs []) .abort := by
  exact abort_literal_arguments n hdecl hwf hlenα hlenτ hwargs hcall (by simp [hinputs])
    (by simp) (by simp) hbody

/-- One typed operand needs no held-prefix erasure. The fresh substitution
    is chosen against its actual post-operand caller environment. -/
theorem abort_one_argument {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω_m : Env} {p : BC.Place} {f : String} {f_d : BC.FunDecl}
    {αs : List Lifetime} {τs : List BC.Value} {op : BC.Operand} {v : Value}
    {b : BC.Block} (n : Nat)
    (hdecl : D.HasFunDecl f f_d) (hwf : f_d.WellFormed D)
    (hlenα : αs.length = f_d.lifetimes.length)
    (hlenτ : τs.length = f_d.typeVars.length)
    (hwargs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (hcall : ∀ j τ_j, τs[j]? = some τ_j → f_d.callableClause j = true →
      BC.Value.Callable D Δ.toBC τ_j ∧ BC.Value.AllLiveLifetimes Γ τ_j)
    (hinputs : 1 = f_d.inputs.length) (hbody : f_d.body = .abort :: b)
    (heval : EvalOp D Δ Γ Ω op v Ω_m)
    (htypes : ∀ x τ, f_d.inputs[0]? = some (x, τ) →
      HasType D Δ Γ ∅ v (τ.substFunDecl f_d αs τs)) :
    EvalStmt D Δ Γ Ω (n + 1) (.call p f αs τs [op]) .abort := by
  obtain ⟨σ, hσlft, hσty, hfresh⟩ :=
    exists_freshSubst f_d Γ αs τs Ω_m hwf.1 hwf.2.1 hlenα hlenτ
  let Ω_c := FunDecl.envCall f_d σ (fun _ => v)
  refine .callBodyStop (m := 1) (Ωs := fun k => if k = 0 then Ω else Ω_m)
    (υs := fun _ => v) (σ := σ) (Γ₁ := Γ.freeze)
    (Ω_c := Ω_c) (Ω_e := Ω_c.pushCallFrame Ω_m)
    rfl rfl hdecl hlenα hlenτ hwargs hcall rfl hinputs hσlft hσty rfl ?_
    ?_ hfresh rfl (EnvSubtypeAux.refl _ _) rfl ?_ (Or.inl rfl)
  · intro k hk op_k hget
    have hk0 : k = 0 := by omega
    subst k
    cases hget
    exact heval
  · intro k hk x τ hget
    have hk0 : k = 0 := by omega
    subst k
    exact input_hasType_subst hwf hσlft hσty hget (htypes x τ hget)
  · refine .seqExit (b_tail := BC.Block.subst σ b) ?_
      Relation.ReflTransGen.refl (.abort rfl rfl) ?_
    · rw [hbody]
      rfl
    · simp [Outcome.isUnit]

end BorrowCheck.LLBCA.Call

end
