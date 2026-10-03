module

public import BorrowCheck.LLBCA.Proofs.SymbolFreeInstantiation
public import BorrowCheck.LLBCA.Proofs.Typing
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Outcomes.Abort

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Type arguments of a CALL need not be symbol-free: `τ` is arbitrary here. -/
theorem symbolFree_positive_fuel_call_executes
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {p : BC.Place} {f : String} {f_d : BC.FunDecl} {tail : BC.Block}
    (n : Nat) (τ : BC.Value)
    (hdecl : D.HasFunDecl f f_d) (hwf : f_d.WellFormed D)
    (hlfts : f_d.lifetimes = []) (htypes : f_d.typeVars.length = 1)
    (hinputs : f_d.inputs = []) (hbody : f_d.body = .abort :: tail)
    (hwτ : τ.WellFormed D Δ.toBC) :
    EvalStmt D Δ Γ Ω (n + 1) (.call p f [] [τ] []) .abort := by
  apply Call.abort_no_arguments n hdecl hwf (by simp [hlfts])
    (by simp [htypes])
  · intro υ hυ
    cases List.mem_singleton.mp hυ
    exact hwτ
  · exact hinputs
  · exact hbody

theorem zero_fuel_call_still_stops_unconditionally
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (p : BC.Place) (f : String) (αs : List Lifetime)
    (τs : List BC.Value) (ops : List BC.Operand) :
    EvalStmt D Δ Γ Ω 0 (.call p f αs τs ops) .outOfFuel :=
  .callOutOfFuel rfl rfl rfl

theorem symbolic_concretization_rejected
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {name : String}
    (s : SymbolId) (ty : BC.Literal.Ty)
    (ht : Δ.types name = some (.symbolic s ty)) :
    ¬ TyVarCtx.WellFormed D Δ Γ := by
  intro hw
  have he := hw.symbols ht
  simp only [BC.Value.symbols, Finset.singleton_ne_empty] at he

theorem conditional_concretization_rejected
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {name : String}
    (s : SymbolId) (a b : BC.Value)
    (ht : Δ.types name = some (.ifThenElse s a b)) :
    ¬ TyVarCtx.WellFormed D Δ Γ := by
  intro hw
  have he := hw.symbols ht
  have hm : s ∈ (BC.Value.ifThenElse s a b).symbols := by
    simp only [BC.Value.symbols, Finset.mem_union, Finset.mem_singleton, true_or]
  rw [he] at hm
  exact Finset.notMem_empty s hm

theorem nested_call_type_instantiation_symbolFree
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hw : TyVarCtx.WellFormed D Δ Γ) (X Y : String) :
    ((BC.Value.tuple [.var X, .box (.tuple [.var Y])]).subst Δ.layoutSubst).symbols = ∅ := by
  rw [hw.symbols_layoutSubst]
  simp only [BC.Value.symbols, List.foldl_cons, List.foldl_nil, Finset.union_empty]

/-- A symbol-free instantiation `X ↦ ⊥ bool` still admits a payload whose hidden
    conditional guard is a symbol: the conditional is forgotten into the bottom. -/
theorem symbolFree_concretization_does_not_forbid_hidden_payload_guards
    (D : BC.DeclCtx) (Γ : BC.LftCtx) (s : SymbolId) :
    let Δ : TyVarCtx := ⟨fun _ => some (.bot (.lit .bool)), ∅⟩
    TyVarCtx.WellFormed D Δ Γ ∧
    (Value.var "X" (.ifThenElse s true (.lit none ⟨false, .bool true⟩)
      (.lit .bool))).WellFormed D Δ Γ ∅ ∧
    s ∈ (Value.var "X" (.ifThenElse s true (.lit none ⟨false, .bool true⟩)
      (.lit .bool))).symbols := by
  intro Δ
  have hΔ : TyVarCtx.WellFormed D Δ Γ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro name τ ht
      cases ht
      simp only [BC.Value.hasNoVariable]
    · intro name τ ht
      cases ht
      simp only [BC.Value.symbols]
    · intro name τ ht
      cases ht
      simp only [BC.Value.WellFormed]
    · intro name τ ht
      cases ht
      simp only [BC.Value.AllFrozen]
    · intro name hc
      cases hc
    · intro name hm
      cases hm
    · intro name hf
      cases hf
  refine ⟨hΔ, ?_, ?_⟩
  · refine ⟨.bot (.lit .bool), rfl, ?_, ?_, ?_, ?_, fun h => h.elim⟩
    · refine ⟨trivial, ?_, .refl ?_⟩
      · simp only [BC.Value.WellFormed]
      · simp only [Value.toBC, Literal.toBC, BC.Literal.Val.ty]
    · simp only [HasType, Value.toBC, Literal.toBC, BC.Literal.Val.ty, ite_true]
      exact .bot rfl rfl (.ifThenElse rfl (.lit rfl) (.lit rfl))
        (BC.Compat.symm (.ifThenElse rfl (.refl rfl) (.refl rfl)))
    · simp [Value.Frozen, BCValueAllFrozenDeep]
    · simp only [BC.Value.WellFormed]
  · simp only [Value.symbols, BC.Value.symbols, Finset.union_empty, Finset.mem_singleton]

end BorrowCheck.LLBCA

end
