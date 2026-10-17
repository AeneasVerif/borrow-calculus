module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.SymbolicInterfaces
public import BorrowCheck.BC.Proofs.Callable
public import BorrowCheck.BC.Proofs.SymbolsCompat

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Operand annotations are layouts, so physical namespaces do not rename them. -/
theorem operandWithSymbols_eq_self (ν : SymbolId → SymbolId) (op : BC.Operand) :
    operandWithSymbols ν op = op := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandWithSymbols ν op = op)
    (motive_2 := fun ops => ops.map (operandWithSymbols ν) = ops)
  case move => intro p; simp only [operandWithSymbols]
  case copy => intro p; simp only [operandWithSymbols]
  case lit => intro lv; simp only [operandWithSymbols]
  case tuple =>
    intro ops ih
    simp only [operandWithSymbols, ih]
  case cons =>
    intro T n αs τs ops ih
    simp only [operandWithSymbols, ih]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

theorem rvalueWithSymbols_eq_self (ν : SymbolId → SymbolId) (rv : BC.Rvalue) :
    rvalueWithSymbols ν rv = rv := by
  cases rv with
  | op op => simp only [rvalueWithSymbols, operandWithSymbols_eq_self]
  | mutBorrow p => rfl
  | shrBorrow p => rfl
  | resBorrow p => rfl
  | binOp op a b => simp only [rvalueWithSymbols, operandWithSymbols_eq_self]
  | unOp op a => simp only [rvalueWithSymbols, operandWithSymbols_eq_self]
  | new a => simp only [rvalueWithSymbols, operandWithSymbols_eq_self]
  | fnPtr f n κs τs => rfl

/-- Context-sensitive instantiation is ordinary substitution on operand layouts;
this does not assert commutation for semantic value annotations. -/
theorem instantiateOperandWithSymbols_eq_subst (ν : SymbolId → SymbolId)
    (σ : BC.Subst) (op : BC.Operand) :
    instantiateOperandWithSymbols ν σ op = op.subst σ := by
  apply BC.Operand.rec
    (motive_1 := fun op => instantiateOperandWithSymbols ν σ op = op.subst σ)
    (motive_2 := fun ops =>
      ops.map (instantiateOperandWithSymbols ν σ) = ops.map (BC.Operand.subst σ))
  case move => intro p; simp only [instantiateOperandWithSymbols, BC.Operand.subst]
  case copy => intro p; simp only [instantiateOperandWithSymbols, BC.Operand.subst]
  case lit => intro lv; simp only [instantiateOperandWithSymbols, BC.Operand.subst]
  case tuple =>
    intro ops ih
    simp only [instantiateOperandWithSymbols, BC.Operand.subst, ih]
  case cons =>
    intro T n αs τs ops ih
    have hl : σ.applyLft = σ.lft := funext (fun _ => rfl)
    simp only [instantiateOperandWithSymbols, BC.Operand.subst, hl, ih]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

theorem instantiateRvalueWithSymbols_eq_subst (ν : SymbolId → SymbolId)
    (σ : BC.Subst) (rv : BC.Rvalue) :
    instantiateRvalueWithSymbols ν σ rv = rv.subst σ := by
  cases rv with
  | op op =>
      simp only [instantiateRvalueWithSymbols, BC.Rvalue.subst,
        instantiateOperandWithSymbols_eq_subst]
  | mutBorrow p => rfl
  | shrBorrow p => rfl
  | resBorrow p => rfl
  | binOp op a b =>
      simp only [instantiateRvalueWithSymbols, BC.Rvalue.subst,
        instantiateOperandWithSymbols_eq_subst]
  | unOp op a =>
      simp only [instantiateRvalueWithSymbols, BC.Rvalue.subst,
        instantiateOperandWithSymbols_eq_subst]
  | new a =>
      simp only [instantiateRvalueWithSymbols, BC.Rvalue.subst,
        instantiateOperandWithSymbols_eq_subst]
  | fnPtr f n κs τs => rfl

/-- The type arguments of a function-pointer rvalue are symbol free (the
    rvalue is source code: its type arguments come from symbol-free bodies or
    symbol-free instantiations). Trivial for the other rvalues. -/
def RvalueFnArgsSymbolFree : BC.Rvalue → Prop
  | .fnPtr _ _ _ τs => ∀ τ ∈ τs, τ.symbols = ∅
  | _ => True

theorem RvalueFnArgsSymbolFree.of_symbols {rv : BC.Rvalue} (h : rvalueSymbols rv = ∅) :
    RvalueFnArgsSymbolFree rv := by
  cases rv with
  | fnPtr f n κs τs =>
      simp only [rvalueSymbols] at h
      exact ((BC.Values.foldl_symbols_eq_empty τs ∅).mp h).2
  | op | mutBorrow | shrBorrow | resBorrow | binOp | unOp | new => trivial

/-- A symbol renaming of a recursively well-formed type is compatible with it, in
    the form required by the `hρ` premise of `BC.*.substSymbols_of_compatRec`. -/
theorem compat_substSymbols_wellFormedL {D : BC.DeclCtx} (ρ : SymbolId → SymbolId)
    {Δ : BC.TyVarCtx} {τ : BC.Value} (hw : τ.WellFormedL D Δ) :
    BC.Compat D τ (τ.substSymbols ρ) := by
  -- TODO(convention-fix): `BC.Value.WellFormedL.compat_substSymbols` now also needs
  -- `τ.LCv []`, but the `hρ` premise of `BC.SharedSubtype/Subtype/Forgettable.substSymbols_of_compatRec`
  -- (BC/Proofs/SymbolsSubtyping) quantifies over every recursively well-formed type, including
  -- unclosed layout annotations. Either restrict `hρ` to closed types throughout
  -- SymbolsSubtyping, or prove the compatibility of a symbol renaming without closedness.
  sorry

end BorrowCheck.LLBCA
