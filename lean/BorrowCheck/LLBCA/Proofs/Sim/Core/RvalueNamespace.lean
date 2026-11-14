module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.SymbolicInterfaces
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Operand annotations are layouts, so physical namespaces do not rename them. -/
theorem operandWithSymbolicIds_eq_self (ν : SymbolicId → SymbolicId) (op : BC.Operand) :
    operandWithSymbolicIds ν op = op := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandWithSymbolicIds ν op = op)
    (motive_2 := fun ops => ops.map (operandWithSymbolicIds ν) = ops)
  case move => intro p; simp only [operandWithSymbolicIds]
  case copy => intro p; simp only [operandWithSymbolicIds]
  case lit => intro lv; simp only [operandWithSymbolicIds]
  case tuple =>
    intro ops ih
    simp only [operandWithSymbolicIds, ih]
  case cons =>
    intro T n τs ops ih
    simp only [operandWithSymbolicIds, ih]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

theorem rvalueWithSymbolicIds_eq_self (ν : SymbolicId → SymbolicId) (rv : BC.Rvalue) :
    rvalueWithSymbolicIds ν rv = rv := by
  cases rv with
  | op op => simp only [rvalueWithSymbolicIds, operandWithSymbolicIds_eq_self]
  | mutBorrow p => rfl
  | shrBorrow p => rfl
  | resBorrow p => rfl
  | binOp op a b => simp only [rvalueWithSymbolicIds, operandWithSymbolicIds_eq_self]
  | unOp op a => simp only [rvalueWithSymbolicIds, operandWithSymbolicIds_eq_self]
  | cast a τ => simp only [rvalueWithSymbolicIds, operandWithSymbolicIds_eq_self]
  | new a => simp only [rvalueWithSymbolicIds, operandWithSymbolicIds_eq_self]
  | fnPtr f n κs τs => rfl

/-- Context-sensitive instantiation is ordinary substitution on operand layouts;
this does not assert commutation for semantic value annotations. -/
theorem instantiateOperandWithSymbolicIds_eq_subst (ν : SymbolicId → SymbolicId)
    (σ : BC.RenSubst) (op : BC.Operand) :
    instantiateOperandWithSymbolicIds ν σ op = op.subst σ := by
  apply BC.Operand.rec
    (motive_1 := fun op => instantiateOperandWithSymbolicIds ν σ op = op.subst σ)
    (motive_2 := fun ops =>
      ops.map (instantiateOperandWithSymbolicIds ν σ) = ops.map (BC.Operand.subst σ))
  case move => intro p; simp only [instantiateOperandWithSymbolicIds, BC.Operand.subst]
  case copy => intro p; simp only [instantiateOperandWithSymbolicIds, BC.Operand.subst]
  case lit => intro lv; simp only [instantiateOperandWithSymbolicIds, BC.Operand.subst]
  case tuple =>
    intro ops ih
    simp only [instantiateOperandWithSymbolicIds, BC.Operand.subst, ih]
  case cons =>
    intro T n τs ops ih
    simp only [instantiateOperandWithSymbolicIds, BC.Operand.subst, ih]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

theorem instantiateRvalueWithSymbolicIds_eq_subst (ν : SymbolicId → SymbolicId)
    (σ : BC.RenSubst) (rv : BC.Rvalue) :
    instantiateRvalueWithSymbolicIds ν σ rv = rv.subst σ := by
  cases rv with
  | op op =>
      simp only [instantiateRvalueWithSymbolicIds, BC.Rvalue.subst,
        instantiateOperandWithSymbolicIds_eq_subst]
  | mutBorrow p => rfl
  | shrBorrow p => rfl
  | resBorrow p => rfl
  | binOp op a b =>
      simp only [instantiateRvalueWithSymbolicIds, BC.Rvalue.subst,
        instantiateOperandWithSymbolicIds_eq_subst]
  | unOp op a =>
      simp only [instantiateRvalueWithSymbolicIds, BC.Rvalue.subst,
        instantiateOperandWithSymbolicIds_eq_subst]
  | cast a τ =>
      simp only [instantiateRvalueWithSymbolicIds, BC.Rvalue.subst,
        instantiateOperandWithSymbolicIds_eq_subst]
  | new a =>
      simp only [instantiateRvalueWithSymbolicIds, BC.Rvalue.subst,
        instantiateOperandWithSymbolicIds_eq_subst]
  | fnPtr f n κs τs => rfl

/-- The type arguments of a function-pointer rvalue are symbol free (the
    rvalue is source code: its type arguments come from symbol-free bodies or
    symbol-free instantiations). Trivial for the other rvalues. -/
def RvalueFnArgsSymbolFree : BC.Rvalue → Prop
  | .fnPtr _ _ _ τs => ∀ τ ∈ τs, τ.symbolicIds = ∅
  | _ => True

theorem RvalueFnArgsSymbolFree.of_symbolicIds {rv : BC.Rvalue} (h : rvalueSymbolicIds rv = ∅) :
    RvalueFnArgsSymbolFree rv := by
  cases rv with
  | fnPtr f n κs τs =>
      simp only [rvalueSymbolicIds] at h
      exact ((BC.Tys.foldl_symbolicIds_eq_empty τs ∅).mp h).2
  | op | mutBorrow | shrBorrow | resBorrow | binOp | unOp | cast | new => trivial

/-- A symbol renaming of a recursively well-formed type that is closed outside its layout
    annotations is compatible with it, in the form required by the `hρ` premise of
    `BC.*.substSymbols_of_compatRec`. -/
theorem compat_substSymbolicIds_wellFormedL {D : BC.DeclCtx} (ρ : SymbolicId → SymbolicId)
    {Δ : BC.TyVarCtx} {τ : BC.Ty} (hw : τ.WellFormedL D Δ) (hl : τ.LCv []) :
    BC.Compat D τ (τ.substSymbolicIds ρ) :=
  hw.compat_substSymbolicIds hl ρ

end BorrowCheck.LLBCA
