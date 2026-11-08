/-
  BorrowCheck.BC.Proofs.HR.WellFormedVOps — the operations on
  `Ty.WellFormedV` mirroring those of `Ty.WellFormed`.
-/
module

public import BorrowCheck.BC.Proofs.HR.WellFormedV
public import BorrowCheck.BC.Proofs.HR.ReorgLCv
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.HR.LayoutRename

@[expose] public section

namespace BorrowCheck.BC

theorem Ty.WellFormedV.substSymbolicIds {D : DeclCtx} {Δ : TyVarCtx} {v : Ty}
    (hw : v.WellFormedV D Δ) (σ : SymbolicId → SymbolicId) :
    (v.substSymbolicIds σ).WellFormedV D Δ :=
  ⟨Ty.ClosedIn.substSymbolicIds σ hw.1, hw.2.substSymbolicIds hw.toLCv σ⟩

theorem Ty.WellFormedV.arityOk {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormedV D Δ) : τ.ArityOk D :=
  Ty.WellFormedL.arityOk h.2

theorem Ty.WellFormedV.compat_substSymbolicIds {D : DeclCtx} {Δ : TyVarCtx}
    {v : Ty} (hw : v.WellFormedV D Δ) (σ : SymbolicId → SymbolicId) :
    Compat D v (v.substSymbolicIds σ) :=
  hw.2.compat_substSymbolicIds hw.toLCv σ

end BorrowCheck.BC

end
