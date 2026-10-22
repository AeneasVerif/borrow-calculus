/-
  BorrowCheck.BC.Proofs.HR.WellFormedVOps — the operations on
  `Value.WellFormedV` mirroring those of `Value.WellFormed`.
-/
module

public import BorrowCheck.BC.Proofs.HR.WellFormedV
public import BorrowCheck.BC.Proofs.HR.ReorgLCv
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.HR.LayoutRename

@[expose] public section

namespace BorrowCheck.BC

theorem Value.WellFormedV.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hw : v.WellFormedV D Δ) (σ : SymbolId → SymbolId) :
    (v.substSymbols σ).WellFormedV D Δ :=
  ⟨Value.ClosedIn.substSymbols σ hw.1, hw.2.1.substSymbols hw.toLCv σ,
    Value.WellFormedCS.substSymbols σ _ hw.2.2⟩

theorem Value.WellFormedV.arityOk {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormedV D Δ) : τ.ArityOk D :=
  Value.WellFormedL.arityOk h.2.1

theorem Value.WellFormedV.compat_substSymbols {D : DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hw : v.WellFormedV D Δ) (σ : SymbolId → SymbolId) :
    Compat D v (v.substSymbols σ) :=
  hw.2.1.compat_substSymbols hw.toLCv σ

end BorrowCheck.BC

end
