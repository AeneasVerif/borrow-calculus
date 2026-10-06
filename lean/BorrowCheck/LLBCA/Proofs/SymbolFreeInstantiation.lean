module

public import BorrowCheck.BC.Proofs.SymbolsSubstitution
public import BorrowCheck.LLBCA.Proofs.TyVarCtx
public import BorrowCheck.LLBCA.ToLLBC

@[expose] public section

namespace BorrowCheck.LLBCA

theorem TyVarCtx.WellFormed.symbols_layoutSubst
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (h : TyVarCtx.WellFormed D Δ Γ) (τ : BC.Value) :
    (τ.subst Δ.layoutSubst).symbols = τ.symbols := by
  apply BC.Value.symbols_subst_of_symbolFree
  intro a
  cases ht : Δ.types a with
  | none => simp only [TyVarCtx.layoutSubst, BC.Subst.applyTy, ht, Option.getD_none, BC.Value.symbols]
  | some υ =>
      simpa only [TyVarCtx.layoutSubst, BC.Subst.applyTy, ht, Option.getD_some] using h.symbols ht

end BorrowCheck.LLBCA

end
