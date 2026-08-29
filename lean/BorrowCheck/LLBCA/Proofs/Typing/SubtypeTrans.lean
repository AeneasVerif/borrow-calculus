module

public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Generalized transitivity of LLBCα value subtyping. -/
theorem Subtype.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Λ Λ' : Finset LoanId}
    {v v' v'' : Value}
    (h₀₁ : Subtype D Δ Γ Λ v v')
    (h₁₂ : Subtype D Δ Γ Λ' v' v'')
    (hΛ : Λ ∪ v.loanSet ⊆ Λ') :
    Subtype D Δ Γ Λ v v'' :=
  .transRule h₀₁ (h₁₂.narrowLoans hΛ)

end BorrowCheck.LLBCA

end
