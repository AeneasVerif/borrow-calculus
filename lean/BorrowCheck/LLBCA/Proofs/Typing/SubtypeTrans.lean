import BorrowCheck.LLBCA.Proofs.WellFormed

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Generalized transitivity of LLBCα value subtyping. -/
theorem Subtype.trans {Δ : TyVarCtx} {Γ : LftCtx} {Λ Λ' : Finset LoanId}
    {v v' v'' : Value}
    (h₀₁ : Subtype Δ Γ Λ v v')
    (h₁₂ : Subtype Δ Γ Λ' v' v'')
    (hΛ : Λ ∪ v.loanSet ⊆ Λ') :
    Subtype Δ Γ Λ v v'' :=
  .transRule h₀₁ (h₁₂.narrowLoans hΛ)

end BorrowCheck.LLBCA
