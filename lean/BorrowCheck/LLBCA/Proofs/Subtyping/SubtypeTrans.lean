import BorrowCheck.LLBCA.Proofs.Subtyping.WellFormed

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Generalized transitivity of LLBCα value subtyping. -/
theorem Subtype.trans {Γ : LftCtx} {Λ Λ' : Finset LoanId}
    {v v' v'' : Value}
    (h₀₁ : Subtype Γ Λ v v')
    (h₁₂ : Subtype Γ Λ' v' v'')
    (hΛ : Λ ∪ v.loanSet ⊆ Λ') :
    Subtype Γ Λ v v'' :=
  .transRule h₀₁ (h₁₂.narrowLoans hΛ)

end BorrowCheck.LLBCA
