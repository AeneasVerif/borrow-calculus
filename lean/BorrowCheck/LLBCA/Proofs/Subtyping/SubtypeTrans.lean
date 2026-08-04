import BorrowCheck.LLBCA.Proofs.Subtyping.WellFormed

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Generalized transitivity of LLBCα value subtyping. -/
theorem Subtype.trans {Γ : LftCtx} {Λ Λ' : Finset LoanId}
    {v v' v'' : Value}
    (h₀₁ : Subtype Γ Λ v v')
    (h₁₂ : Subtype Γ Λ' v' v'')
    (hloans : v.loanSet ⊆ Λ)
    (hΛ : Λ ⊆ Λ')
    (hloans' : v'.loanSet ⊆ Λ') :
    Subtype Γ Λ v v'' := by
  sorry

end BorrowCheck.LLBCA
