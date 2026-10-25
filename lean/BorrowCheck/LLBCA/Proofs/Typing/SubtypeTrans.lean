module

public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Generalized transitivity of LLBCα value subtyping. -/
theorem Subtype.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Λ Λ' : Finset LoanId}
    {v v' v'' : Value}
    (h₀₁ : Subtype D Δ Γ Α Λ v v')
    (h₁₂ : Subtype D Δ Γ Α Λ' v' v'')
    (hΛ : Λ ∪ v.loanSet ⊆ Λ') :
    Subtype D Δ Γ Α Λ v v'' :=
  .transRule h₀₁ (h₁₂.narrowLoans hΛ)

end BorrowCheck.LLBCA

end
