import BorrowCheck.LLBCA.Proofs.Subtyping.WellFormed
import BorrowCheck.LLBCA.Reorganization

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- LLBCα typing is preserved when an endable lifetime group is ended in the
    observed BC type. -/
theorem HasType.endLifetimes {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : HasType Γ v τ)
    (hendv : v.EndLifetimes Alpha v')
    (hend : τ.EndLifetimes Alpha τ') :
    HasType (Γ.killSet Alpha) v' τ' := by
  sorry

end BorrowCheck.LLBCA
