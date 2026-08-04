import BorrowCheck.LLBCA.Proofs.Subtyping.ToCompat

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Shared subtyping from well-formed LLBCα values composes with BC shared
    subtyping. -/
theorem SharedSubtypeVT.trans {Γ : LftCtx} {v : Value} {τ τ' : BC.Value}
    (hwf : v.WellFormed Γ)
    (h : SharedSubtypeVT Γ v τ)
    (h' : BC.SharedSubtype Γ τ τ') :
    SharedSubtypeVT Γ v τ' := by
  sorry

end BorrowCheck.LLBCA
