import BorrowCheck.LLBCA.Proofs.Subtyping.WellFormed

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- A well-formed LLBCα value is compatible with each of its shared BC views. -/
theorem SharedSubtypeVT.toCompat {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed Γ) (h : SharedSubtypeVT Γ v τ) :
    CompatType v τ := by
  sorry

/-- LLBCα typing implies compatibility with the observed BC type. -/
theorem HasType.toCompat {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (h : HasType Γ v τ) :
    CompatType v τ := by
  sorry

/-- LLBCα value subtyping preserves the value's BC memory layout. -/
theorem Subtype.toCompat {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype Γ Λ v v') :
    Compat v v' := by
  sorry

end BorrowCheck.LLBCA
