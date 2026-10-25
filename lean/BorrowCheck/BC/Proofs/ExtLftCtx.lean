module

public import BorrowCheck.BC.Proofs.ExtSubtyping

@[expose] public section

/-!
# Extended lifetime contexts: extensions by constraints

`Γ ∪ {∅ ≤ η⃗}` adds no constraint (`Forgettable-Adt` and `ExtForgettable-Cons` at
`μ^? = ∅`).
-/

namespace BorrowCheck.BC

open Classical in
/-- Constraints `∅ ≤ η` are trivially satisfied: extending a context with them is
    the identity. -/
theorem LftCtx.extend_nil_leEach_none (Γ : LftCtx) (ηs : List Lifetime) :
    Γ.extend [] (LftOptConstraint.leEach none ηs) = Γ := by
  apply LftCtx.ext
  · simp [LftCtx.extend, LftCtx.killSet, LftOptConstraint.leEach]
  · simp [LftCtx.extend, LftCtx.killSet, LftOptConstraint.leEach]
  · simp [LftCtx.extend, LftCtx.killSet, LftOptConstraint.leEach]

/-- `ext(Γ₀) ∪ {∅ ≤ η⃗} = ext(Γ₀)`. -/
theorem ExtLftCtx.ext_extendC_leEach_none (Γ₀ : LftCtx) (ηs : List Lifetime) :
    (ExtLftCtx.ext Γ₀).extendC (LftOptConstraint.leEach none ηs) = .ext Γ₀ := by
  simp [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.ext, LftCtx.extend_nil_leEach_none]

end BorrowCheck.BC

end
