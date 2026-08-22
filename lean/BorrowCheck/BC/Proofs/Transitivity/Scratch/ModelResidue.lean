/-
  Scratch.ModelResidue — **does the dispatch really decline the model's
  residue?**

  Additive probe.  Not imported by `BorrowCheck.BC`.  No `sorry`, no `axiom`,
  no `native_decide`.

  The executable model (`subtype-trans`) reports **327 surviving fall-throughs
  across 7 shapes** on `consume 400 4 1,2,3,5,7,11,13,17`.  Seven for seven,
  every model defect found to date has *inflated* apparent residue, so a shape
  is not a Lean gap until the guards are shown to decline it.  This module
  applies that rule to the two facts the whole residue rests on.

  Split by shape and polarity, the 327 are:

  | shape                                  | polarity      | visits |
  |----------------------------------------|---------------|--------|
  | `mutBorrow+mutBorrow` (flip-wrapped)   | cov/inv/con   |    170 |
  | `mutBorrow×4`        (flip-wrapped)    | cov/inv/con   |    146 |
  | `mutLoan+mutLoanRight`                 | contravariant |      1 |
  | `mutLoan+mutLoanSame`                  | contravariant |      2 |
  | `shrLoan+shrLoanRight`                 | contravariant |      3 |
  | `shrLoanDeadLeft+shrLoan`              | contravariant |      4 |
  | `shrLoanDeadLeft+shrLoanRight`         | contravariant |      1 |

  ⚠⚠ **Two Lean facts account for all seven rows**, and both are proved below
  by `rfl`:

  * **§1 — mutable borrows are the one family that does NOT read through a
    `Gen.flip`.**  316 of the 327 are flip-wrapped `mutBorrow` blocks.
  * **§2 — the intro/elim views SWAP at contravariant.**  All 11 remaining
    survivors are contravariant, and each carries the *covariant* rule.

  §3 gives the non-vacuity contrasts: the same guards **do** fire on the
  neighbouring shapes, so the declines above are about these rules and not
  about the statements being unsatisfiable.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace ModelResidue

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the flipped-`mutBorrow` rows (316 of 327)

`GenChain.asMutBorrow?` descends through `Gen.asMutBorrowB?`, whose catch-all is
`Gen.asMutBorrow?` — **not** an `…F?` view.  So a `Gen.flip` stops it dead,
while the other five shape/loan/borrow families see through one level. -/

/-- ✅ **A flipped element is never a mutable borrow to the narrow view.**
    `Gen.asMutBorrow?`'s `flip` arm is a bare `| flip _ => exact none`. -/
theorem asMutBorrow?_flip_eq_none {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p.reverse b a) :
    (Gen.flip g).asMutBorrow? = none := rfl

/-- ✅ **…and the wide view inherits it**, because `Gen.asMutBorrowB?` matches
    only `.both` and otherwise falls through to `Gen.asMutBorrow?`. -/
theorem asMutBorrowB?_flip_eq_none {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p.reverse b a) :
    (Gen.flip g).asMutBorrowB? = none := rfl

/-- ✅✅ **THE RESULT for §1: a flip-wrapped element is declined by the chain
    view**, whatever it wraps and at every variance.

    This is the exact shape of 316 of the 327 reported survivors: their second
    element is a `Gen.flip` over a `subst` block whose declared type is a
    `.mutBorrow`. -/
theorem asMutBorrow?_single_flip_eq_none {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) :
    (GenChain.single (Gen.flip g)).asMutBorrow? = none := rfl

/-- ⚠⚠ **And here is WHY, stated as the routing itself.**  The wide view hands a
    flipped element straight to the **narrow** view, which refuses it. -/
theorem asMutBorrowB?_routes_to_the_narrow_view {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) :
    (Gen.flip g).asMutBorrowB? = (Gen.flip g).asMutBorrow? := rfl

/-! ## §2 — the eleven contravariant rows

Each of the four intro/elim element views reads a **different rule** at each
variance.  A chain carrying the *covariant* rule, read at `contravariant`, is
therefore declined — at whichever end the view looks. -/

/-- ✅ `descMutLoanSame?` reads `mutLoanDeadLeft` at contravariant, so a
    contravariant `Subtype-MutableLoan-Same` is **not** read.  (Shape
    `mutLoan+mutLoanSame @ con`, 2 visits.) -/
theorem descMutLoanSame?_contra_mutLoanSame_eq_none {v₀ v₁ τ τ' : Value}
    {α : Option Lifetime} (hv : v₁ = τ') (hv' : v₀ = .mutLoan α τ)
    (hin : SubtypeT D Δ Γ τ' τ) :
    (SubtypeVT.contravariant (D := D) (Δ := Δ) (Γ := Γ)
      (.mutLoanSame hv hv' hin)).descMutLoanSame? = none := rfl

/-- ✅ `descShrLoanRight?` reads `shrLoanDeadLeft` at contravariant.  (Shape
    `shrLoan+shrLoanRight @ con`, 3 visits.) -/
theorem descShrLoanRight?_contra_shrLoanRight_eq_none {v₀ v₁ τ τ' : Value}
    {α : Option Lifetime} (hv : v₁ = τ') (hv' : v₀ = .shrLoan α τ)
    (hin : SubtypeT D Δ Γ τ' τ) :
    (SubtypeVT.contravariant (D := D) (Δ := Δ) (Γ := Γ)
      (.shrLoanRight hv hv' hin)).descShrLoanRight? = none := rfl

/-- ✅ `descShrLoanDeadLeft?` reads `shrLoanRight` at contravariant, so a
    contravariant `-SharedLoan-Dead-Left` at the chain's HEAD is not read.
    (Shapes `shrLoanDeadLeft+shrLoan @ con` and
    `shrLoanDeadLeft+shrLoanRight @ con`, 5 visits.) -/
theorem descShrLoanDeadLeft?_contra_shrLoanDeadLeft_eq_none
    {v₀ v₁ τ τ' : Value} {α : Option Lifetime}
    (hv : v₁ = .shrLoan α τ') (hv' : v₀ = τ)
    (hdead : LftDead Γ α) (hin : SubtypeT D Δ Γ τ' τ) :
    (SubtypeVT.contravariant (D := D) (Δ := Δ) (Γ := Γ)
      (.shrLoanDeadLeft hv hv' hdead hin)).descShrLoanDeadLeft? = none := rfl

/-- ✅ And the gate view is genuinely covariant-only, so the contravariant
    `mutLoanRight` row is not read at the chain's END either.  (Shape
    `mutLoan+mutLoanRight @ con`, 1 visit.) -/
theorem descMutLoanRight?_contra_eq_none {a b : Value}
    (h : SubtypeT D Δ Γ b a) :
    (SubtypeVT.contravariant (D := D) (Δ := Δ) (Γ := Γ) h).descMutLoanRight?
      = none := rfl

/-! ## §3 — non-vacuity: the same guards DO fire on the neighbours

Without these the §1/§2 declines could be about the statements being
unsatisfiable rather than about the rules. -/

/-- ✅ **The contrast for §1, and it is the whole point.**  `Gen.asBoxB?` — the
    *same* position in the *same* stack — routes a flipped element to
    `Gen.asBoxF?`, the **flip-transparent** view, where `asMutBorrowB?` routes to
    the narrow one.  So §1 is a fact about mutable borrows, not about flips in
    general, and the model is right to peel one flip for five families and not
    for the sixth. -/
theorem asBoxB?_routes_to_the_F_view {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hnr : (Gen.flip g).isRefl? = none) :
    (Gen.flip g).asBoxB? hnr = (Gen.flip g).asBoxF? hnr := rfl

/-- ✅ **The contrast for §2.**  At *covariant* the very same view fires on the
    very same rule, so the contravariant declines above are about the polarity
    swap and not about `descMutLoanSame?` being empty. -/
theorem descMutLoanSame?_cov_mutLoanSame_isSome {v₀ v₁ τ τ' : Value}
    {α : Option Lifetime} (hv : v₀ = τ) (hv' : v₁ = .mutLoan α τ')
    (hin : SubtypeT D Δ Γ τ τ') :
    ((SubtypeVT.covariant (D := D) (Δ := Δ) (Γ := Γ)
      (.mutLoanSame hv hv' hin)).descMutLoanSame?).isSome = true := by
  subst hv; subst hv'; rfl

/-! ## §4 — axiom audit

Every result above must be `rfl`-grade or close to it, and none may depend on
`sorryAx`. -/

#print axioms asMutBorrow?_flip_eq_none
#print axioms asMutBorrowB?_flip_eq_none
#print axioms asMutBorrow?_single_flip_eq_none
#print axioms asMutBorrowB?_routes_to_the_narrow_view
#print axioms descMutLoanSame?_contra_mutLoanSame_eq_none
#print axioms descShrLoanRight?_contra_shrLoanRight_eq_none
#print axioms descShrLoanDeadLeft?_contra_shrLoanDeadLeft_eq_none
#print axioms descMutLoanRight?_contra_eq_none
#print axioms asBoxB?_routes_to_the_F_view
#print axioms descMutLoanSame?_cov_mutLoanSame_isSome

end ModelResidue
end BorrowCheck.BC
