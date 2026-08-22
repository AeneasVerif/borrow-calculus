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

⚠⚠ **REWRITTEN after step 1 landed `Gen.asMutBorrowF?` in shipped
`Step/Loans.lean`.**  The previous version of this section asserted

```lean
(Gen.flip g).asMutBorrowB? = none := rfl
```

and that is now **FALSE**: `asMutBorrowB?`'s catch-all was repointed from the
narrow `Gen.asMutBorrow?` to the new `Gen.asMutBorrowF?`, whose `flip` arm reads
*through* the flip.  The build broke here, which is exactly what this file was
written to do — a dispatch change could not pass silently.

⚠⚠ **But the residue is unchanged, and §1 now says WHY at one level deeper.**
`asMutBorrowF?`'s flip arm calls `g₀.asMutBorrow?` — the **narrow** view — and
there is **no `Gen.asMutBorrowBlk?`** (`asMutLoanBlk?`, `asShrLoanBlk?` and
`asShrBorrowBlk?` all exist; the mutable-borrow one does not).  The narrow view
is `none` on a `Gen.subst`, and §A's chains are `flip(subst at mutBorrow)`.
**So the gap moved down one layer rather than closing.** -/

/-- ✅ **Unchanged by step 1: the NARROW view still refuses a flip outright.**
    `Gen.asMutBorrow?`'s `flip` arm is still a bare `| flip _ => exact none`. -/
theorem asMutBorrow?_flip_eq_none {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) : (Gen.flip g).asMutBorrow? = none := rfl

/-- ⚠⚠ **CHANGED BY STEP 1.**  The wide view no longer routes to the narrow one;
    it routes to `Gen.asMutBorrowF?`.  This is the line that broke, restated as
    the new truth. -/
theorem asMutBorrowB?_routes_to_the_F_view {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) :
    (Gen.flip g).asMutBorrowB? = (Gen.flip g).asMutBorrowF? := rfl

/-- ✅✅ **THE NEW §1, and it is an `iff` so it fires in BOTH directions.**

    A flipped element is read by the wide view **exactly when the narrow view
    reads what it wraps**.  If step 1 is ever reverted, the `←` direction
    fails; if an `asMutBorrowBlk?` is added and routed in, the `→` direction
    fails.  Either way this file breaks rather than rotting. -/
theorem asMutBorrowB?_flip_eq_none_iff {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) :
    (Gen.flip g).asMutBorrowB? = none ↔ g.asMutBorrow? = none := by
  -- ⚠ `<;> simp` rather than `; simp`: the two branches leave different goals
  -- and the linter's suggested `(tac1; tac2)` does not discharge both.
  cases h : g.asMutBorrow? <;>
    simp only [Gen.asMutBorrowB?, Gen.asMutBorrowF?, h] <;> simp

/-- ⛔⛔ **WHY THE §A RESIDUE SURVIVES STEP 1.**  Whenever the narrow view
    refuses what the flip wraps — and it refuses **every `Gen.subst`**, which is
    precisely §A's shape — the element is still read by nothing.

    ⚠ The widening reads through the flip but then lands on a view that has no
    block arm, and no `Gen.asMutBorrowBlk?` exists to give it one. -/
theorem asMutBorrowB?_flip_still_none_of_narrow_none {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.asMutBorrow? = none) :
    (Gen.flip g).asMutBorrowB? = none :=
  (asMutBorrowB?_flip_eq_none_iff g).mpr h

/-- ✅ **NON-VACUITY, and it is the proof that step 1 is NOT a no-op.**
    Where the narrow view *does* read, the wide view now reads through the flip
    — which it did not before step 1.  ⚠ Revert the edit and this fails. -/
theorem asMutBorrowB?_flip_now_fires {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (w) (h : g.asMutBorrow? = some w) :
    ((Gen.flip g).asMutBorrowB?).isSome = true := by
  simp only [Gen.asMutBorrowB?, Gen.asMutBorrowF?, h]
  rfl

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

/-- ✅ **The contrast for §1.**  `Gen.asBoxB?` routes a flipped element to
    `Gen.asBoxF?`.

    ⚠⚠ **Since step 1, `asMutBorrowB?` routes to `asMutBorrowF?` too — so the
    ROUTING is now symmetric and the asymmetry has moved one level down**:
    `asBoxF?`'s flip arm calls `g₀.asBox?`, which **does** have a block arm via
    `asBoxLeF?`/the `.both` case, whereas `asMutBorrowF?`'s flip arm calls
    `g₀.asMutBorrow?`, which has **no block arm at all** and no
    `Gen.asMutBorrowBlk?` to supply one.  That, not flip-transparency, is now
    what keeps §A's chains unread. -/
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
#print axioms asMutBorrowB?_routes_to_the_F_view
#print axioms asMutBorrowB?_flip_eq_none_iff
#print axioms asMutBorrowB?_flip_still_none_of_narrow_none
#print axioms asMutBorrowB?_flip_now_fires
#print axioms descMutLoanSame?_contra_mutLoanSame_eq_none
#print axioms descShrLoanRight?_contra_shrLoanRight_eq_none
#print axioms descShrLoanDeadLeft?_contra_shrLoanDeadLeft_eq_none
#print axioms descMutLoanRight?_contra_eq_none
#print axioms asBoxB?_routes_to_the_F_view
#print axioms descMutLoanSame?_cov_mutLoanSame_isSome

end ModelResidue
end BorrowCheck.BC
