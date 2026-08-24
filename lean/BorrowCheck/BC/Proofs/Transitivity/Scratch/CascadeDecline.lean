/-
  Scratch.CascadeDecline — the per-arm decline facts for `composeFuel`'s
  eighteen-way dispatch cascade (`SubtypeTCompose.lean:1994`).

  ⛔ RETIRED — "eighteen-way".  **The cascade is NINETEEN-way**: `composeMutLoanRightInv`
  dispatches at position 18, between `composeForgetGateInv` and `composeLoanCancel`
  (read off `composeFuel`'s own `match` cascade; `Assembly.globalCoverageA` is the
  authoritative list).  ⚠ Nothing in this file is falsified by the correction — every
  fact here is *per-arm* and none quantifies over "all the arms" — but an inference of
  the form "all eighteen decline ⇒ the fall-through is reached" drawn from this file
  would be invalid.  Re-count against `composeFuel`, never against this line.

  For each arm the cascade reads

      match <guard> … with
      | some r => r
      | none   => <next arm>

  so "this arm contributes nothing to the fall-through" is exactly

      the guard's view is `none`  ⇒  the guard is `none`.

  ⚠ Three deliberate choices, each of which this project paid for once already:

  * every fact is stated as an **implication**, never as a `match` — a `match` in
    the *statement* makes `split` pick the statement's match instead of the
    function's;
  * every proof establishes only the **weakest sufficient** fact and **never
    unfolds the `some` branch**, so nothing here depends on a guard's payload;
  * no proof indexes positionally into a disjunction, so none is sensitive to a
    `ViewFires` disjunct being added, reordered **or replaced**.

  Provenance: **[MC]** machine-checked here.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockAdjacency
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub

namespace BorrowCheck.BC
namespace CascadeDecline

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}
variable (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
variable (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
variable (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))

/-! ## The ten uniform arms

Each guard is `match view with | none => none | some _ => some …`, so the decline
is one `split` and a contradiction on the equation `split` supplies. -/

/-- **Arm 1 — `composeBox`.** **[MC]** -/
theorem composeBox_eq_none_of_view
    (hv : GenChain.asBox? w.1 w.2.2.2.1 = none) :
    composeBox hwa hwb c hr hf w rec = none := by
  unfold composeBox
  split
  · rfl
  · rename_i h; rw [hv] at h; exact absurd h (by simp)

/-- **Arm 2 — `composeTuple`.** **[MC]** -/
theorem composeTuple_eq_none_of_view
    (hv : GenChain.asTuple? w.1 w.2.2.2.1 = none) :
    composeTuple hwa hwb c hr hf w rec = none := by
  unfold composeTuple
  split
  · rfl
  · rename_i h; rw [hv] at h; exact absurd h (by simp)

/-- **Arm 3 — `composeMutLoan`.** **[MC]** -/
theorem composeMutLoan_eq_none_of_view (hv : (w.1).asMutLoan? = none) :
    composeMutLoan hwa hwb c hr hf w rec = none := by
  unfold composeMutLoan
  split
  · rfl
  · rename_i h; rw [hv] at h; exact absurd h (by simp)

/-- **Arm 4 — `composeShrLoan`.** **[MC]** -/
theorem composeShrLoan_eq_none_of_view (hv : (w.1).asShrLoan? = none) :
    composeShrLoan hwa hwb c hr hf w rec = none := by
  unfold composeShrLoan
  split
  · rfl
  · rename_i h; rw [hv] at h; exact absurd h (by simp)

/-- **Arm 5 — `composeMutBorrow`.** **[MC]** -/
theorem composeMutBorrow_eq_none_of_view (hv : (w.1).asMutBorrow? = none) :
    composeMutBorrow hwa hwb c hr hf w rec = none := by
  unfold composeMutBorrow
  split
  · rfl
  · rename_i h; rw [hv] at h; exact absurd h (by simp)

/-- **Arm 6 — `composeMutLoanSame`.** **[MC]** -/
theorem composeMutLoanSame_eq_none_of_view (hv : (w.1).asMutLoanSame? = none) :
    composeMutLoanSame hwa hwb c hr hf w rec = none := by
  unfold composeMutLoanSame
  split
  · rfl
  · rename_i h; rw [hv] at h; exact absurd h (by simp)

/-- **Arm 7 — `composeShrLoanRight`.** **[MC]** -/
theorem composeShrLoanRight_eq_none_of_view (hv : (w.1).asShrLoanRight? = none) :
    composeShrLoanRight hwa hwb c hr hf w rec = none := by
  unfold composeShrLoanRight
  split
  · rfl
  · rename_i h; rw [hv] at h; exact absurd h (by simp)

/-- **Arm 8 — `composeMutLoanDeadLeft`.** **[MC]** -/
theorem composeMutLoanDeadLeft_eq_none_of_view
    (hv : (w.1).asMutLoanDeadLeft? = none) :
    composeMutLoanDeadLeft hwa hwb c hr hf w rec = none := by
  unfold composeMutLoanDeadLeft
  split
  · rfl
  · rename_i h; rw [hv] at h; exact absurd h (by simp)

/-- **Arm 9 — `composeShrLoanDeadLeft`.** **[MC]** -/
theorem composeShrLoanDeadLeft_eq_none_of_view
    (hv : (w.1).asShrLoanDeadLeft? = none) :
    composeShrLoanDeadLeft hwa hwb c hr hf w rec = none := by
  unfold composeShrLoanDeadLeft
  split
  · rfl
  · rename_i h; rw [hv] at h; exact absurd h (by simp)

/-- **Arm 10 — `composeLoanCancel`.**  ⚠ Included for completeness of the
    cascade even though this arm is owned elsewhere: the decline fact itself is
    the same one `split`.  ⛔ It says nothing about *when* the view is `none`,
    which is the part that is not mine. **[MC]** -/
theorem composeLoanCancel_eq_none_of_view (hv : (w.1).asLoanCancelBlk? = none) :
    composeLoanCancel hwa hwb c hr hf w rec = none := by
  unfold composeLoanCancel
  split
  · rfl
  · rename_i h; rw [hv] at h; exact absurd h (by simp)

end CascadeDecline

/-! ## The deviant-signature arm

⚠ `composeShrBorrow` takes `hD, hwa, c, w` and **none** of `hwb`, `hr`, `hf`,
`rec` (`SubtypeTCompose.lean:1427-1430`).  A wiring pass that assumed a uniform
argument list would not typecheck here. -/

namespace CascadeDecline

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}

/-- **Arm 11 — `composeShrBorrow`.** **[MC]** -/
theorem composeShrBorrow_eq_none_of_view (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (c : GenChain D Δ Γ p a b) (w : Normalised c)
    (hv : (w.1).asShrBorrow? = none) :
    composeShrBorrow hD hwa c w = none := by
  unfold composeShrBorrow
  split
  · rfl
  · rename_i h; rw [hv] at h; exact absurd h (by simp)

/-! ## The two gated-before-the-view arms

⚠ `composeMutLoanRight` and `composeMutLoanRightContra` match a **walk** before
their view, so the decline needs two `split`s rather than one.  The statement is
still only about the view: whichever way the walk goes, a `none` view sends the
guard to `none`. -/

/-- **Arm 12 — `composeMutLoanRight`.**  ⚠ Not uniform: besides the walk it
    **`cases p`** first, returning `none` at contravariant and invariant
    *regardless of the view*.  So the decline needs a variance split before the
    two `split`s — one extra tactic, not a new idea. **[MC]** -/
theorem composeMutLoanRight_eq_none_of_view
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (w.1).asMutLoanRight? = none) :
    composeMutLoanRight hwa hwb c hr hf w rec = none := by
  cases p with
  | contravariant => rfl
  | invariant => rfl
  | covariant =>
      unfold composeMutLoanRight
      dsimp only
      split
      · rfl
      · split
        · rfl
        · rename_i h; rw [hv] at h; exact absurd h (by simp)

/-- **Arm 13 — `composeMutLoanRightContra`.**  ⚠ The mirror: `none` at
    **covariant and invariant** regardless of the view, then a walk before the
    view at contravariant. **[MC]** -/
theorem composeMutLoanRightContra_eq_none_of_view
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : (w.1).asMutLoanRightFirstScan? = none) :
    composeMutLoanRightContra hwa hwb c hr hf w rec = none := by
  cases p with
  | covariant => rfl
  | invariant => rfl
  | contravariant =>
      unfold composeMutLoanRightContra
      dsimp only
      split
      · rfl
      · split
        · rfl
        · rename_i h; rw [hv] at h; exact absurd h (by simp)

/-! ## The two header arms

⚠ `composeAdt` and `composeField` do **not** read a chain view directly: both
open with `match composeHeader … with | none => none` (`SubtypeTCompose.lean:399`
and `:1284`), so they share one gate.  The decline therefore factors through
`composeHeader`, and `composeHeader`'s own decline is keyed on `asAdtHeader?`. -/

/-- **Arm 14a — `composeHeader` itself.** **[MC]** -/
theorem composeHeader_eq_none_of_view
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : GenChain.asAdtHeader? w.1 = none) :
    composeHeader hwa hwb c hr hf w rec = none := by
  unfold composeHeader
  split
  · rfl
  · rename_i h; rw [hv] at h; exact absurd h (by simp)

/-- **Arm 14 — `composeAdt`.** **[MC]** -/
theorem composeAdt_eq_none_of_view
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : GenChain.asAdtHeader? w.1 = none) :
    composeAdt hwa hwb c hr hf w rec = none := by
  unfold composeAdt
  rw [composeHeader_eq_none_of_view hwa hwb c hr hf w rec hv]

/-- **Arm 15 — `composeField`.** **[MC]** -/
theorem composeField_eq_none_of_view (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hv : GenChain.asAdtHeader? w.1 = none) :
    composeField hD hwa hwb c hr hf w rec = none := by
  unfold composeField
  rw [composeHeader_eq_none_of_view hwa hwb c hr hf w rec hv]

/-! # The mirror — `view = some → guard = some`

⚠ The facts above are `view = none → guard = none`.  The `sorry` sits where every
guard has *already* returned `none`, so contradicting `ViewFires` there needs the
**converse**.  Most of it is already merged in `Scratch/HoleGuards.lean`
(`guard_isSome_of_view` and its eleven siblings, plus
`composeMutLoanRightContra_isSome_of_view_of_walk`); what follows is the piece
that was missing, and the law it forces.

## ⚠⚠ The polarity law — and ⛔ a RETRACTION

`composeMutLoanRight` and `composeMutLoanRightContra` each `cases p` and return
`none` at two variances **regardless of the view**:

| arm | fires only at | `none` regardless of view at |
| --- | --- | --- |
| `composeMutLoanRight`      | **covariant**     | contravariant, invariant |
| `composeMutLoanRightContra`| **contravariant** | covariant, invariant |

⛔⛔ **RETRACTED — an earlier version of this section concluded from the table
that "neither arm fires at `invariant`, so a chain whose view fires there is
claimed by neither, and disjuncts 13/14 need a three-way polarity split".
That conclusion is FALSE, and the four theorems below do NOT support it.**

**[SRC]** the views are themselves variance-restricted, at
`MutLoanRight.lean:63-79` and `:573-591`:

* `SubtypeVT.descMutLoanRight?` — `covariant` productive, `contravariant _ =>
  exact none`, `invariant _ _ => exact none`;
* `SubtypeVT.descMutLoanRightFirst?` — `covariant _ => exact none`,
  `contravariant` productive, `invariant _ _ => exact none`.

⚠⚠ So `asMutLoanRight?` fires **only** at covariant and `asMutLoanRightFirst?`
**only** at contravariant.  **At `invariant` neither view fires at all**, so
nothing is claimed there and nothing is orphaned.  The arms are covariant-only
and contravariant-only *together*, with no gap between them.

⚠⚠⚠ **Therefore all four theorems below are VACUOUS BY VIEW RESTRICTION**: their
`_hv` hypothesis is *uninhabitable* at the variance each fixes.  They are true,
and they correctly document that **the arm declines off-variance** — which is
useful for the wall argument — **but they are NOT controls, and no claim about
an uncovered chain may be derived from them.**

⚠ The lesson, kept because it cost a false alarm: **a `rfl` proof that never uses
its hypothesis demonstrates nothing about the hypothesis.**  A control is only a
control once its premise is shown *satisfiable*.

⚠ Note also, for anyone tempted to prove the vacuity at chain level: it does not
follow by a naive `cases` on the element, because `Gen.flip` **swaps the
variance index**, so a covariant chain may still contain a flipped element.  The
restriction is clean at `SubtypeVT.desc…?` and gets harder above it. -/

section Polarity

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}

/-- ⚠ **Necessity, arm 12 at contravariant.**  The view **fires** — `hv` is
    present and unused — and the guard is still `none`. **[MC]** -/
theorem composeMutLoanRight_eq_none_contravariant
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .contravariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (_hv : (GenChain.asMutLoanRight? w.1).isSome = true) :
    composeMutLoanRight hwa hwb c hr hf w rec = none := rfl

/-- ⚠ **Necessity, arm 12 at invariant.** **[MC]** -/
theorem composeMutLoanRight_eq_none_invariant
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .invariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (_hv : (GenChain.asMutLoanRight? w.1).isSome = true) :
    composeMutLoanRight hwa hwb c hr hf w rec = none := rfl

/-- ⚠ **Necessity, arm 13 at covariant.** **[MC]** -/
theorem composeMutLoanRightContra_eq_none_covariant
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (_hv : (GenChain.asMutLoanRightFirst? w.1).isSome = true) :
    composeMutLoanRightContra hwa hwb c hr hf w rec = none := rfl

/-- ⚠⚠ **Necessity, arm 13 at invariant — the one that matters.**  With
    `composeMutLoanRight_eq_none_invariant` this shows **both** arms decline at
    `invariant` while their views fire. **[MC]** -/
theorem composeMutLoanRightContra_eq_none_invariant
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .invariant a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (_hv : (GenChain.asMutLoanRightFirst? w.1).isSome = true) :
    composeMutLoanRightContra hwa hwb c hr hf w rec = none := rfl

/-! ### ⚠ Arm 12's mirror — BLOCKED, and the blocker is not a variance issue

`composeMutLoanRight_isSome_of_view_of_walk` (covariant + walk + view ⇒ the guard
fires) is **not** proved here.  The four necessity theorems above are unaffected;
this is the positive half only.

⚠ **Why it resists.**  Arm 12's `some` branch is unconditionally
`some (build …)` — **[SRC]** `SubtypeTCompose.lean:1589-1599`, confirmed by
reading, not assumed — but it is written as a tactic block that (i) `have`s
`hrc'`, which depends on the *whole* payload `v`, and then (ii) `obtain`s `v`
into seven components, splitting the Subtype's `Descends ∧ Sublist`.

After `split`, discharging the goal by reduction requires rebuilding `v`, and the
rebuilt payload leaves

```
And.rec (motive := …) (fun left right hmlr hrc' => some (…)) ⋯ ⋯ ⋯
```

⚠⚠ **stuck on `And.rec` applied to an opaque `Prop` proof.**  `And` is a `Prop`
conjunction, so its recursor cannot iota-reduce on a proof that is not a
constructor application, and `rfl` fails with *"not definitionally equal"*.
Destructuring at arity 5, 6, 7 and with explicit nesting all reach the same wall.

⚠ **This is arm-specific, and that is the finding.**  The *same* script proves
arm 13's mirror (`composeMutLoanRightContra_isSome_of_view_of_walk`, merged in
`Scratch/HoleGuards.lean`), whose payload carries `Descends ∧ Subperm`.  So
"uniform" does not survive contact here: two arms of identical outward shape
differ in whether the mirror falls to reduction.

⚠ **A route, not attempted**: generalise the payload before `split` (so `v`
stays a variable and no `And.rec` is created), or discharge the stuck recursor by
proof irrelevance. Neither is a one-liner, which is why this is reported rather
than forced. -/

end Polarity

end CascadeDecline
end BorrowCheck.BC

/-! ## Axiom audit — every declaration in this module -/

section AxiomAudit
open BorrowCheck.BC.CascadeDecline
#print axioms composeBox_eq_none_of_view
#print axioms composeTuple_eq_none_of_view
#print axioms composeMutLoan_eq_none_of_view
#print axioms composeShrLoan_eq_none_of_view
#print axioms composeMutBorrow_eq_none_of_view
#print axioms composeMutLoanSame_eq_none_of_view
#print axioms composeShrLoanRight_eq_none_of_view
#print axioms composeMutLoanDeadLeft_eq_none_of_view
#print axioms composeShrLoanDeadLeft_eq_none_of_view
#print axioms composeLoanCancel_eq_none_of_view
#print axioms composeShrBorrow_eq_none_of_view
#print axioms composeMutLoanRight_eq_none_of_view
#print axioms composeMutLoanRightContra_eq_none_of_view
#print axioms composeHeader_eq_none_of_view
#print axioms composeAdt_eq_none_of_view
#print axioms composeField_eq_none_of_view
#print axioms composeMutLoanRight_eq_none_contravariant
#print axioms composeMutLoanRight_eq_none_invariant
#print axioms composeMutLoanRightContra_eq_none_covariant
#print axioms composeMutLoanRightContra_eq_none_invariant
end AxiomAudit
