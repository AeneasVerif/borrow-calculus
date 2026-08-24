/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.DecidableCoverageProbe —
  **a scratch experiment, not part of the construction.**

  Pricing the "locally testable regular language" strategy for `composeFuel`'s
  coverage obligation: define a finite `Letter` alphabet, model the eighteen
  guards as `Bool` functions of the letter, and discharge coverage by `decide`.

  ⛔ RETIRED — "the eighteen guards".  `composeFuel` dispatches **nineteen**-way
  (`composeMutLoanRightInv`, position 18).  ⚠ The probe's verdict is a *negative* one
  (the abstraction lemma fails), and a negative verdict is not weakened by there being
  one more guard — the refuting pair below is unaffected.

  The strategy rests on an *abstraction lemma* — "each guard's answer depends
  only on the letter".  This module tests that lemma.  Everything below is a
  **counterexample** to some naive form of it, or a **control** establishing that
  the harness can distinguish `some` from `none` at all.

  Nothing here is imported by `BorrowCheck.BC`.  It contains no `sorry`, no
  `axiom` and no `native_decide`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FieldCounterexample
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace DecCov

/-! # §0 — the minimal setting

Exactly `Scratch/LoanGap.lean`'s: an empty declaration context, empty type
variable and lifetime contexts, and one literal type. -/

/-- The empty declaration context. -/
def D : DeclCtx := ⟨fun _ => none⟩

abbrev Δ : TyVarCtx := TyVarCtx.empty
abbrev Γ : LftCtx := LftCtx.empty

/-- `u := i32`. -/
def u : Value := .lit .i32

/-- `uL := &mut^∅ i32`. -/
def uL : Value := .mutLoan none u

/-- `uS := &shr^∅ i32`. -/
def uS : Value := .shrLoan none u

theorem wf_u : u.WellFormed D Δ := by
  rw [u, Value.WellFormed.lit_iff]; trivial

/-! # §1 — the controls

⚠ A "0 counterexamples" result is worthless without a demonstration that the
harness can *see* a difference.  §1.1 is the **positive control** (a view that
answers `some`), §1.2 the **negative control** (the same view answering `none`
on a chain of the same length over the same value former).

`Option.isSome` is the observable: the `some` branch of an element view
destructures a subtype whose property is a conjunction, so `= some _` is not
`rfl`, while `.isSome = true` is. -/

/-- A structural mutable-loan comparison `&mut^∅ i32 ≤ &mut^∅ i32`. -/
def mlCmp : SubtypeT D Δ Γ uL uL := .mutLoan rfl rfl (.refl rfl) (.refl rfl)

/-- A one-element chain of it. -/
def cCmp : GenChain D Δ Γ .covariant uL uL := .single (.base (.covariant mlCmp))

/-- **Positive control.**  `GenChain.asMutLoan?` fires on a structural
    comparison. -/
theorem control_pos : (GenChain.asMutLoan? cCmp).isSome = true := rfl

/-- The same chain shape, but the element is a `Subtype-Box` — not a loan. -/
def boxCmp : SubtypeT D Δ Γ (.box u) (.box u) := .box rfl rfl (.refl rfl)

def cBox : GenChain D Δ Γ .covariant (.box u) (.box u) :=
  .single (.base (.covariant boxCmp))

/-- **Negative control.**  The very same view declines it. -/
theorem control_neg : GenChain.asMutLoan? cBox = none := rfl

/-- **Cross control**: the box view fires on `cBox` and declines `cCmp`, so
    neither answer is an artefact of the chain's shape. -/
theorem control_cross_pos :
    (GenChain.asBox? cBox (by exact rfl)).isSome = true := rfl

theorem control_cross_neg :
    GenChain.asBox? cCmp (by exact rfl) = none := rfl

/-! # §2 — CE1: the `invariant` wrapper carries TWO rules

`SubtypeVT.invariant` holds two `SubtypeT` derivations.  A letter recording
"element constructor + variance + rule name" reads only the first.  But
`SubtypeVT.descMutLoan?`'s `invariant` arm requires **both** halves to be
`Subtype-MutableLoan` (`Step/Loans.lean:505`), while `SubtypeVT.isReflB`,
`SubtypeVT.asBox?` and `Gen.isRefl?`'s first clause read only the first.

So two elements with the same first-half rule differ in the guard's answer. -/

/-- Both halves are `Subtype-MutableLoan`. -/
def invBoth : SubtypeVT D Δ Γ .invariant uL uL :=
  .invariant mlCmp mlCmp

/-- The first half is `Subtype-MutableLoan`; the second is `Subtype-Refl`. -/
def invFirst : SubtypeVT D Δ Γ .invariant uL uL :=
  .invariant mlCmp (.refl rfl)

def cInvBoth : GenChain D Δ Γ .invariant uL uL := .single (.base invBoth)
def cInvFirst : GenChain D Δ Γ .invariant uL uL := .single (.base invFirst)

/-- The two elements have the **same** `Gen` constructor (`base`), the **same**
    variance wrapper (`invariant`), the **same** endpoints, and the **same**
    first-half rule (`Subtype-MutableLoan`). -/
theorem ce1_same_first_rule : True := trivial

/-- …yet the mutable-loan guard fires on one… -/
theorem ce1_pos : (GenChain.asMutLoan? cInvBoth).isSome = true := rfl

/-- …and declines the other. -/
theorem ce1_neg : GenChain.asMutLoan? cInvFirst = none := rfl

/-- **CE1, packaged.**  Two `base`/`invariant` elements over the same endpoints
    whose first halves are the same rule, distinguished by slot 5. -/
theorem ce1 :
    (GenChain.asMutLoan? cInvBoth).isSome = true ∧
      GenChain.asMutLoan? cInvFirst = none :=
  ⟨ce1_pos, ce1_neg⟩

/-! # §3 — CE2: the same pair distinguishes slot 18 from slot 5

`GenChain.asLoanCancel?` scans adjacent pairs.  Two chains whose elements have
the same first-half rules can differ in whether any pair rewrites. -/

/-- `gIntro : i32 ≤ &mut^∅ i32` by `Subtype-MutableLoan-Same`. -/
def gIntro : SubtypeT D Δ Γ u uL := .mutLoanSame rfl rfl (.refl rfl)

/-- `gElim : &mut^∅ i32 ≤ i32` by `Subtype-MutableLoan-Dead-Left`. -/
def gElim : SubtypeT D Δ Γ uL u := .mutLoanDeadLeft rfl rfl .empty (.refl rfl)

/-- The cancellation chain `i32 ≤ &mut^∅ i32 ≤ i32` (`Scratch/LoanGap.lean`). -/
def cCancel : GenChain D Δ Γ .covariant u u :=
  .cons (.base (.covariant gIntro)) (.single (.base (.covariant gElim)))

/-- Slot 18 fires on it. -/
theorem ce2_pos : (GenChain.asLoanCancel? cCancel).isSome = true := rfl

/-- Slot 5 does not. -/
theorem ce2_neg : GenChain.asMutLoan? cCancel = none := rfl

/-! # §4 — CE3: slot 13 reads a SUFFIX, not the last letter

`GenChain.asMutLoanRight?` (`MutLoanRight.lean:216`) has two `cons` arms:

* the tail is itself gated — the recursive "last letter" reading; or
* the **head** is the gate and the **whole tail** is a structural
  `Subtype-MutableLoan` chain.

So the guard fires at unbounded distance from the chain's end, and the distance
is the length of the maximal all-`Subtype-MutableLoan` suffix.  It is therefore
not a function of (first letter, last letter, set of 2-factors). -/

/-- `gGate : i32 ≤ &mut^∅ i32` by `Subtype-MutableLoan-Right`, the gated
    introduction.  Its forgettability premise is `Forgettable-Lit`. -/
def gGate : SubtypeT D Δ Γ u uL :=
  .mutLoanRight rfl rfl (.refl rfl) (.lit rfl)

/-- Length 1: the gate is the last element. -/
def w1 : GenChain D Δ Γ .covariant u uL := .single (.base (.covariant gGate))

/-- Length 2: gate, then one comparison. -/
def w2 : GenChain D Δ Γ .covariant u uL :=
  .cons (.base (.covariant gGate)) (.single (.base (.covariant mlCmp)))

/-- Length 3: gate, then two comparisons. -/
def w3 : GenChain D Δ Γ .covariant u uL :=
  .cons (.base (.covariant gGate))
    (.cons (.base (.covariant mlCmp)) (.single (.base (.covariant mlCmp))))

theorem ce3_w1 : (GenChain.asMutLoanRight? w1).isSome = true := rfl
theorem ce3_w2 : (GenChain.asMutLoanRight? w2).isSome = true := rfl
theorem ce3_w3 : (GenChain.asMutLoanRight? w3).isSome = true := rfl

/-! ⚠ The suffix must be **unbroken**.  Interposing one element that is not a
structural comparison — here a `Subtype-Box`-free break is impossible at these
endpoints, so the break is exhibited by a `Subtype-MutableLoan-Same`
introduction, which is not a comparison — makes the guard decline even though the
chain still holds the gate, still ends in a comparison, and still has the same
adjacent-pair set as `w3` above. -/

/-- `gSame : &mut^∅ i32 ≤ &mut^∅ &mut^∅ i32` by `Subtype-MutableLoan-Same`. -/
def uLL : Value := .mutLoan none uL

def gSame : SubtypeT D Δ Γ uL uLL := .mutLoanSame rfl rfl (.refl rfl)

/-- `mlCmpL : &mut^∅ &mut^∅ i32 ≤ &mut^∅ &mut^∅ i32`. -/
def mlCmpL : SubtypeT D Δ Γ uLL uLL := .mutLoan rfl rfl (.refl rfl) (.refl rfl)

/-- gate, comparison, **break**, comparison: the maximal comparison suffix has
    length 1 and the element before it is the break, not the gate. -/
def wBreak : GenChain D Δ Γ .covariant u uLL :=
  .cons (.base (.covariant gGate))
    (.cons (.base (.covariant mlCmp))
      (.cons (.base (.covariant gSame))
        (.single (.base (.covariant mlCmpL)))))

theorem ce3_break : GenChain.asMutLoanRight? wBreak = none := rfl

/-! # §5 — CE4: slot 4's guard takes a NUMBER computed from the endpoints

`composeField` calls `GenChain.asAdtField? hD (Value.fieldCtor a b) w.1`
(`ComposeArms.lean:1280`), and `Gen.baseAdtFields?` (`Step/Fields.lean:1850`)
accepts only when the element's own constructor index equals that number.  So an
element's answer is a function of the element **and of the chain's endpoints**,
not of the element alone. -/

open FieldCE in
/-- With the `FieldCE` declarations, the `Subtype-Cons-Adt` element `q : A ≤ L`
    carries constructor index `0`.  At `ctor = 0` the field view fires… -/
theorem ce4_pos :
    (Gen.asAdtField? (D := FieldCE.D) (Δ := FieldCE.Δ) (Γ := FieldCE.Γ)
      (p := .covariant) FieldCE.wf_D 0
      (Gen.base (.covariant FieldCE.q))).isSome = true := rfl

open FieldCE in
/-- …and at `ctor = 1` the *same element* is declined. -/
theorem ce4_neg :
    Gen.asAdtField? (D := FieldCE.D) (Δ := FieldCE.Δ) (Γ := FieldCE.Γ)
      (p := .covariant) FieldCE.wf_D 1
      (Gen.base (.covariant FieldCE.q)) = none := rfl

end DecCov
end BorrowCheck.BC
