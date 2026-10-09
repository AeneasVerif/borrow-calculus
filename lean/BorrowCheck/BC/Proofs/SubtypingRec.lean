/-
  BorrowCheck.BC.Proofs.SubtypingRec — restricted recursors for the BC
  subtyping block.

  `SharedSubtype`, `SharedSubtypeV`, `Subtype`, `SubtypeV` and `Forgettable` are
  one mutual block, because `SharedSubtype-FnPtr` compares the types of function
  pointers with the regular subtyping judgement. Most proofs are about one half
  of the block only; these recursors give them the shape of the recursor of that
  half:

  * `SharedSubtype.recShared` — motives for `SharedSubtype` and `SharedSubtypeV`;
    the regular subtyping premises of `SharedSubtype-FnPtr` get no induction
    hypothesis;
  * `Subtype.recSub` / `Forgettable.recSub` — motives for `Subtype`, `SubtypeV`
    and `Forgettable`; the shared-subtyping premise of `Subtype-SharedBorrow`
    gets no induction hypothesis, and the forgettability cases are named with an
    `f` prefix (`fBox`, `fFnPtr`, …).
-/
module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.Tactics.RestrictRec

@[expose] public section

namespace BorrowCheck.BC

derive_restricted_rec SharedSubtype.recShared from SharedSubtype.rec keeping [1, 2]
derive_restricted_rec Subtype.recSub from Subtype.rec keeping [3, 4, 5] fprefixing [5]
derive_restricted_rec Forgettable.recSub from Forgettable.rec keeping [3, 4, 5] fprefixing [5]

attribute [elab_as_elim] SharedSubtype.recShared Subtype.recSub Forgettable.recSub

/-- Merges the two families of hypotheses of `SharedSubtype-Adt` (marked and
    unmarked type parameters) into one. -/
theorem forall_of_callableSplit {c : Nat → Bool} {n : Nat} {P : ∀ j, j < n → Prop}
    (htrue : ∀ j (hj : j < n), c j = true → P j hj)
    (hfalse : ∀ j (hj : j < n), c j = false → P j hj) : ∀ j (hj : j < n), P j hj := by
  intro j hj
  cases hc : c j
  case false => exact hfalse j hj hc
  case true => exact htrue j hj hc

end BorrowCheck.BC

end
