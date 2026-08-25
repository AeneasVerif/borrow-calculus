/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantRemeasureBothShapes —
  ⭐ **laneQuant's dispatcher extensions for the `both` case of
  `QuantRemeasure.normal_noRefl_hasElemViewQ`.**

  `Block1Dispatch` ships the `box` and `tuple` head-dispatchers (from a matched
  half-reader `g.asXF?` plus `g'.HasElemView`, collapse the 15-way `g'` view to
  the matched shape by the head-extraction family).  This module adds the
  **mutable-loan and shared-loan** congruence dispatchers on the same pattern,
  closing the loan congruence sub-cases of the `both` induction step.

  ⚠ The `mutBorrow`/`shrBorrow` congruence heads do NOT dispatch this way: the
  `forgetGate` view's second endpoint ranges over `{bot, mutBorrow, shrBorrow}`,
  so a `both(mutBorrow-cong, mutBorrowDeadRight-gate)` cross survives the head
  test.  Only heads ∉ that gate set (box, tuple, mutLoan, shrLoan) dispatch
  cleanly.  See `reports/report-laneQuant-hev.md`.

  ⛔ Nothing here touches `Step/`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Dispatch

namespace BorrowCheck.BC
namespace QuantRemeasureBothShapes

open Block1Dispatch

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}

/-- On a **covariant** element, `asMutLoanB?` (block reader) is `asMutLoanF?`
    (front reader) — neither peels a `flip` because a covariant element is never
    a `both`, and `asMutLoanF?` differs from `asMutLoanBlk?` only on `flip`. -/
theorem asMutLoanF?_isSome_of_B (g : Gen D Δ Γ .covariant a b)
    (h : g.asMutLoanB?.isSome = true) : g.asMutLoanF?.isSome = true := by
  suffices H : ∀ {p} (g : Gen D Δ Γ p a b), p = .covariant →
      g.asMutLoanB?.isSome = true → g.asMutLoanF?.isSome = true from H g rfl h
  intro p g hp h
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | flip _ => exact h
  | both _ _ => exact absurd hp (by simp)

theorem asShrLoanF?_isSome_of_B (g : Gen D Δ Γ .covariant a b)
    (h : g.asShrLoanB?.isSome = true) : g.asShrLoanF?.isSome = true := by
  suffices H : ∀ {p} (g : Gen D Δ Γ p a b), p = .covariant →
      g.asShrLoanB?.isSome = true → g.asShrLoanF?.isSome = true from H g rfl h
  intro p g hp h
  cases g with
  | base _ => exact h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact h
  | flip _ => exact h
  | both _ _ => exact absurd hp (by simp)

/-- `asMutLoanRightFirst?` is contravariant-only: `none` off contravariant. -/
theorem asMutLoanRightFirst?_none_of_ne_contravariant {p : Variance}
    (g : Gen D Δ Γ p a b) (hp : p ≠ .contravariant) :
    g.asMutLoanRightFirst? = none := by
  cases g with
  | base h =>
      cases h with
      | covariant _ => rfl
      | contravariant _ => exact absurd rfl hp
      | invariant _ _ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

/-- `asForgetGateFirst?` is contravariant-only: `none` off contravariant. -/
theorem asForgetGateFirst?_none_of_ne_contravariant {p : Variance}
    (g : Gen D Δ Γ p a b) (hp : p ≠ .contravariant) :
    g.asForgetGateFirst? = none := by
  cases g with
  | base h =>
      cases h with
      | covariant _ => rfl
      | contravariant _ => exact absurd rfl hp
      | invariant _ _ => rfl
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

/-- ⭐ **The mutable-loan head dispatch.**  `g` reads a `mutLoan` congruence (so
    both endpoints are `mutLoan`); collapse `g'`'s 15-way view to a `mutLoan`
    family view and serve via the mixed combiner.  The `forgetGate` cross is
    killed on the head (`mutLoan ∉ {bot, mutBorrow, shrBorrow}`), and the two
    contravariant-only front readers are `none` on the covariant `g'`. -/
theorem both_mutLoan_dispatch (g : Gen D Δ Γ .covariant a b)
    (g' : Gen D Δ Γ .covariant b a) (hnr : (Gen.both g g').isRefl? = none)
    (hm : g.asMutLoanB?.isSome = true)
    (hv1 : g'.HasElemView (Gen.isRefl?_of_both_eq_none_right hnr)) :
    (Gen.both g g').HasElemViewQ hnr := by
  have hmF : g.asMutLoanF?.isSome = true := asMutLoanF?_isSome_of_B g hm
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hm
  have ha : a = .mutLoan w.1 w.2.1 := w.2.2.2.2.1.down
  have hbb : b = .mutLoan w.2.2.1 w.2.2.2.1 := w.2.2.2.2.2.1.down
  simp only [Gen.HasElemView] at hv1
  rcases hv1 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · obtain ⟨_, hc⟩ := head_of_asBoxB g' _ h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, hc⟩ := head_of_asTupleB g' _ h; exact absurd (hbb.symm.trans hc) (by simp)
  · rcases head_of_asAdtHeader g' h with ⟨_, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ <;>
      exact absurd (hbb.symm.trans hc) (by simp)
  · exact Block1Both.both_mutLoanMixed_hasElemViewQ g g' hnr (Or.inl hmF)
      (Or.inl (asMutLoanF?_isSome_of_B g' h))
  · obtain ⟨_, _, hc⟩ := head_of_asShrLoanB g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, _, hc⟩ := head_of_asMutBorrowB g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asShrBorrowB g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · exact Block1Both.both_mutLoanMixed_hasElemViewQ g g' hnr (Or.inl hmF)
      (Or.inr (Or.inl h))
  · obtain ⟨_, _, hc⟩ := head_of_asShrLoanRightLast g' h; exact absurd (ha.symm.trans hc) (by simp)
  · exact Block1Both.both_mutLoanMixed_hasElemViewQ g g' hnr (Or.inl hmF)
      (Or.inr (Or.inr (Or.inr h)))
  · obtain ⟨_, _, hc⟩ := head_of_asShrLoanDeadLeftFirst g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · exact Block1Both.both_mutLoanMixed_hasElemViewQ g g' hnr (Or.inl hmF)
      (Or.inr (Or.inr (Or.inl h)))
  · rcases head_of_asForgetGate g' h with ⟨_, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, hc⟩ <;>
      exact absurd (ha.symm.trans hc) (by simp)
  · rw [asForgetGateFirst?_none_of_ne_contravariant g' (by simp)] at h; exact absurd h (by simp)
  · rw [asMutLoanRightFirst?_none_of_ne_contravariant g' (by simp)] at h; exact absurd h (by simp)

/-- ⭐ **The shared-loan head dispatch.**  Twin of `both_mutLoan_dispatch`. -/
theorem both_shrLoan_dispatch (g : Gen D Δ Γ .covariant a b)
    (g' : Gen D Δ Γ .covariant b a) (hnr : (Gen.both g g').isRefl? = none)
    (hm : g.asShrLoanB?.isSome = true)
    (hv1 : g'.HasElemView (Gen.isRefl?_of_both_eq_none_right hnr)) :
    (Gen.both g g').HasElemViewQ hnr := by
  have hmF : g.asShrLoanF?.isSome = true := asShrLoanF?_isSome_of_B g hm
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hm
  have ha : a = .shrLoan w.1 w.2.1 := w.2.2.2.2.1.down
  have hbb : b = .shrLoan w.2.2.1 w.2.2.2.1 := w.2.2.2.2.2.1.down
  simp only [Gen.HasElemView] at hv1
  rcases hv1 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · obtain ⟨_, hc⟩ := head_of_asBoxB g' _ h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, hc⟩ := head_of_asTupleB g' _ h; exact absurd (hbb.symm.trans hc) (by simp)
  · rcases head_of_asAdtHeader g' h with ⟨_, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ <;>
      exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asMutLoanB g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · exact Block1Both.both_shrLoanMixed_hasElemViewQ g g' hnr (Or.inl hmF)
      (Or.inl (asShrLoanF?_isSome_of_B g' h))
  · obtain ⟨_, _, _, hc⟩ := head_of_asMutBorrowB g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asShrBorrowB g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · obtain ⟨_, _, hc⟩ := head_of_asMutLoanSameLast g' h; exact absurd (ha.symm.trans hc) (by simp)
  · exact Block1Both.both_shrLoanMixed_hasElemViewQ g g' hnr (Or.inl hmF)
      (Or.inr (Or.inl h))
  · obtain ⟨_, _, hc⟩ := head_of_asMutLoanDeadLeftFirst g' h; exact absurd (hbb.symm.trans hc) (by simp)
  · exact Block1Both.both_shrLoanMixed_hasElemViewQ g g' hnr (Or.inl hmF)
      (Or.inr (Or.inr h))
  · obtain ⟨_, _, hc⟩ := head_of_asMutLoanRightLast g' h; exact absurd (ha.symm.trans hc) (by simp)
  · rcases head_of_asForgetGate g' h with ⟨_, hc⟩ | ⟨_, _, _, hc⟩ | ⟨_, _, hc⟩ <;>
      exact absurd (ha.symm.trans hc) (by simp)
  · rw [asForgetGateFirst?_none_of_ne_contravariant g' (by simp)] at h; exact absurd h (by simp)
  · rw [asMutLoanRightFirst?_none_of_ne_contravariant g' (by simp)] at h; exact absurd h (by simp)

end QuantRemeasureBothShapes
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.QuantRemeasureBothShapes.asMutLoanF?_isSome_of_B
#print axioms BorrowCheck.BC.QuantRemeasureBothShapes.asShrLoanF?_isSome_of_B
#print axioms BorrowCheck.BC.QuantRemeasureBothShapes.asMutLoanRightFirst?_none_of_ne_contravariant
#print axioms BorrowCheck.BC.QuantRemeasureBothShapes.asForgetGateFirst?_none_of_ne_contravariant
#print axioms BorrowCheck.BC.QuantRemeasureBothShapes.both_mutLoan_dispatch
#print axioms BorrowCheck.BC.QuantRemeasureBothShapes.both_shrLoan_dispatch
end Audit
