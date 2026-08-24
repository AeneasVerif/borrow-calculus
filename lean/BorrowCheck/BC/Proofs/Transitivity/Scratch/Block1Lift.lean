/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Lift —
  ⭐ laneBlock1's EIGHTH working module (UNREGISTERED — do not add to `Scratch.lean`).

  ⭐⭐⭐ THE DECIDING LEMMA for the Ψ-grading landing size (twelfth pass): does the
  existing 3-slot `MLt (comp₁, decl, mass)` an arm pays LIFT generically to the
  `BDECL`-graded `MLt (comp₁, declB, mass)` (declB = decl + birthBudget)?

  ⭐ **VERDICT: it does NOT follow from `MLt` alone.**  `mlt_not_lift_of_bb`
  below is a concrete nat counterexample: `MLt (1,5,0) (1,6,0)` holds (comp₁ tie,
  decl 5<6), but with birthBudget `bb=10` on the child and `bb'=0` on the parent,
  `declB` becomes `15` vs `6` and `MLt (1,15,0) (1,6,0)` FAILS.

  ⇒ ⭐ the lift is NOT a consequence of the arm's `MLt` payment; it needs the
  **per-descent** fact that `declB` actually drops (which the Rust model confirms
  holds for every GC transition — `nobirth: MLt(k,(X1,XB,X3)) 7190/7190`, no
  semantic failure). So the arm-*edit* count is **≤19 per-arm restatements**
  (mechanical, model-confirmed feasible), NOT 0 — unless a `declB`-specific global
  invariant (birthBudget bounded by the node structure the arms already track)
  yields a generic lemma, which this counterexample does NOT rule out but MLt
  alone does not provide.  See `reports/report-laneBlock1-empty.md` (thirteenth
  pass) for the full verdict and the recommended next step.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Arm

namespace BorrowCheck.BC
namespace Block1Lift

open MeasureFirstComp

/-- ⭐⭐ **`MLt` does NOT lift to the `declB`-graded order generically.**  Adding an
    unconstrained `birthBudget` to comp₂ can invert the order: the child pays
    `MLt` on `(comp₁, decl, mass)` yet fails it on `(comp₁, decl + bb, mass)`.
    So no single lemma lifts every arm's payment from `MLt`; the lift needs the
    per-descent `declB`-drop fact. -/
theorem mlt_not_lift_of_bb :
    ∃ (m m' : Nat × Nat × Nat) (bb bb' : Nat),
      MLt m m' ∧ ¬ MLt (m.1, m.2.1 + bb, m.2.2) (m'.1, m'.2.1 + bb', m'.2.2) := by
  refine ⟨(1, 5, 0), (1, 6, 0), 10, 0, ?_, ?_⟩
  · exact MLt.of_lt₂ (Nat.le_refl _) (by decide)
  · intro h
    simp only [MLt] at h
    omega

end Block1Lift
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1Lift.mlt_not_lift_of_bb
-- ⭐ wrap-exercising positive control (defect 7).
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
