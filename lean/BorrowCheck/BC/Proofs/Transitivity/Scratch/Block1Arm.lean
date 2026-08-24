/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Arm —
  ⭐ laneBlock1's SIXTH working module (UNREGISTERED — do not add to `Scratch.lean`).

  ⭐⭐⭐ THE VERDICT ON `composeMutBorrowBlk` (the forced 20th arm):
  **BLOCKED ON TERMINATION — it cannot even be DEFINED with the current
  `composeFuel` measure.** This is a `composeFuel` change, NOT a lane arm.

  Why: the arm must recurse on `asMutBorrowBlk?`'s two children. `rec :
  ComposeRec` (`ForgetBack.lean:302`) requires `MLt (child.measure) parent`, and
  `MLt` is **comp₁-first lexicographic** (`SubtypeTMeasure.lean:1063`:
  `m.1 < m'.1 ∨ (m.1 = m'.1 ∧ …)`). The **promise** child carries only
  `Descends₀` (`MeasureFirstComp.lean:19` — comp₁ UNCONSTRAINED), because its
  comp₁ = `npromoAt` at the **reversed** variance `p.reverse` charges the disjoint
  other half of each premise family (`npromoAt_add_reverse`); the fourth-pass
  `omega` counterexample proved that charge can **exceed** the parent's
  (`a := Σ npromoAt p.reverse (ps i) > b := Σ npromoAt p (ps i)`). And ⭐
  `descends₀_not_mlt` below shows `Descends₀` does **not** imply `MLt` at all. So
  `rec` cannot be invoked on the promise child, and the arm has no definition.

  ⇒ verdicts (see `reports/report-laneBlock1-empty.md`, eighth pass):
  * `composeMutBorrowBlk`            — BLOCKED-ON-TERMINATION (needs a `composeFuel`
                                        measure/grading change, à la the forget-phase
                                        `Ψ` grading `ForgetBack.lean:§78`).
  * `CoveredPlus → CoverageProviderN` — BLOCKED (no arm to feed back).
  * `h1` at `CoveredPlus`           — OPEN (depends on the arm).
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Cover

namespace BorrowCheck.BC
namespace Block1Arm

open GlobalCoverage
open MeasureFirstComp

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §I — the termination blocker, machine-checked -/

/-- ⭐ **A comp₁ increase blocks `MLt`.**  `MLt` is comp₁-first lexicographic
    (`SubtypeTMeasure.lean:1063`), so if the child's first component strictly
    exceeds the parent's, neither disjunct of `MLt` can hold. -/
theorem not_mlt_of_comp1_gt {m m' : Nat × Nat × Nat} (h : m'.1 < m.1) :
    ¬ MLt m m' := by
  intro hm
  rcases hm with h1 | ⟨h1, _⟩ <;> omega

/-- ⭐⭐ **`Descends₀` does NOT imply `MLt`.**  The certificate `asMutBorrowBlk?`
    hands its promise child (`MutBorrowBlkChain.lean:55`) is exactly `Descends₀`
    (comp₂/comp₃ drop, comp₁ unconstrained), and that is strictly too weak to feed
    `ComposeRec`, which needs `MLt`.  Concrete witness: comp₁ rises from `0` to `5`
    while comp₂ drops `0→1`. ⇒ the forced 20th arm cannot recurse on the promise
    child, so it has no definition under the current measure. -/
theorem descends₀_not_mlt :
    ∃ m m' : Nat × Nat × Nat, Descends₀ m m' ∧ ¬ MLt m m' := by
  refine ⟨(5, 0, 0), (0, 1, 0), ?_, not_mlt_of_comp1_gt ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp
  · simp

/-! # §J — `GapHeadStructural`, stated standalone (for `laneBlock23`'s `h3`)

⭐ The deferral lemma: an admitted state whose normalised chain is served by a
structural arm is `Covered`, **whatever sits in its tail** — because the
structural arms (`composeBox`/`Tuple`/`Adt`/`Field`/loan/`ShrBorrow`) dispatch on
the whole chain's endpoint shape and defer the content to `rec`
(`SubtypeTCompose.lean:152` etc.), never demanding the tail be viewable.

⚠ Stated as the exact disjunction `laneBlock23`'s corrected `h3` residual needs
(`(GapArm15Transportable ∨ GapHeadStructural) ∧ GapArm19`). ⛔ It is TRUE but is
**not** a block-1 dissolver: it cannot cover the *isolated* headless
`subst`@`.mutBorrow` (seventh pass), which has no structural head. Its content is
the standing `Coverage.composeX_isSome` family (assemble via
`Block4Residue.covered_of_coveredC`); a full proof is a separate landing and is
`laneBlock23`'s to consume. -/

/-- ⭐ **`GapHeadStructural`** — an admitted state served by one of the six
    structural arms is `Covered`. Standalone statement; the six disjuncts are the
    shipped `composeX` head arms of `AdmittedState.Covered`. -/
def GapHeadStructural (s : AdmittedState D Δ) : Prop :=
  (composeBox s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeTuple s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeAdt s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeField s.hD s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeMutLoan s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true ∨
  (composeShrLoan s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true

/-- ✅ **`GapHeadStructural → Covered`** — a structural head serves the whole
    state; the tail never needs to be viewable. Pure re-injection into the raw
    19-way disjunction, so it is landable without touching `AdmittedState.Covered`. -/
theorem covered_of_gapHeadStructural (s : AdmittedState D Δ)
    (h : GapHeadStructural s) : s.Covered := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

end Block1Arm
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1Arm.not_mlt_of_comp1_gt
#print axioms BorrowCheck.BC.Block1Arm.descends₀_not_mlt
#print axioms BorrowCheck.BC.Block1Arm.GapHeadStructural
#print axioms BorrowCheck.BC.Block1Arm.covered_of_gapHeadStructural
-- ⭐ wrap-exercising positive control (defect 7).
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
