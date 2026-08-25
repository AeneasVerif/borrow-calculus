/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1GateFreeLeg — laneThird.

  ⭐⭐⭐ **The gate-free leg (`Hgf`) reduced to a REC-INDEPENDENT view-firing
  completeness claim covering BOTH head shapes.**

  Leg 1's gate-free case (`blockView ∧ ¬GateBlockR → coveredPlusGB`) splits by the
  head's loan shape (ADDENDUM T5/T6):
    * **`.base` head** — served by the `base`-keyed loan chain views
      (`H4RLoanView.LoanChainViewFires`) ⇒ `s.Covered` ⇒ `coveredPlusGB`;
    * **`.both` head** — served by the `.both` loan arms (`BothLoanFires`) ⇒
      `coveredPlusGB` (the disjuncts `coveredPlusGB` adds).

  So `Hgf` reduces `sorry`-free to the single completeness obligation
  `HgfFiring : blockView → ¬GateBlockR → (LoanChainViewFires ∨ BothLoanFires)` — a
  pure view-`isSome` claim, `rec`-independent, NOT gated on the `composeFuel` sorry.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlusGB
import BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RLoanView
import BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RBorrowPeel

namespace BorrowCheck.BC
namespace Block1GateFreeLeg

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐ **The `.both` loan arms fire on `s`** — the firing target for `.both`-headed
    loan residue states.  ⭐ `hboth` eliminated (T30): the arms discharge their
    half-chain reachability internally from their own `hr`. -/
def BothLoanFires (s : AdmittedState D Δ) : Prop :=
  (@BothBlkArm.composeBothLoanInv D Δ s.Γ s.p s.a s.b s.hwa s.hwb s.c s.hr s.hf s.w
    s.recur).isSome = true ∨
  (@BothBlkArm.composeBothLoanInvFlip D Δ s.Γ s.p s.a s.b s.hwa s.hwb s.c s.hr s.hf s.w
    s.recur).isSome = true

/-- ✅ `.both`-arm firing ⟹ `coveredPlusGB`. -/
theorem coveredPlusGB_of_bothLoanFires
    (s : AdmittedState D Δ) (h : BothLoanFires s) :
    Block1CoveredPlus.coveredPlusGB s :=
  Or.inr h

/-- ✅ `.base`-loan-view firing ⟹ `coveredPlusGB` (via `s.Covered`). -/
theorem coveredPlusGB_of_loanChainViewFires
    (s : AdmittedState D Δ) (h : H4RLoanView.LoanChainViewFires s) :
    Block1CoveredPlus.coveredPlusGB s :=
  Block1CoveredPlus.coveredPlusGB_of_covered s
    (H4RLoanView.covered_of_loanChainViewFires s h)

/-- ⭐⭐⭐ **`Hgf` FROM the view-firing completeness claim, `sorry`-free.**  The
    congruence heads (structural arms 1–6, borrow arms 7–8) are peeled first — they
    are directly `Covered`.  On the true loan residue (`¬GapHeadStructural ∧
    ¬GapHeadBorrow`, matching `H4RResidueBorrow`'s domain), `HgfFiring` says every
    such state fires either a `base`-keyed loan view (`.base` head) or a `.both` loan
    arm (`.both` head). -/
theorem hgf_of_firing
    (H : ∀ s : AdmittedState D Δ, Block1Empty.blockView s → ¬ s.GateBlockR →
      ¬ Block1Arm.GapHeadStructural s → ¬ H4RBorrowPeel.GapHeadBorrow s →
      (H4RLoanView.LoanChainViewFires s ∨ BothLoanFires s))
    (s : AdmittedState D Δ) (hbv : Block1Empty.blockView s) (hgR : ¬ s.GateBlockR) :
    Block1CoveredPlus.coveredPlusGB s := by
  by_cases hstr : Block1Arm.GapHeadStructural s
  · exact Block1CoveredPlus.coveredPlusGB_of_covered s
      (Block1Arm.covered_of_gapHeadStructural s hstr)
  · by_cases hbor : H4RBorrowPeel.GapHeadBorrow s
    · exact Block1CoveredPlus.coveredPlusGB_of_covered s
        (H4RBorrowPeel.covered_of_gapHeadBorrow s hbor)
    · rcases H s hbv hgR hstr hbor with h | h
      · exact coveredPlusGB_of_loanChainViewFires s h
      · exact coveredPlusGB_of_bothLoanFires s h

end Block1GateFreeLeg
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1GateFreeLeg.coveredPlusGB_of_bothLoanFires
#print axioms BorrowCheck.BC.Block1GateFreeLeg.coveredPlusGB_of_loanChainViewFires
#print axioms BorrowCheck.BC.Block1GateFreeLeg.hgf_of_firing
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
