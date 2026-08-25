/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.H4Headline —
  ⭐ laneRec module (UNREGISTERED — tell the supervisor to register
  `BorrowCheck.BC.Proofs.Transitivity.Scratch.H4Headline`).

  ⭐⭐⭐ **`h4` REDUCED TO ONE NAMED CLAIM, EXPLICITLY AND AXIOM-CLEAN.**

  The current split headline (`GateBlockRepair.Subtype.transOfSplitR` /
  `Block1Headline`) leaves block 4 as
    `h4 : ∀ s, blockView s → ¬ s.GateBlockR → s.Covered`.
  This module records, as one theorem, that `h4` follows from the single named
  residual `H4RBorrowPeel.H4RResidueBorrow` (peeling the structural and borrow
  heads through the shipped `h4R_of_residue` / `h4RResidue_of_residueBorrow`), and
  hence — via `H4RRecFloor.h4RResidueBorrow_iff_recArm` — from the arm-firing
  claim "arms 9–19 fire on the gate-free loan residue".  So block 4 now has the
  same *single-named-claim* status blocks 1–3 have.

  ⚠⚠ **DOMAIN NOTE (item 3 of the laneRec brief), verified at source:** `h4` is the
  **gate-FREE** block (`¬ GateBlockR`).  The forget-gate arms (`composeForgetGate`
  /`Contra`/`Inv`, arms 15–17) are **provably `none`** on gate-free chains
  (`GateBridge2.composeForgetGate_none_of_not_endsInGate`), i.e. they fire **only
  on `GateBlockR` states = block 3 = `h3`**.  ⇒ laneRec's *forget-gate splice
  firing* work (`H4RGateComp1.splice_fires_of_nodes_subset`) serves **`h3`**, not
  `h4`.  What `h4`'s residue actually needs is the **loan** arms 9–14 (and the
  scan, 19) firing on the loan-shaped head `elem_quintichotomy` gives it — a
  coverage question distinct from the splice.  laneRec's `denote_subst_nodes_subset`
  (comp₁-non-increase) remains shared infrastructure for both.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RRecFloor
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec

namespace BorrowCheck.BC
namespace H4Headline

/-- ⭐⭐⭐ **`h4` FROM the single residual.**  Exactly the block-4 obligation of the
    split headline, discharged from `H4RResidueBorrow` by the shipped structural-
    and borrow-head peels.  So `H4RResidueBorrow` is `h4`'s single named claim. -/
theorem h4_of_residueBorrow {D : DeclCtx} {Δ : TyVarCtx}
    (HR : H4RBorrowPeel.H4RResidueBorrow) (s : AdmittedState D Δ)
    (hv : Block1Empty.blockView s) (hg : ¬ s.GateBlockR) : s.Covered :=
  H4RReduce.h4R_of_residue (H4RBorrowPeel.h4RResidue_of_residueBorrow HR) s hv hg

/-- ⭐⭐ **…and from the arm-firing form.**  Chaining `h4RResidueBorrow_iff_recArm`,
    `h4` follows from `H4RResidueRecArm` — "on the gate-free, non-structural,
    non-borrow residue, one of arms 9–19 fires".  On `¬ GateBlockR` the three
    forget-gate arms (15–17) are dead, so this is a **loan/scan** coverage claim. -/
theorem h4_of_recArm (HR : H4RRecFloor.H4RResidueRecArm) {D : DeclCtx}
    {Δ : TyVarCtx} (s : AdmittedState D Δ) (hv : Block1Empty.blockView s)
    (hg : ¬ s.GateBlockR) : s.Covered :=
  h4_of_residueBorrow (H4RRecFloor.h4RResidueBorrow_iff_recArm.mpr HR) s hv hg

end H4Headline
end BorrowCheck.BC

/-! ## AUDIT — scope BY FILE PATH; wrapping control (defect 7). -/

section Audit
#print axioms BorrowCheck.BC.H4Headline.h4_of_residueBorrow
#print axioms BorrowCheck.BC.H4Headline.h4_of_recArm
-- ⭐ wrap-exercising positive control (defect 7): carries a wrapped sorryAx.
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
