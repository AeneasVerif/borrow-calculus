/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Hbv — laneThird.

  ⭐⭐⭐ **Leg 1 (`Hbv`) REDUCED to the two pre-existing named residuals, and the
  FULL `Subtype.trans` conditional on the THREE project-final hypotheses.**

  `Hbv : ∀ s, blockView s → s.Covered` (the viewable states served by the nineteen
  shipped arms) is NOT a new obligation — it splits, on `GateBlockR`, into two
  named residuals that already exist in the tree:

    * **gate case** `blockView ∧ GateBlockR → Covered` — `gated_covered_of_gatedScanComplete`,
      resting on `GapInvLoanFamily.GatedScanComplete` (⛔ OPEN);
    * **gate-free case** `blockView ∧ ¬GateBlockR → Covered` — `H4Headline.h4_of_residueBorrow`,
      resting on `H4RBorrowPeel.H4RResidueBorrow` (⛔ OPEN, = "loan arms 9–19 fire on
      the gate-free non-structural non-borrow residue").

  ⇒ `Hbv` is discharged `sorry`-free from exactly these two, and the whole
  development closes on the THREE hypotheses `GatedScanComplete`,
  `H4RResidueBorrow`, `Hfire` (`Subtype.transOfResidualsAndFiring`).

  ⚠ NOTE: `GatedScanComplete` / `H4RResidueBorrow` live in modules laneThird does
  NOT own (`GapInvLoanFamily`, `H4*`); this module only CONSUMES them (read-only)
  to record the reduction.  ⛔ No edit to any off-limits module.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LegsClose
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GapInvLoanFamily
import BorrowCheck.BC.Proofs.Transitivity.Scratch.H4Headline

namespace BorrowCheck.BC
namespace Block1Hbv

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐⭐⭐ **`Hbv` FROM THE TWO NAMED RESIDUALS, `sorry`-free.**  A viewable state is
    served: if it has a gate (`GateBlockR`), `GatedScanComplete` covers it; else it
    is a gate-free loan residue, covered by `H4RResidueBorrow`. -/
theorem hbv_of_residuals
    (Hgsc : GapInvLoanFamily.GatedScanComplete)
    (Hh4 : H4RBorrowPeel.H4RResidueBorrow)
    (s : AdmittedState D Δ) (hbv : Block1Empty.blockView s) : s.Covered := by
  by_cases hgR : s.GateBlockR
  · exact GapInvLoanFamily.gated_covered_of_gatedScanComplete Hgsc s hbv hgR
  · exact H4Headline.h4_of_residueBorrow Hh4 s hbv hgR

/-- ✅ The ∀-form of `Hbv`. -/
theorem forall_blockView_covered_of_residuals
    (Hgsc : GapInvLoanFamily.GatedScanComplete)
    (Hh4 : H4RBorrowPeel.H4RResidueBorrow) :
    ∀ s : AdmittedState D Δ, Block1Empty.blockView s → s.Covered :=
  fun s hbv => hbv_of_residuals Hgsc Hh4 s hbv

/-- ⭐⭐⭐⭐ **THE WHOLE DEVELOPMENT, conditional on EXACTLY THREE HYPOTHESES.**
    `Subtype.trans` holds `sorry`-free given:
      * `GatedScanComplete`   — leg 1 gate case (h3 + gate core; laneGapInv);
      * `H4RResidueBorrow`    — leg 1 gate-free case (h4 loan residue);
      * `Hfire`               — leg 3 (`Third` mirror-arm firing; laneFire).
    Leg 2 (`AllElemBlkFlip`) contributes NOTHING (unconditional). -/
theorem Subtype.transOfResidualsAndFiring
    (Hgsc : GapInvLoanFamily.GatedScanComplete)
    (Hh4 : H4RBorrowPeel.H4RResidueBorrow)
    (Hfire : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s → Block1Third.GateInvMirrorFires s)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Block1LegsClose.Subtype.transOfBlockViewCoveredAndFiring
    (fun {D Δ} s => hbv_of_residuals Hgsc Hh4 s)
    (fun {D Δ} s => Hfire s) hD hwa h₀ h₁

end Block1Hbv
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1Hbv.hbv_of_residuals
#print axioms BorrowCheck.BC.Block1Hbv.Subtype.transOfResidualsAndFiring
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
