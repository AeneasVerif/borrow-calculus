/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block3H3 —
  ⭐ **laneQuant — assembling `h3` on the REPAIRED cover (`GateBlockR`).**

  `GateBlockRepair.blocks_exhaustive'` keys block 3 on `GateBlockR = GateBlockCov`,
  which fires at **every** variance (`covHalf.AnyGate ∨ reverse.covHalf.AnyGate`).
  So the repaired

      h3 : ∀ s, blockView s → GateBlockR s → ¬ IsSingle s → s.Covered

  has three slices, split by `s.p`:

  * **covariant** — `GateBlockR ↔ GateBlock` (`gateBlockCov_covariant`), an old
    block-3 state; served by `GateBlockServe.h3_oldBlock_of_rest`, i.e. by
    `GapRest` (arm-15 transportable is proved; the residual is `GapArm19` +
    `GapHeadStructural`, sibling-owned);
  * **invariant** — `GateDiff` (`¬GateBlock ∧ GateBlockR`); served by the SOUND
    `GapInvConsReduce.gatedDiff_covered_of_residue` (arm 17 ∨ 19), i.e. by
    `GapInvConsResidue` (⛔ NOT the retracted, FALSE `ContractiblePairExists`);
  * **contravariant** — also `GateDiff`; served by the SAME arm-17/19 route.

  ⭐ This module assembles the three into one `h3_repaired`, sorry-free, taking the
  two open residuals `GapRest` and `ContractiblePairExists` as hypotheses — the
  exact statement of what `h3` rests on.

  ⛔ Nothing here edits any off-limits module; it only *cites* their lemmas.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockServe
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GapInvLoanFamily
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GapInvConsReduce
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block4Serve

namespace BorrowCheck.BC
namespace Block3H3

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- At `covariant`, `GateBlockR` is `GateBlock` (defeq via `gateBlockCov_covariant`). -/
theorem gateBlock_of_gateBlockR_covariant (s : AdmittedState D Δ)
    (hp : s.p = .covariant) (hgR : s.GateBlockR) : s.GateBlock := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  subst hp
  exact hgR

/-- `GateBlock` is false at `contravariant` (`AnyGate` off covariant). -/
theorem not_gateBlock_of_contravariant (s : AdmittedState D Δ)
    (hp : s.p = .contravariant) : ¬ s.GateBlock := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  subst hp
  simp only [AdmittedState.GateBlock]
  exact GenChain.not_anyGate_of_contravariant _

/-- ⛔ **RETRACTED — `ContractiblePairExists` is FALSE** (laneGapInv, `GapInvLoanFamily`
    §10: no `bot`-gate contraction row, so pure-arm-19 is too strong on the
    both-forget-gate slice where arm 17 fires and arm 19 declines).  This lemma is
    kept only as a tombstone; use `h3_repaired`, which routes through the SOUND
    `GapInvConsResidue` (arm 17 ∨ 19) instead. -/
theorem block3_offCovariant_covered_of_residue
    (HR : GapInvConsReduce.GapInvConsResidue)
    (s : AdmittedState D Δ) (hv : Block1Empty.blockView s) (hd : s.GateDiff) :
    s.Covered :=
  GapInvConsReduce.gatedDiff_covered_of_residue HR s hv hd

/-- ⭐⭐⭐ **`h3` ON THE REPAIRED COVER — ONE OPEN INPUT.**  Every block-3 state
    (`blockView ∧ GateBlockR ∧ ¬IsSingle`) at every variance is `Covered`, from the
    single polarity-general `GatedScanComplete` (laneGapInv): structural head serves
    it, else a gate arm (15/16/17), else arm 19 via the complete scan.

    ⚠ **Hypothesis status** (project practice): `H : GatedScanComplete` — **OPEN**
    (laneGapInv's sole remaining block-3 atom).  ⭐ This SUBSUMES the earlier
    three-input form (`GapRest` covariant + `GapInvConsResidue` invariant/contravariant):
    `gapRest_of_gatedScanComplete` and `gapInvConsResidue_of_restrictedArm19` show
    both derive from `GatedScanComplete`, and `gated_covered_of_gatedScanComplete`
    covers all variances at once.  ⛔ Distinct from the retracted-FALSE
    `ContractiblePairExists`. -/
theorem h3_repaired
    (H : GapInvLoanFamily.GatedScanComplete)
    (s : AdmittedState D Δ) (hv : Block1Empty.blockView s) (hgR : s.GateBlockR)
    (_hns : ¬ s.IsSingle) : s.Covered :=
  GapInvLoanFamily.gated_covered_of_gatedScanComplete H s hv hgR

end Block3H3
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block3H3.gateBlock_of_gateBlockR_covariant
#print axioms BorrowCheck.BC.Block3H3.not_gateBlock_of_contravariant
#print axioms BorrowCheck.BC.Block3H3.block3_offCovariant_covered_of_residue
#print axioms BorrowCheck.BC.Block3H3.h3_repaired
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
