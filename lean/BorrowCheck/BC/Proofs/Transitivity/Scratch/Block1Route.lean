/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Route — laneH1.

  ⭐⭐⭐ **ROUTES `h1` THROUGH THE COVERAGE LANES (the 20th arm), at the
  `CoveredPlus` level.**

  `h1` is `blocks_exhaustive`'s first block hypothesis, instantiated at
  `V := Block1Empty.blockView`:

  >  `h1 : ∀ s : AdmittedState D Δ, ¬ Block1Empty.blockView s → s.Covered`.

  ⛔ **THE TRAP (re-verified at source).**  `blockView s` **definitionally** is
  `s.w.1.AllElemViewQ s.w.2.2.2.1` (`Block1Empty.lean:54`) — a property of the
  WHOLE normalised chain — and `GenChain.asMutBorrowBlk?` is a **total fold**
  (`MutBorrowBlkChain.lean:178`, `single`/`cons` both defined).  So `¬ blockView s`
  does **NOT** imply the block arm `composeMutBorrowBlk` fires: a chain can be
  un-viewed by the element view yet fail to be a mut-borrow block.  The block view
  and the element view are decorrelated.

  ⭐ **THE APPROVED ROUTE.**  Case-split on `GenChain.asMutBorrowBlk? s.w.1`:
  * `some v` — the block chain view fires ⇒
    `Block1CoveredPlus.coveredPlus_of_blockView_fires` serves the state through the
    20th arm ⇒ `coveredPlus s`.  This is the honest, machine-checked serving of the
    isolated `subst`@`.mutBorrow` residue block 1 names (`Block1Cover.lean`);
  * `none` — the block chain view declines.  ⭐ Nothing here forces coverage (that
    is the trap above), so this branch is the **sharply-named residual**
    `NoneResidue s` (§2).  It is genuinely open: dischargeable either by the old
    emptiness route (`Block1Empty.covered_of_not_blockView_of_hevQuantN`, conditional
    on the full `HevQuantN`) or by an elementwise structural-head deferral bridge
    (the `AllElemViewQ`-vs-structural content still `sorry`'d in `QuantRemeasure`).

  ⚠ **SCOPE — why this is `coveredPlus`, not `Covered`.**  The 20th arm is NOT one
  of `composeFuel`'s nineteen cascade arms, so serving via it yields
  `(composeMutBorrowBlk …).isSome`, i.e. `CoveredPlus`, **not** membership in the
  19-way `AdmittedState.Covered` disjunction.  Lifting this `coveredPlus`-cover
  back to `CoverageProviderN` needs `composeFuel` itself to call the arm — a core
  edit (the standing "no arm to feed back" block, `Block1Arm.lean:25`).  That
  feed-back is out of scope for routing `h1`; this module delivers the `h1` route
  at the `CoveredPlus` level, which is the level the 20th-arm serving layer lives at.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlus
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Empty
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowBlkChain

namespace BorrowCheck.BC
namespace Block1Route

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! # §1 — the `some` branch is genuinely inhabited (non-vacuity of the route) -/

/-- ✅ **The serving branch, re-exported.**  Whenever the block chain view fires on
    the normalised chain, the state is `CoveredPlus` via the 20th arm — regardless
    of `blockView`.  This is `Block1CoveredPlus.coveredPlus_of_blockView_fires`,
    surfaced here as the positive half of the route so the case split below is
    visibly non-vacuous. -/
theorem coveredPlus_of_view_fires (s : AdmittedState D Δ)
    (v : MutBorrowChainBlk D Δ s.Γ s.p s.a s.b (s.w.1).measure (s.w.1).nodes)
    (hv : GenChain.asMutBorrowBlk? s.w.1 = some v) :
    Block1CoveredPlus.coveredPlus s :=
  Block1CoveredPlus.coveredPlus_of_blockView_fires s v hv

/-! # §2 — the residual: the `asMutBorrowBlk?`-none branch of block 1

⚠ **NAMED PRECISELY.**  This is the *only* thing between the `CoveredPlus`-level
`h1` and a proof.  It says: an admitted state that (a) is in block 1
(`¬ blockView`) yet (b) is **not** a mut-borrow block chain
(`asMutBorrowBlk? s.w.1 = none`) is nonetheless served by one of the shipped
nineteen arms (`s.Covered`).  Every such state carries the four normalisation
certificates (`Block1Empty.w1_normal/​noRefl/​flipFree/​noDeclSub`), so a discharge
has those handles.  ⛔ Not proved here — recording a discharge would require the
elementwise `AllElemViewQ`-vs-structural-head content still open in
`QuantRemeasure.normal_noRefl_hasElemViewQ`. -/

/-- ⭐ **`NoneResidue`** — the verbatim `none`-branch obligation of the
    `CoveredPlus`-level `h1`. -/
def NoneResidue (s : AdmittedState D Δ) : Prop :=
  ¬ Block1Empty.blockView s →
    GenChain.asMutBorrowBlk? s.w.1 = none →
    s.Covered

/-! # §3 — ⭐⭐ THE ROUTE: `h1` at `CoveredPlus`, modulo `NoneResidue` -/

/-- ⭐⭐⭐ **`h1`, ROUTED.**  For a single admitted state: `¬ blockView s`, together
    with the state's own `NoneResidue`, yields `CoveredPlus s`.  `sorry`-free; the
    residual is isolated as the explicit hypothesis `hres`. -/
theorem coveredPlus_of_not_blockView (s : AdmittedState D Δ)
    (hres : NoneResidue s) (hnv : ¬ Block1Empty.blockView s) :
    Block1CoveredPlus.coveredPlus s := by
  cases hv : GenChain.asMutBorrowBlk? s.w.1 with
  | none => exact Block1CoveredPlus.coveredPlus_of_covered s (hres hnv hv)
  | some v => exact Block1CoveredPlus.coveredPlus_of_blockView_fires s v hv

/-- ⭐⭐ **`h1` in serving-lemma form**, at `CoveredPlus`.  Given the residual
    universally (the sharp global obligation that replaces the full `HevQuantN`
    emptiness premise on the non-block states), block 1's serving lemma holds for
    `CoveredPlus`.  This is the exact shape a `coveredPlus`-parametric
    `covered_of_blocks` would consume in the `h1` slot. -/
theorem h1_coveredPlus
    (Hres : ∀ s : AdmittedState D Δ, NoneResidue s) :
    ∀ s : AdmittedState D Δ, ¬ Block1Empty.blockView s →
      Block1CoveredPlus.coveredPlus s :=
  fun s hnv => coveredPlus_of_not_blockView s (Hres s) hnv

end Block1Route
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1Route.coveredPlus_of_view_fires
#print axioms BorrowCheck.BC.Block1Route.NoneResidue
#print axioms BorrowCheck.BC.Block1Route.coveredPlus_of_not_blockView
#print axioms BorrowCheck.BC.Block1Route.h1_coveredPlus
end Audit
