/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Empty —
  ⭐ **laneBlock1's WORKING module (UNREGISTERED — do not add to `Scratch.lean`).**

  ⭐⭐ **SUBJECT — block 1 of `FallThrough.AdmittedState.blocks_exhaustive`.**

  `blocks_exhaustive` covers the domain of admitted states in four blocks, the
  first of which is `¬ V s` — "some element of the normalised chain is read by no
  element view".  The endgame's expectation (`PLAN-close-transitivity.md` §5) is
  that this block is **EMPTY**: no admitted state lies in it, so `covered_of_blocks`'s
  first serving lemma `h1 : ∀ s, ¬ V s → s.Covered` is dischargeable by `absurd`.

  This module pins down the concrete viewing predicate `V` the cut is instantiated
  at, records the reduction of block-1 emptiness to the already-named `hev`
  obligation, and proves the four normalisation certificates every admitted state
  carries on its normalised chain `s.w.1` — which is the sharpening that removes
  the `declSub` case from the elementwise residue.

  ------------------------------------------------------------------
  ⭐ **THE CONCRETE `V`.**  `AllElemViewQ` on the **normalised** chain `s.w.1`
  (`composeFuel` dispatches on `w.1`, never on `c`), with the canonical `NoRefl`
  witness `s.w.2.2.2.1` carried by `Normalised`.  This is byte-for-byte the
  conclusion of `Assembly.globalCoverageA`'s `hev` premise
  (`hev : w.1.AllElemViewQ w.2.2.2.1`).

  ⭐⭐ **VERDICT: NEITHER-YET.**  Block-1 emptiness `∀ s, blockView s` is
  *definitionally* the open obligation `QuantProvider.HevQuantN` restricted to the
  states that additionally carry a `ComposeRec` — it is neither proved nor refuted
  in the tree.  `QuantRemeasure.normal_noRefl_hasElemViewQ` (the elementwise
  target) is `sorry`'d at four surviving constructors on a normalisation output
  (`base`, `subst`-at-`.mutBorrow`, `flip`, `both`; the fifth, `declSub`, is
  vacuous here — see `w1_noDeclSub`).  See `reports/report-laneBlock1-empty.md`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantProvider
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub
-- ⭐ only for the wrap-exercising positive control in the audit block (defect 7).
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec

namespace BorrowCheck.BC
namespace Block1Empty

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! # §1 — the concrete viewing predicate

⚠ `AdmittedState.blocks_exhaustive` is abstract in the viewing predicate `V`
(`FallThrough.lean` §P5).  `composeFuel` dispatches on the **normalised** chain
`s.w.1`, and `globalCoverageA`'s `hev` asks for `w.1.AllElemViewQ w.2.2.2.1`, so
that is the `V` the cut is instantiated at. -/

/-- ⭐ **The `V` block 1 is instantiated at.**  Every element of the normalised
    chain `s.w.1` is read by some element view (or is an invariant gate).  Pass
    this as the `V` argument of `AdmittedState.covered_of_blocks`. -/
def blockView (s : AdmittedState D Δ) : Prop :=
  s.w.1.AllElemViewQ s.w.2.2.2.1

/-! # §2 — ⭐ the four normalisation certificates carried by `s.w.1`

⚠ These are projections of the `Normalised` subtype (`SubtypeTReachable.lean`,
`abbrev Normalised`), plus the reachability→declSub-free bridge.  They are the
handles a block-1 emptiness proof runs on: they cut the elementwise `hev` residue
from five constructors to **four** by making the `declSub` case vacuous. -/

/-- Certificate 1 — `s.w.1` is `Normal` (`handOut? = none` pointwise): no element
    is a `subst` block over a type variable, a literal or `⊥`. -/
theorem w1_normal (s : AdmittedState D Δ) : s.w.1.Normal := s.w.2.2.1

/-- Certificate 2 — `s.w.1` is `NoRefl` (`isRefl? = none` pointwise).  This is the
    very `NoRefl` witness `blockView`/`hev` consume. -/
theorem w1_noRefl (s : AdmittedState D Δ) : s.w.1.NoRefl := s.w.2.2.2.1

/-- Certificate 3 — `s.w.1` is `FlipFree` (`pushFlip? = none` pointwise): no
    element is a `flip`/`both` **redex**.  ⚠ This does NOT forbid the `flip`
    constructor over a block (`PushFlip.lean`, `def GenChain.FlipFree`). -/
theorem w1_flipFree (s : AdmittedState D Δ) : s.w.1.FlipFree :=
  s.w.2.2.2.2.2.2.1

/-- Certificate 4 — ⭐ `s.w.1` uses **no `declSub`** element.  From reachability
    (`NoDeclSub.reachable_allUses_noDeclSub_uncond`, unconditional) transported to
    the normalisation output by `Normalised`'s constructor-preservation field
    (§72).  ⭐⭐ This is what makes the `declSub` arm of the elementwise `hev`
    residue (`QuantRemeasure.normal_noRefl_hasElemViewQ` MEASUREMENT 2) **vacuous
    on `s.w.1`**. -/
theorem w1_noDeclSub (s : AdmittedState D Δ) : s.w.1.AllUses NoDeclSub.NDS :=
  s.w.2.2.2.2.2.2.2 NoDeclSub.NDS
    (NoDeclSub.reachable_allUses_noDeclSub_uncond s.hr)

/-! # §3 — ⭐ the reduction: block-1 emptiness IS the `hev` obligation

⚠ NOT a discharge — a *statement* interlock.  `blockView s` is definitionally the
conclusion of `QuantProvider.HevQuantN` applied to `s`'s fields
`(c, hr, hf, w, hw)`, so an admitted state carries exactly the hypotheses
`HevQuantN` consumes.  This converts `laneQuant`'s old premise `hev` into the
block-emptiness theorem the cut wants, and shows the two are the same claim. -/

/-- ⭐⭐ **BLOCK 1 IS EMPTY, GIVEN `hev` at normalisation's outputs.**  Every
    admitted state satisfies `blockView` as soon as `HevQuantN` holds — the
    `hw`-carrying form `composeFuelCov` actually supplies. -/
theorem blockView_of_hevQuantN (h : QuantProvider.HevQuantN D Δ)
    (s : AdmittedState D Δ) : blockView s :=
  h s.c s.hr s.hf s.w s.hw

/-- ✅ …and hence the unrestricted `hev` (`HevQuant`) serves it too, since the
    `N`-form is weaker (`QuantProvider.hevQuantN_of_hevQuant`). -/
theorem blockView_of_hevQuant (h : QuantProvider.HevQuant D Δ)
    (s : AdmittedState D Δ) : blockView s :=
  blockView_of_hevQuantN (QuantProvider.hevQuantN_of_hevQuant h) s

/-- ⭐⭐ **THE FIRST SERVING LEMMA — `h1`, discharged by emptiness.**  This is the
    `h1 : ∀ s, ¬ V s → s.Covered` hypothesis of
    `AdmittedState.covered_of_blocks blockView …`, obtained by `absurd`: block 1
    being empty means no state falsifies `blockView`, so the implication is
    vacuous.  ⛔ Conditional on `HevQuantN` — this is the OPEN obligation, not a
    discharge. -/
theorem covered_of_not_blockView_of_hevQuantN
    (h : QuantProvider.HevQuantN D Δ) (s : AdmittedState D Δ)
    (hnv : ¬ blockView s) : s.Covered :=
  absurd (blockView_of_hevQuantN h s) hnv

end Block1Empty
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1Empty.blockView
#print axioms BorrowCheck.BC.Block1Empty.w1_normal
#print axioms BorrowCheck.BC.Block1Empty.w1_noRefl
#print axioms BorrowCheck.BC.Block1Empty.w1_flipFree
#print axioms BorrowCheck.BC.Block1Empty.w1_noDeclSub
#print axioms BorrowCheck.BC.Block1Empty.blockView_of_hevQuantN
#print axioms BorrowCheck.BC.Block1Empty.blockView_of_hevQuant
#print axioms BorrowCheck.BC.Block1Empty.covered_of_not_blockView_of_hevQuantN
-- ⭐ wrap-exercising positive control (defect 7): a LONG axiom list that wraps.
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
