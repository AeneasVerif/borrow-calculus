/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Split3 — laneH1.

  ⭐⭐⭐ **The THREE-WAY block-1 split interface** — designed after laneQuant found the
  two-way `blockView ∨ AllElemBlk` inadequate: there is a **third category** of element
  (laneQuant's `base(invariant (mutBorrowDeadRight)(mutBorrow-congruence))`) that is
  **neither viewed nor a (flip-)block** — unviewed (`¬HasElemViewQ`, no mutBorrow
  `IsInvGated` clause) yet a `.base`, so `NoBlock` holds on it.  So `NoBlock → blockView`
  (`ViewedOfNoBlock`) is false, and block 1 needs a third disjunct.

  ⭐ **The interface, mirroring `Block1Split`**: route the `¬ blockView` (block-1) states
  through a **total** case split into
    * `AllElemBlkFlip` — served by laneH1's **21st arm** (path 2, in progress), and
    * `Third` — the named, **ownerless** slot for laneQuant's third-category shape (its
      one-sided-gate invariant arm).
  `coveredPlus_of_not_blockView_three` is a `sorryAx`-free **total composition**, so — as
  with `viewedOrAllBlock_of_split` — **orphaning is structurally impossible**: every
  `¬ blockView` state is inside exactly one of the two slots.

  ⚠ **Contingent on laneQuant's reachability verdict.** If the third-category element is
  **unreachable**, `Third` is vacuous (`h_third` trivial) and block 1 collapses back to the
  two-way `blockView ∨ AllElemBlkFlip` — i.e. only laneH1's §A repair is needed.
  ⛔ The third serving arm is **laneQuant's** root cause; this module only names the slot.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipChain
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Route

namespace BorrowCheck.BC
namespace Block1Split3

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐ **The named third slot** — a block-1 state (`¬ blockView`) whose normalised chain is
    **not** uniformly flip-block.  This is where laneQuant's third-category shape lands; its
    serving arm is laneQuant's to build. -/
def Third (s : AdmittedState D Δ) : Prop :=
  ¬ Block1Empty.blockView s ∧ ¬ s.w.1.AllElemBlkFlip

/-- ⭐⭐⭐ **The three-way block-1 composition — TOTAL, `sorryAx`-free.**  Every `¬ blockView`
    state is served, given the flip-block arm (laneH1) and the third arm (laneQuant).
    Because the split is by `em` on `AllElemBlkFlip`, **no state is orphaned**. -/
theorem coveredPlus_of_not_blockView_three
    (h_blkFlip : ∀ s : AdmittedState D Δ,
      s.w.1.AllElemBlkFlip → Block1CoveredPlus.coveredPlus s)
    (h_third : ∀ s : AdmittedState D Δ, Third s → Block1CoveredPlus.coveredPlus s)
    (s : AdmittedState D Δ) (hnv : ¬ Block1Empty.blockView s) :
    Block1CoveredPlus.coveredPlus s := by
  by_cases hb : s.w.1.AllElemBlkFlip
  · exact h_blkFlip s hb
  · exact h_third s ⟨hnv, hb⟩

/-- ✅ **The two-way split is the `Third`-vacuous special case.**  If laneQuant proves the
    third category unreachable (`∀ s, ¬ Third s`), block 1 needs only the flip-block arm. -/
theorem coveredPlus_of_not_blockView_two_of_no_third
    (h_blkFlip : ∀ s : AdmittedState D Δ,
      s.w.1.AllElemBlkFlip → Block1CoveredPlus.coveredPlus s)
    (h_noThird : ∀ s : AdmittedState D Δ, ¬ Third s)
    (s : AdmittedState D Δ) (hnv : ¬ Block1Empty.blockView s) :
    Block1CoveredPlus.coveredPlus s :=
  coveredPlus_of_not_blockView_three h_blkFlip
    (fun s ht => absurd ht (h_noThird s)) s hnv

end Block1Split3
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1Split3.Third
#print axioms BorrowCheck.BC.Block1Split3.coveredPlus_of_not_blockView_three
#print axioms BorrowCheck.BC.Block1Split3.coveredPlus_of_not_blockView_two_of_no_third
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
