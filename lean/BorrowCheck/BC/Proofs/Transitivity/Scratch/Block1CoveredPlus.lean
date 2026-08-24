/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlus —
  ⭐ laneBlock1's working module (UNREGISTERED — do not add to `Scratch.lean`).

  ⭐⭐⭐ **Discharges `hrp` and runs block 1 home.**

  `reachable_children` is the reachability provider `composeMutBorrowBlk` (pass 18)
  took as a hypothesis: on the normalised chain `w.1`, if the compose-side block
  view fires (`asMutBorrowBlk? w.1 = some v`), both children are `Reachable`.
  Proved via `Block1ViewBridge.chain_agree` (the view-agreement bridge) + the two
  F-side `Reachable` constructors `mutBorrowPromiseBlkF`/`mutBorrowCurrentBlkF`.
  No HEq: `chain_agree` gives `asMutBorrowBlkF? w.1 = some (toFChain v)` and
  `toFChain` preserves the children by construction.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ViewBridge
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1MutBorrowBlkArm
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FallThrough

namespace BorrowCheck.BC
namespace Block1CoveredPlus

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- ⭐⭐ **The reachability provider `hrp`.**  On the normalised chain `w.1`, the
    compose-side block view's promise and current children are `Reachable`. -/
theorem reachable_children {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (w : Normalised c)
    (v : MutBorrowChainBlk D Δ Γ p a b (w.1).measure (w.1).nodes)
    (hv : GenChain.asMutBorrowBlk? w.1 = some v) :
    (v.2.2.2.2.2.2.2.2.2.1.1).Reachable ∧ (v.2.2.2.2.2.2.2.2.2.2.1).Reachable := by
  have hff : (w.1).FlipFree := w.2.2.2.2.2.2.1
  have hnr : (w.1).NoRefl := w.2.2.2.1
  have hca := Block1ViewBridge.chain_agree w.1 hff hnr
  rw [hv] at hca
  have hrw1 : (w.1).Reachable := GenChain.Reachable.normalise c hr w
  refine ⟨?_, ?_⟩
  · exact GenChain.Reachable.mutBorrowPromiseBlkF w.1 hrw1
      (Block1ViewBridge.toFChain v) (Option.mem_def.mpr hca)
  · exact GenChain.Reachable.mutBorrowCurrentBlkF w.1 hrw1
      (Block1ViewBridge.toFChain v) (Option.mem_def.mpr hca)

/-- The reachability provider packaged as `composeMutBorrowBlk`'s `hrp` argument. -/
def hrpOf {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b)
    (w : Normalised c) :
    c.Reachable → ∀ (v : MutBorrowChainBlk D Δ Γ p a b (w.1).measure (w.1).nodes),
      GenChain.asMutBorrowBlk? w.1 = some v →
      (v.2.2.2.2.2.2.2.2.2.1.1).Reachable ∧ (v.2.2.2.2.2.2.2.2.2.2.1).Reachable :=
  fun hr' v hv => reachable_children c hr' w v hv

set_option maxHeartbeats 3200000 in
/-- ⭐⭐ **`CoveredPlus`** — `AdmittedState.Covered` extended with the forced 20th
    arm `composeMutBorrowBlk`. -/
def coveredPlus (s : AdmittedState D Δ) : Prop :=
  s.Covered ∨
    (@Block1MutBorrowBlkArm.composeMutBorrowBlk D Δ s.Γ s.p s.a s.b s.hwa s.hwb
      s.c s.hr s.hf s.w s.recur (hrpOf s.c s.w)).isSome = true

/-- ✅ `Covered` injects into `CoveredPlus`. -/
theorem coveredPlus_of_covered (s : AdmittedState D Δ)
    (h : s.Covered) : coveredPlus s := Or.inl h

set_option maxHeartbeats 3200000 in
/-- ⭐⭐ **The serving-layer connection**: the block view firing ⟹ `CoveredPlus`. -/
theorem coveredPlus_of_blockView_fires (s : AdmittedState D Δ)
    (v : MutBorrowChainBlk D Δ s.Γ s.p s.a s.b (s.w.1).measure (s.w.1).nodes)
    (hv : GenChain.asMutBorrowBlk? s.w.1 = some v) : coveredPlus s :=
  Or.inr (Block1MutBorrowBlkArm.composeMutBorrowBlk_isSome_of_view
    s.hwa s.hwb s.c s.hr s.hf s.w s.recur (hrpOf s.c s.w) v hv)

end Block1CoveredPlus
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1CoveredPlus.reachable_children
#print axioms BorrowCheck.BC.Block1CoveredPlus.coveredPlus_of_covered
#print axioms BorrowCheck.BC.Block1CoveredPlus.coveredPlus_of_blockView_fires
#print axioms BorrowCheck.BC.Block1CoveredPlus.coveredPlus
end Audit
