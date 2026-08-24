/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ViewBridge —
  ⭐ laneBlock1's working module (UNREGISTERED — do not add to `Scratch.lean`).

  ⭐⭐ **THE VIEW-AGREEMENT BRIDGE for design (C)** — the crux.

  On a `NoRefl`, `FlipFree` chain the compose-side block view
  `GenChain.asMutBorrowBlk?` and the core F-side view `GenChain.asMutBorrowBlkF?`
  return the **same** promise/current children.  Stated as
  `asMutBorrowBlkF? = (asMutBorrowBlk?).map toF`, with `toF` a component-preserving
  repackaging — so the child agreement is by construction.  This lets a
  `Reachable` constructor keyed to the **core** `asMutBorrowBlkF?` transfer to
  `composeMutBorrowBlk`'s compose-side children — the point of (C).
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowBlkChain
import BorrowCheck.BC.Proofs.Transitivity.Scratch.CovBaseResidue

namespace BorrowCheck.BC
namespace Block1ViewBridge

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- Repackage a compose-side block-element payload as the F-side one. -/
def toFElem {p : Variance} {a b : Value} {m : Nat × Nat × Nat}
    {ns : List DerivSkel} (w : MutBorrowBlkGC D Δ Γ p a b m ns) :
    MutBorrowBlkF D Δ Γ p a b ns :=
  ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
    w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1,
    w.2.2.2.2.2.2.2.2.2.1.1,
    ⟨w.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

set_option maxHeartbeats 1600000 in
/-- ⭐ **Element-level agreement**, map form. -/
theorem gen_agree {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hpf : g.pushFlip? = none) (hnr : g.isRefl? = none) :
    g.asMutBorrowBlkF? = (g.asMutBorrowBlk?).map toFElem := by
  cases g with
  | base h =>
      rw [show (Gen.base h).asMutBorrowBlk?
          = ((Gen.base h).asMutBorrowB?).map MutBorrowBlkGC.ofB from rfl,
        Option.map_map]
      rfl
  | both g₀ g₁ =>
      rw [show (Gen.both g₀ g₁).asMutBorrowBlk?
          = ((Gen.both g₀ g₁).asMutBorrowB?).map MutBorrowBlkGC.ofB from rfl,
        Option.map_map]
      rfl
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      cases σ <;> rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip g₀ =>
      cases g₀ with
      | base h =>
          exact absurd hpf (Coverage.Gen.pushFlip?_flip_base_ne_none
            (Gen.isRefl?_of_flip_eq_none hnr))
      | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
      | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
      | flip _ => rfl
      | both _ _ => rfl

/-- Repackage a compose-side block-CHAIN payload as the F-side one. -/
def toFChain {p : Variance} {a b : Value} {m : Nat × Nat × Nat}
    {ns : List DerivSkel} (v : MutBorrowChainBlk D Δ Γ p a b m ns) :
    MutBorrowChainBlkF D Δ Γ p a b ns :=
  ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1,
    v.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.2.1,
    v.2.2.2.2.2.2.2.2.2.1.1,
    ⟨v.2.2.2.2.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

set_option maxHeartbeats 6400000 in
/-- ⭐⭐ **Chain-level agreement**, map form. -/
theorem chain_agree {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    c.FlipFree → c.NoRefl →
    c.asMutBorrowBlkF? = (c.asMutBorrowBlk?).map toFChain := by
  induction c with
  | single g =>
      intro hff hnr
      have hg := gen_agree g hff hnr
      simp only [GenChain.asMutBorrowBlkF?, GenChain.asMutBorrowBlk?, hg]
      cases g.asMutBorrowBlk? <;> rfl
  | cons g c ih =>
      intro hff hnr
      have hg := gen_agree g hff.1 hnr.1
      have ihc := ih hff.2 hnr.2
      simp only [GenChain.asMutBorrowBlkF?, GenChain.asMutBorrowBlk?, hg, ihc]
      cases hgb : g.asMutBorrowBlk? with
      | none => cases c.asMutBorrowBlk? <;> rfl
      | some w =>
          cases hcb : c.asMutBorrowBlk? with
          | none => rfl
          | some v => rfl

end Block1ViewBridge
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1ViewBridge.toFElem
#print axioms BorrowCheck.BC.Block1ViewBridge.gen_agree
#print axioms BorrowCheck.BC.Block1ViewBridge.toFChain
#print axioms BorrowCheck.BC.Block1ViewBridge.chain_agree
end Audit
