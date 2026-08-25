/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipChain — laneH1.

  ⭐ **Path 2, step 2: the flip-closed chain recognition `AllElemBlkFlip`.**

  The flip-closed analogue of `GenChain.AllElemBlk`: every element is a block under **zero
  or one** `Gen.flip` (`Gen.isBlkFlip`, `Block1FlipView.lean`).  A §A chain — the
  block-1 (non-gate) case of the splice, `content ++ base ++ reverse(promise)` where every
  element is a mutBorrow block or a flipped one — satisfies this, so once the 21st arm
  serves `AllElemBlkFlip` chains, `AllElemBlk` can be replaced by `AllElemBlkFlip` and
  `NoBlockOfNotAllBlk` restored.

  ⚠ This module is **recognition only** — the serving 21st arm
  (`composeMutBorrowBlkFlip`) and its cascade termination are the next (multi-round) step,
  and the block-3 (gate-base) §A case is laneGapInv's interior-gate slice (round-16 report).
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipView

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- ⭐ **Flip-closed block-uniformity**: every element is a block under zero or one `flip`. -/
def GenChain.AllElemBlkFlip : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.isBlkFlip = true
  | _, _, .cons g t => g.isBlkFlip = true ∧ GenChain.AllElemBlkFlip t

/-- ✅ A single `flip(subst@mutBorrow)` (§A) chain is `AllElemBlkFlip`. -/
theorem GenChain.allElemBlkFlip_single_sectionA (T_d : TypeDecl)
    (β₀ : Option Lifetime) (σp σc : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps) :
    (GenChain.single (Gen.flip (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps))).AllElemBlkFlip :=
  Gen.isBlkFlip_flip_subst_mutBorrow T_d β₀ σp σc αs αs' τs τs' hv hwf har hα hτsh hok ps

/-- ✅ A `cons` of any flip-aware block and a flip-aware-block tail is `AllElemBlkFlip`. -/
theorem GenChain.allElemBlkFlip_cons {a m b : Value} (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hg : g.isBlkFlip = true) (ht : t.AllElemBlkFlip) :
    (GenChain.cons g t).AllElemBlkFlip :=
  ⟨hg, ht⟩

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.GenChain.AllElemBlkFlip
#print axioms BorrowCheck.BC.GenChain.allElemBlkFlip_single_sectionA
#print axioms BorrowCheck.BC.GenChain.allElemBlkFlip_cons
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
