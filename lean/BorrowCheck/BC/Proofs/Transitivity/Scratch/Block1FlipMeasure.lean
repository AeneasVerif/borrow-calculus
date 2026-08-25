/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipMeasure — laneH1.

  ⭐⭐ **Path 2, step 3: the termination ENABLER for the 21st arm.**

  The 21st arm `composeMutBorrowBlkFlip` will serve `flip(subst@mutBorrow)` (§A) by
  recursing on the **inner block's** promise/current children — the same children the 20th
  arm's `Gen.asMutBorrowBlk?` already extracts.  For that recursion to satisfy
  `ComposeRec`'s `MLt` obligation as a **cascade arm**, the child's `MLt`-below-parent bound
  must survive the outer `Gen.flip`.  It does, **for free**:

  * `Gen.measure_flip` (`Step/Shapes.lean:421`, `rfl`) : `(flip g).measure = g.measure`;
  * `(flip g).nodes = g.nodes` (`SubtypeTNodes.lean:956`, structural) ⟹ `comp₁` (=
    `DerivSkel.card nodes`) is preserved too.

  So any `MLt m g.measure` (a child ordering below the inner block) is **definitionally** an
  `MLt m (flip g).measure` (a child ordering below the flip element).  ⇒ the 21st arm's
  recursive calls decrease exactly as the 20th arm's do; `fuelLt hlt h₁ h₂ h₃` will close
  the cascade goal unchanged.  This is the decisive **termination pre-condition**; the arm
  construction and the green-cascade experiment are the next step (round 17+).
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipView

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- ✅ **`flip` preserves the `comp₁` component** (`= DerivSkel.card nodes`), because it
    preserves `nodes`. -/
theorem Gen.comp₁_flip {a b : Value} (g : Gen D Δ Γ p b a) :
    (Gen.flip g).measure.1 = g.measure.1 := by
  rw [Gen.measure_flip]

/-- ⭐⭐ **The termination transfer, both components.**  A measure `m` that is `MLt`-below the
    inner block `g` is `MLt`-below `flip g` — definitionally, since `flip` preserves the
    whole measure.  ⇒ the 21st arm's recursion into the inner block's children decreases
    against the flip element exactly as against the block, so the cascade `decreasing_by`
    (`fuelLt hlt h₁ h₂ h₃`) is unaffected. -/
theorem MLt.of_flip {a b : Value} (g : Gen D Δ Γ p b a)
    {m : Nat × Nat × Nat} (h : MLt m g.measure) : MLt m (Gen.flip g).measure := by
  rw [Gen.measure_flip]; exact h

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Gen.comp₁_flip
#print axioms BorrowCheck.BC.MLt.of_flip
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
