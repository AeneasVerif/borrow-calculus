/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipLeg — laneThird.

  ⭐⭐⭐ **Leg 2 of the `Block1Split3` split, discharged UNCONDITIONALLY.**

  The `AllElemBlkFlip` leg (`s.w.1.AllElemBlkFlip → coveredPlusG s`) needs the 21st
  arm `composeMutBorrowBlkFlip` to fire.  Unlike the `Third` leg (which needs an
  OPEN firing lemma), this one closes with **no residual hypothesis**: the flip
  chain view `GenChain.asMutBorrowBlkFlip?` is COMPLETE for `AllElemBlkFlip` chains,
  because the per-element flip view's `isSome` is definitionally `Gen.isBlkFlip`.

  ⭐ Chain: `AllElemBlkFlip s.w.1` ⟹ `asMutBorrowBlkFlip? s.w.1` fires
  (`asMutBorrowBlkFlip?_isSome_of_allElemBlkFlip`) ⟹ the arm fires
  (`composeMutBorrowBlkFlip_isSome_of_view`, with `hrpFlipOf` discharged) ⟹
  `coveredPlusG` (the flip-arm disjunct).
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlusG
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipChain

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! # §1 — the flip chain view is complete for `AllElemBlkFlip` -/

/-- ✅ **Element completeness**: `isBlkFlip` ⟹ the flip element view fires.  Both
    reduce to `asMutBorrowBlk?.isSome` (through zero or one `flip`), so this is
    definitional per constructor. -/
theorem Gen.asMutBorrowBlkFlip?_isSome_of_isBlkFlip {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.isBlkFlip = true) :
    g.asMutBorrowBlkFlip?.isSome = true := by
  cases g with
  | flip g₀ =>
      simpa only [Gen.asMutBorrowBlkFlip?, Gen.isBlkFlip, Option.isSome_map] using h
  | base _ => simpa only [Gen.asMutBorrowBlkFlip?, Gen.isBlkFlip] using h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simpa only [Gen.asMutBorrowBlkFlip?, Gen.isBlkFlip] using h
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      simpa only [Gen.asMutBorrowBlkFlip?, Gen.isBlkFlip] using h
  | both _ _ => simpa only [Gen.asMutBorrowBlkFlip?, Gen.isBlkFlip] using h

/-- ✅ **Single-chain completeness.** -/
theorem GenChain.asMutBorrowBlkFlip?_single_isSome {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.asMutBorrowBlkFlip?.isSome = true) :
    (GenChain.asMutBorrowBlkFlip? (GenChain.single g)).isSome = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  simp only [GenChain.asMutBorrowBlkFlip?, hw, Option.isSome_some]

/-- ✅ **Cons-chain completeness** — when the head element view and the tail chain
    view both fire, the cons chain view fires (the middle value is shared, so the
    linkage always exists). -/
theorem GenChain.asMutBorrowBlkFlip?_cons_isSome {a m b : Value}
    (g : Gen D Δ Γ p a m) (c : GenChain D Δ Γ p m b)
    (hg : g.asMutBorrowBlkFlip?.isSome = true)
    (hc : (GenChain.asMutBorrowBlkFlip? c).isSome = true) :
    (GenChain.asMutBorrowBlkFlip? (GenChain.cons g c)).isSome = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hg
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
  simp only [GenChain.asMutBorrowBlkFlip?, hw, hv, Option.isSome_some]

/-- ⭐⭐ **Chain completeness**: an `AllElemBlkFlip` chain fires the flip chain view. -/
theorem GenChain.asMutBorrowBlkFlip?_isSome_of_allElemBlkFlip :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllElemBlkFlip →
      (GenChain.asMutBorrowBlkFlip? c).isSome = true
  | _, _, .single g, h =>
      GenChain.asMutBorrowBlkFlip?_single_isSome g
        (Gen.asMutBorrowBlkFlip?_isSome_of_isBlkFlip g h)
  | _, _, .cons g c, h =>
      GenChain.asMutBorrowBlkFlip?_cons_isSome g c
        (Gen.asMutBorrowBlkFlip?_isSome_of_isBlkFlip g h.1)
        (GenChain.asMutBorrowBlkFlip?_isSome_of_allElemBlkFlip c h.2)

/-! # §2 — leg 2, discharged unconditionally into `coveredPlusG` -/

/-- ⭐⭐⭐ **LEG 2 (`AllElemBlkFlip`), UNCONDITIONAL.**  Every `¬blockView` state whose
    chain is uniformly a flip-block is `coveredPlusG` — served by the 21st arm. -/
theorem allElemBlkFlip_leg {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ)
    (h : s.w.1.AllElemBlkFlip) : Block1CoveredPlus.coveredPlusG s := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
    (GenChain.asMutBorrowBlkFlip?_isSome_of_allElemBlkFlip s.w.1 h)
  exact Or.inr (Or.inr (Or.inl
    (Block1FlipArm.composeMutBorrowBlkFlip_isSome_of_view s.hwa s.hwb s.c s.hr s.hf
      s.w s.recur (Block1FlipBridge.hrpFlipOf s.c s.w) v hv)))

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.GenChain.asMutBorrowBlkFlip?_isSome_of_allElemBlkFlip
#print axioms BorrowCheck.BC.allElemBlkFlip_leg
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
