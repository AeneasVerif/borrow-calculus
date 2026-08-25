/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1None — laneH1.

  ⭐⭐ **CHARACTERISING `Block1Route.NoneResidue`'s domain, and separating it from
  the shape that motivated the 20th arm.**

  `NoneResidue s := ¬ blockView s → GenChain.asMutBorrowBlk? s.w.1 = none → s.Covered`.

  ⭐ **The decisive structural fact.**  `GenChain.asMutBorrowBlk?` is a UNIFORM WALK:
  it returns `some` **iff every element is block-shaped**
  (`asMutBorrowBlk?_cons_isSome` / `_single_isSome`, `MutBorrowBlkChain.lean:250/263`).
  Hence `asMutBorrowBlk? s.w.1 = none` ⟺ **some element is NOT block-shaped** — the
  chain is *mixed*.

  ⭐⭐ **Consequence — the `none` branch is DISJOINT from the arm's hard shape.**  The
  shape that forced the 20th arm (`Block1ConsCover`: a `cons` **all-`subst`@`.mutBorrow`**
  field chain) is `AllElemBlk`, so `asMutBorrowBlk?` **fires** on it — it is in the
  `some` branch and is served by `composeMutBorrowBlk` (`coveredPlus_of_allElemBlk`
  below).  ⇒ `NoneResidue` does **not** re-litigate that shape; it bites only on
  *mixed* chains (≥1 non-block element), which is a strictly different, narrower target
  than either the arm's shape or `HevQuantN`.

  ⚠ **Verdict this pass: REDUCED, not closed.**  Covering the mixed chains needs the
  element-level structural content that the whole coverage development still lacks off
  the all-covariant-`base` sub-domain (`ChainCombination.covBase_covered_or_gate` needs
  `AllCovBase`, which fails on a `subst` block), plus a reachability answer on whether a
  *mixed* block/non-block chain is reachable at all (laneGapInv's constructor-variance
  table).  The residual `MixedResidue` is named sharply below with its verbatim goal.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Route
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlus

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! ## §1 — `AllElemBlk`: every element is block-shaped -/

/-- Every element of the chain is accepted by the element block view
    `Gen.asMutBorrowBlk?`.  ⭐ This is exactly the fixed point of the uniform walk. -/
def GenChain.AllElemBlk : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => g.asMutBorrowBlk?.isSome = true
  | _, _, .cons g t => g.asMutBorrowBlk?.isSome = true ∧ GenChain.AllElemBlk t

/-- ✅ **`AllElemBlk` ⟹ the chain view fires.**  The uniform walk composes. -/
theorem GenChain.asMutBorrowBlk?_isSome_of_allElemBlk :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllElemBlk →
    (GenChain.asMutBorrowBlk? c).isSome = true
  | _, _, .single g, h => GenChain.asMutBorrowBlk?_single_isSome g h
  | _, _, .cons g t, h =>
      GenChain.asMutBorrowBlk?_cons_isSome g t h.1
        (GenChain.asMutBorrowBlk?_isSome_of_allElemBlk t h.2)

/-- ✅ **The `none` branch is exactly the MIXED chains.**  `asMutBorrowBlk? c = none`
    forces a non-block element somewhere. -/
theorem GenChain.not_allElemBlk_of_asMutBorrowBlk?_none {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : GenChain.asMutBorrowBlk? c = none) :
    ¬ c.AllElemBlk := by
  intro hab
  have hs := GenChain.asMutBorrowBlk?_isSome_of_allElemBlk c hab
  rw [h] at hs
  exact absurd hs (by simp)

/-! ## §2 — the arm's hard shape is in the `some` branch, hence served -/

/-- ⭐⭐ **A uniformly block-shaped normalised chain is `coveredPlus`.**  This is the
    `cons` all-`subst`@`.mutBorrow` field chain of `Block1ConsCover`: `asMutBorrowBlk?`
    fires, so the 20th arm serves it.  ⇒ that shape is NOT in `NoneResidue`'s domain. -/
theorem Block1None.coveredPlus_of_allElemBlk (s : AdmittedState D Δ)
    (h : s.w.1.AllElemBlk) : Block1CoveredPlus.coveredPlus s := by
  have hs := GenChain.asMutBorrowBlk?_isSome_of_allElemBlk s.w.1 h
  rw [Option.isSome_iff_exists] at hs
  obtain ⟨v, hv⟩ := hs
  exact Block1CoveredPlus.coveredPlus_of_blockView_fires s v hv

/-! ## §3 — the sharp residual: coverage of MIXED chains -/

/-- ⭐⭐ **`MixedResidue`** — `NoneResidue` with the `none` hypothesis replaced by its
    exact content: the normalised chain is **mixed** (`¬ AllElemBlk`), i.e. carries at
    least one non-block element alongside the `subst`@`.mutBorrow` block that `¬ blockView`
    supplies.  ⛔ Verbatim goal (the surviving core, unproved):

    `∀ s, ¬ Block1Empty.blockView s → ¬ s.w.1.AllElemBlk → s.Covered`. -/
def Block1None.MixedResidue (s : AdmittedState D Δ) : Prop :=
  ¬ Block1Empty.blockView s → ¬ s.w.1.AllElemBlk → s.Covered

/-- ⭐⭐⭐ **`MixedResidue` ⟹ `NoneResidue`.**  So the whole of block 1's `none` branch
    reduces to covering the mixed chains; the uniform-block shape is already served
    (§2), and this is the only residue that remains. -/
theorem Block1None.noneResidue_of_mixedResidue (s : AdmittedState D Δ)
    (h : Block1None.MixedResidue s) : Block1Route.NoneResidue s :=
  fun hnv hnone =>
    h hnv (GenChain.not_allElemBlk_of_asMutBorrowBlk?_none s.w.1 hnone)

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.GenChain.asMutBorrowBlk?_isSome_of_allElemBlk
#print axioms BorrowCheck.BC.GenChain.not_allElemBlk_of_asMutBorrowBlk?_none
#print axioms BorrowCheck.BC.Block1None.coveredPlus_of_allElemBlk
#print axioms BorrowCheck.BC.Block1None.noneResidue_of_mixedResidue
-- ⭐ POSITIVE CONTROL: a known sorry-contaminated declaration; the audit MUST report
--   `sorryAx` here, proving it detects contamination.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
