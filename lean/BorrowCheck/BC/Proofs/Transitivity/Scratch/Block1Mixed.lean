/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Mixed — laneH1.

  ⭐ **Sharpening `Block1None.MixedResidue`'s non-block element, and the honest
  vacuity assessment.**

  `MixedResidue` bites on a chain `s.w.1` that is `¬ blockView` (⟹ carries a
  `subst`@`.mutBorrow` block, unviewed) yet `¬ AllElemBlk` (⟹ carries a non-block
  element).  This module pins down what that non-block element can be.

  ⭐ `Gen.asMutBorrowBlk?` (`MutBorrowBlkChain.lean:81`) fires on `subst`@`.mutBorrow`
  **and** on any `base`/`both`/`flip` whose shipped `asMutBorrowB?` fires (it delegates
  via `.map`).  So a non-block element (`asMutBorrowBlk? = none`) is **not even
  `asMutBorrowB?`-shaped** — it is a genuinely non-mutable-borrow element
  (`asMutBorrowB?_eq_none_of_asMutBorrowBlk?_none` below).  Combined with `w1_noDeclSub`
  (`Block1Empty.w1_noDeclSub`), the non-block element on `s.w.1` is not a `declSub`
  either.

  ⚠ **VACUITY — honest verdict: LIKELY, not proven.**  The block-carrying chains all
  descend from ADT **field** chains (`Reachable.adtField`), and a field chain walks the
  parent at a **fixed field `k`, hence a fixed field type** (`Step/Fields.lean:2320`, the
  `cons` arm builds `.cons (w.fs k) (…v.fs k…)`), so its elements are uniform in kind:
  a `.mutBorrow` field yields all block-shaped elements (`AllElemBlk`), a non-`.mutBorrow`
  field yields no blocks at all.  ⇒ **no field chain is mixed.**  IF every block-carrying
  reachable chain is field-derived, `MixedResidue` is VACUOUS and `NoneResidue` CLOSES.
  ⛔ But a mixed chain such as `[box-element, subst@mutBorrow-block]` is a
  counterexample **iff it is reachable**, and settling that needs (a) laneQuant's
  element characterisation (unviewed ⟹ `subst`@`.mutBorrow`) and (b) a reachability
  induction that no non-field descent mixes a block element with a non-block one.  Both
  are cross-lane; I do not claim vacuity as proved.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1None

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- ⭐⭐ **A non-block element is not even `asMutBorrowB?`-shaped.**  Contrapositive of
    `Gen.asMutBorrowBlk?_isSome_of_B`: the block view strictly extends the shipped
    mutable-borrow view, so declining the former forces declining the latter.  ⇒ the
    non-block element `MixedResidue` needs is a genuinely non-mutable-borrow element. -/
theorem Gen.asMutBorrowB?_eq_none_of_asMutBorrowBlk?_none {a b : Value}
    (g : Gen D Δ Γ p a b) (h : g.asMutBorrowBlk? = none) : g.asMutBorrowB? = none := by
  by_contra hne
  have hs : g.asMutBorrowBlk?.isSome = true :=
    Gen.asMutBorrowBlk?_isSome_of_B g (Option.ne_none_iff_isSome.mp hne)
  rw [h] at hs
  exact absurd hs (by simp)

/-- ✅ **The uniform-block escape, restated for the record.**  Any admitted state whose
    normalised chain is uniformly block-shaped is served by the 20th arm — so `NoneResidue`
    is untouched by that shape, and every remaining state is genuinely mixed.  (Re-exports
    `Block1None.coveredPlus_of_allElemBlk` for locality.) -/
theorem Block1Mixed.coveredPlus_of_allElemBlk (s : AdmittedState D Δ)
    (h : s.w.1.AllElemBlk) : Block1CoveredPlus.coveredPlus s :=
  Block1None.coveredPlus_of_allElemBlk s h

end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Gen.asMutBorrowB?_eq_none_of_asMutBorrowBlk?_none
#print axioms BorrowCheck.BC.Block1Mixed.coveredPlus_of_allElemBlk
-- ⭐ POSITIVE CONTROL: a known sorry-contaminated declaration; the audit MUST report
--   `sorryAx` here, proving it detects contamination.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
