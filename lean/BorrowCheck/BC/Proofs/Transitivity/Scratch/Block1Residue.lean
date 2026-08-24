/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Residue —
  ⭐ laneBlock1's SECOND working module (UNREGISTERED — do not add to `Scratch.lean`).

  ⭐⭐ Supports the per-constructor VERDICT table for block-1 emptiness in
  `reports/report-laneBlock1-empty.md` (§ dated 2026-08-24 pm).  Block-1
  emptiness `∀ s, Block1Empty.blockView s` = `QuantProvider.HevQuantN`, whose
  elementwise target `QuantRemeasure.normal_noRefl_hasElemViewQ` is `sorry`'d at
  four constructors.  On a normalisation output `s.w.1` (Normal + NoRefl +
  FlipFree + `AllUses NDS`) the residue is:

  | constructor | verdict |
  |---|---|
  | `base`               | ⭐ cov + contra COVERED (`Coverage.viewFires15_base_covariant`/`_contravariant`); only **invariant** base open |
  | `flip`               | reduces to its inner: `flip (base …)` — hence every gate, which is a `base` — is a `pushFlip?` redex EXCLUDED by `FlipFree`; `flip (subst σ)` is read iff `subst σ` is |
  | `both`               | OPEN — needs the *same* view on both halves, or `IsInvGated` |
  | `subst`@`.mutBorrow` | ⭐⭐ NEEDS-WIDER-V — sound reader `Gen.asMutBorrowBlk?` EXISTS and fires; shipped view declines |

  This module lands the two genuinely-new, `sorry`-free facts that back the
  `flip` and `subst`@`.mutBorrow` verdicts.  The `base` and `both` verdicts are
  citations of existing machine-checked lemmas and add no code here.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Empty
import BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowBlkChain
import BorrowCheck.BC.Proofs.Transitivity.Scratch.CovBaseResidue

namespace BorrowCheck.BC
namespace Block1Residue

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §C — the `flip` case introduces NO gate residue on `s.w.1`

⭐ Every gate the element views read is a `base` element (`Gen.asForgetGate?`
reads only `base`; `ForgetBack.lean:250`).  A `flip` over a `base` is a
`pushFlip?` REDEX (`CovBaseResidue.Gen.pushFlip?_flip_base_ne_none`), so it fails
`FlipFree` and cannot sit in `s.w.1` (`Block1Empty.w1_flipFree`).  ⇒ the
flip-blindness of the gate views (`asForgetGate? | flip _ => none`) never bites
on a normalisation output: there is no flipped gate to miss. -/

/-- ⭐ **A flip over a `base` fails `FlipFree`** — so no `flip (base …)` (in
    particular no flipped gate) appears in a normalisation output. -/
theorem flip_of_base_not_flipFree {p : Variance} {a b : Value}
    (h : SubtypeVT D Δ Γ p a b)
    (hnr : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) h).isRefl? = none) :
    ¬ (GenChain.single (Gen.flip (Gen.base (D := D) (Δ := Δ) (Γ := Γ) h))).FlipFree := by
  intro hff
  exact (Coverage.Gen.pushFlip?_flip_base_ne_none hnr) hff

/-! # §D — `subst`@`.mutBorrow`: disposition (b), WIRING DEFECT / NEEDS-WIDER-V

⛔ Disposition **(c) GENUINELY-UNSERVED is REFUTED**: a *sound* reader for a
`subst` block over a `.mutBorrow` declared type already exists,
`Gen.asMutBorrowBlk?` (`MutBorrowBlkChain.lean`), and it **fires** on exactly the
shape the shipped `Gen.asMutBorrowB?` (the 6th disjunct of `Gen.HasElemView`)
declines (`Gen.asMutBorrowBlk?_fires_on_block`).  So the element *should* be read;
`AllElemViewQ` is simply missing the view. -/

/-- ⭐ **The block-aware widening of `HasElemViewQ`.**  `AllElemViewQ`'s viewing
    predicate has already moved once (Lane C: `AllElemView` → `AllElemViewQ`), and
    `blocks_exhaustive` keeps `V` a parameter precisely so it can move again; this
    is the next move for the `mutBorrow` block. -/
def HasElemViewQWide {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hnr : g.isRefl? = none) : Prop :=
  Gen.HasElemViewQ g hnr ∨ g.asMutBorrowBlk?.isSome = true

/-- ✅ `HasElemViewQWide` is genuinely wider. -/
theorem hasElemViewQWide_of_hasElemViewQ {p : Variance} {a b : Value}
    {g : Gen D Δ Γ p a b} {hnr : g.isRefl? = none}
    (h : Gen.HasElemViewQ g hnr) : HasElemViewQWide g hnr := Or.inl h

/-- ⭐⭐ **The `subst`@`.mutBorrow` element IS read by the widened predicate**,
    while the shipped `asMutBorrowB?` declines it.  Concrete demonstration of
    disposition (b): the widening closes the block-1 `subst` residue. -/
theorem substMutBorrow_hasElemViewQWide {p : Variance} (T_d : TypeDecl)
    (β₀ : Option Lifetime) (σp σc : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps)
    (hnr : (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
        αs αs' τs τs' hv hwf har hα hτsh hok ps).isRefl? = none) :
    HasElemViewQWide (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps) hnr :=
  Or.inr
    (Gen.asMutBorrowBlk?_fires_on_block T_d β₀ σp σc αs αs' τs τs'
      hv hwf har hα hτsh hok ps).2

end Block1Residue
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1Residue.flip_of_base_not_flipFree
#print axioms BorrowCheck.BC.Block1Residue.HasElemViewQWide
#print axioms BorrowCheck.BC.Block1Residue.hasElemViewQWide_of_hasElemViewQ
#print axioms BorrowCheck.BC.Block1Residue.substMutBorrow_hasElemViewQWide
-- ⭐ wrap-exercising positive control (defect 7).
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
