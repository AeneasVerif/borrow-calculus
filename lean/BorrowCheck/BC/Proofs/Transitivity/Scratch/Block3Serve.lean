/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block3Serve —
  ⭐ **laneQuant — the element-view decoupling that block 3 (`h3`) relies on.**

  `h3 : ∀ s, blockView s → GateBlock s → ¬ IsSingle s → Covered` is reduced by
  `GateBlockServe.h3_oldBlock_of_rest` to `GapRest` (arm-19 on interior gates +
  the structural-head arm), with `gapArm15Transportable` already PROVED.  The
  arm-19 analysis (`GateBlockServe` §13/§15) turns on a fact from *this* lane:
  the arm-19-blind adjacency `[gate, subst`@`.mutBorrow]` is **out of block 3's
  domain**, because a `subst`@`.mutBorrow` element is read by **no** shipped
  element view — so a chain containing it fails `blockView`.

  This module lands that fact as a clean, reusable element lemma (the shipped
  `HasElemViewQ`, not the widened `HasElemViewQWide`): the same `asMutBorrowB?`
  routing gap that is Token 2 at the Wide pin is what keeps `subst`@`.mutBorrow`
  in block 1 (not block 3) at the shipped pin.

  ⛔ Nothing here touches `Step/` or any off-limits module (`GateBlockServe`
  included — this only *supplies* a lemma it can cite).
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace Block3Serve

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- ⛔ **No shipped element view reads a `subst`@`.mutBorrow` block.**  The fifteen
    views all answer `none`: the congruence reader `asMutBorrowB?` declines it (the
    `asMutBorrowB?` routing gap, `GatedSurvivors.asMutBorrow?_subst_none`), and the
    other fourteen are wrong-shape or `base`-only.  (Same simp census as
    `PolarityPreserveCensus.calib_substLit_not_hasElemView`, at `.mutBorrow`.) -/
theorem substMutBorrow_not_hasElemView {p : Variance}
    (T_d : TypeDecl) (β₀ : Option Lifetime) (σp σc : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps)
    (hnr : (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
        αs αs' τs τs' hv hwf har hα hτsh hok ps).isRefl? = none) :
    ¬ Gen.HasElemView (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
        (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps) hnr := by
  intro h
  simp only [Gen.HasElemView, Gen.asBoxB?, Gen.asBoxF?, Gen.asBox?, Gen.asTupleB?,
    Gen.asTupleF?, Gen.asTuple?, Gen.asAdtHeader?, Gen.asMutLoanB?, Gen.asMutLoanF?,
    Gen.asMutLoanBlk?, Gen.asShrLoanB?, Gen.asShrLoanF?, Gen.asShrLoanBlk?,
    Gen.asMutBorrowB?, Gen.asMutBorrowF?, Gen.asMutBorrow?, Gen.asShrBorrowB?,
    Gen.asShrBorrowF?, Gen.asShrBorrowBlk?, Gen.asMutLoanSameLast?,
    Gen.asShrLoanRightLast?, Gen.asMutLoanDeadLeftFirst?, Gen.asShrLoanDeadLeftFirst?,
    Gen.asMutLoanRightLast?, Gen.asForgetGate?, Gen.asForgetGateFirst?,
    Gen.asMutLoanRightFirst?, Value.adtArgs?, Option.isSome_none] at h
  simp only [Bool.false_eq_true, or_self] at h

/-- ⛔ …and it is not invariant-gated either (`halvesS` on a `subst` emits `flip`s
    that no gate reader fires on). -/
theorem substMutBorrow_not_isInvGated {p : Variance}
    (T_d : TypeDecl) (β₀ : Option Lifetime) (σp σc : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps) :
    ¬ Gen.IsInvGated (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
        (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps) := by
  rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩) <;>
    simp [InvSplit.Gen.halvesS, Gen.asForgetGate?, Gen.asMutLoanRightLast?,
      Gen.asMutLoanF?, Gen.asMutLoanBlk?, Gen.asMutLoanSameLast?,
      Gen.asMutLoanDeadLeftFirst?, Gen.asShrLoanF?, Gen.asShrLoanBlk?,
      Gen.asShrLoanRightLast?, Gen.asShrLoanDeadLeftFirst?] at h1 h2

/-- ⭐⭐ **THE DECOUPLING, element level.**  A `subst`@`.mutBorrow` block is read by
    the shipped `HasElemViewQ` at NO polarity — so any chain that carries one fails
    `blockView`, i.e. lands in **block 1, not block 3**.  This is what keeps the
    arm-19-blind `[gate, subst`@`.mutBorrow]` adjacency out of `GapArm19`'s domain. -/
theorem substMutBorrow_not_hasElemViewQ {p : Variance}
    (T_d : TypeDecl) (β₀ : Option Lifetime) (σp σc : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps)
    (hnr : (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow β₀ σp σc)
        αs αs' τs τs' hv hwf har hα hτsh hok ps).isRefl? = none) :
    ¬ Gen.HasElemViewQ (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
        (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps) hnr := by
  rintro (h | h)
  · exact substMutBorrow_not_hasElemView T_d β₀ σp σc αs αs' τs τs'
      hv hwf har hα hτsh hok ps hnr h
  · exact substMutBorrow_not_isInvGated T_d β₀ σp σc αs αs' τs τs'
      hv hwf har hα hτsh hok ps h

/-- ⭐ **Chain corollary.**  A single-element chain whose element is a
    `subst`@`.mutBorrow` block is NOT `AllElemViewQ` — hence not `blockView`.  The
    building block for "block 3 excludes the `mutBorrow`-block adjacency". -/
theorem single_substMutBorrow_not_allElemViewQ {p : Variance}
    (T_d : TypeDecl) (β₀ : Option Lifetime) (σp σc : Value)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (hv hwf har hα hτsh hok ps)
    (hnr : (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
      (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps)).NoRefl) :
    ¬ (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d
        (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps)).AllElemViewQ hnr :=
  substMutBorrow_not_hasElemViewQ T_d β₀ σp σc αs αs' τs τs'
    hv hwf har hα hτsh hok ps hnr

end Block3Serve
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block3Serve.substMutBorrow_not_hasElemView
#print axioms BorrowCheck.BC.Block3Serve.substMutBorrow_not_isInvGated
#print axioms BorrowCheck.BC.Block3Serve.substMutBorrow_not_hasElemViewQ
#print axioms BorrowCheck.BC.Block3Serve.single_substMutBorrow_not_allElemViewQ
end Audit
