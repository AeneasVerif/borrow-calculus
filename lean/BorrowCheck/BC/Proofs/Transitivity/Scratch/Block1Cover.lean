/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Cover —
  ⭐ laneBlock1's FIFTH working module (UNREGISTERED — do not add to `Scratch.lean`).

  ⭐⭐ THE decisive block-1 question, RE-AIMED per the supervisor: `s.Covered` is a
  property of the WHOLE chain, so "some element unviewed" (`¬ blockView`) does NOT
  imply "no arm fires" — a chain with a structural HEAD is served by that head's arm
  (which decomposes and defers the tail to `rec`), regardless of an unviewed tail
  element. ⇒ block 1's residue collapses to the states where the offending
  `subst`@`.mutBorrow` is **not** deferrable — i.e. where it is **isolated as the
  whole chain**, which `composeField` reaches: `Gen.fieldBlock` (`Adt.lean:1650`)
  births a bare `subst`@`.mutBorrow` (covariant, mutBorrow endpoints) as an ADT
  field, and `composeField` recurses on it via `rec (.single (w.fs k))`.

  This module machine-checks that on that isolated single-`subst`@`.mutBorrow`
  chain, the arm-dispatch views DECLINE — starting with `composeMutBorrow`, the
  arm whose endpoints match. The remaining structural arms decline because the
  endpoints are `.mutBorrow` (not box/tuple/adt/loan/shrBorrow), gate arms read
  only `base`, and arm 19 (`asLoanCancelBlk?`) has `| single _ => none`. See
  `reports/report-laneBlock1-empty.md` (seventh pass) for the assembled verdict.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Reach

namespace BorrowCheck.BC
namespace Block1Cover

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §H — the isolated single `subst`@`.mutBorrow` state: arm-views decline -/

/-- ⭐⭐ **`composeMutBorrow`'s view declines the isolated block.**  `GenChain.asMutBorrow?`
    of a single element keys off `Gen.asMutBorrowB?`, which is `none` on a
    `subst`@`.mutBorrow` (`Block1Reach.substMutBorrow_asMutBorrowB_none`). So the
    arm whose endpoints *match* the block cannot serve it — the core of the
    residue. -/
theorem single_substMutBorrow_asMutBorrow_none {p : Variance} (T_d : TypeDecl)
    (β₀ : Option Lifetime) (σp σc : Value) (αs αs' : List (Option Lifetime))
    (τs τs' : List Value) (hv hwf har hα hτsh hok ps) :
    GenChain.asMutBorrow? (GenChain.single (Gen.subst (D := D) (Δ := Δ) (Γ := Γ)
      (p := p) T_d (.mutBorrow β₀ σp σc) αs αs' τs τs' hv hwf har hα hτsh hok ps))
      = none := by
  simp only [GenChain.asMutBorrow?, Block1Reach.substMutBorrow_asMutBorrowB_none]

end Block1Cover
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1Cover.single_substMutBorrow_asMutBorrow_none
-- ⭐ wrap-exercising positive control (defect 7).
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
