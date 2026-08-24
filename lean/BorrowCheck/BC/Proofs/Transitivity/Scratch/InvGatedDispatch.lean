import BorrowCheck.BC.Proofs.Transitivity.Scratch.InvGatedServe
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Assembly

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.InvGatedDispatch —
  ⭐ **laneH4, ENTRY 4 settled: does the NINETEEN-arm dispatch cover its domain?**

  `InvGatedServe.ceChain2` is `Reachable`, `Fresh`, its own normal form, and
  satisfies `GenChain.AllElemViewQ` — the hypothesis `Assembly.globalCoverageA`
  actually asks for since Lane C's weakening.  This module asks whether ANY of
  the nineteen arms serves it.

  WORK IN PROGRESS — see `reports/report-laneH4-invgate.md`.
-/

namespace BorrowCheck.BC
namespace InvGatedDispatch

open InvGatedServe BotReach

variable {Δ : TyVarCtx} {Γ : LftCtx}


/-! ### Arm 19 (`composeLoanCancel`) — the SCANNING arm, done by hand

`rfl` cannot settle it: `Gen.pairContract?` and `Gen.pairContractBlk?` both guard
on `D.WellFormed ∧ a.WellFormed D Δ` through `Classical.propDecidable`, so the
term is stuck on a `dite` whose decidability instance does not reduce.  Splitting
the `dite` shows BOTH branches are `none`. -/

/-- `Gen.pairContract?` declines the pair.  ⭐ The reason is general, not
    accidental: `SubtypeVT.pairContract?` ends `| invariant _ _ => exact none`,
    so the contraction NEVER fires at invariant.  Stated at the concrete pair
    because `cases` on a `Gen` at a fixed variance fails on the `flip`
    constructor (the same dependent-elimination obstruction recorded in
    `Gen.asForgetGate?`'s docstring). -/
theorem ce2_pairContract_isSome (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    ((Gen.base (shrHeadVt (Δ := Δ) (Γ := Γ) Z)).pairContract?
      (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z))).isSome = true := by
  simp only [Gen.pairContract?]
  split
  · rfl
  · rename_i hno; exact absurd ⟨hD, hwa⟩ hno

theorem ce2_pairStep_none (Z : Value) :
    (Gen.base (shrHeadVt (Δ := Δ) (Γ := Γ) Z)).pairStep?
      (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z)) = none := by
  rfl

theorem ce2_asShrBorrowF_none (Z : Value) :
    (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z)).asShrBorrowF? = none := by
  rfl

theorem ce2_pairContractBlk_isSome (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    ((Gen.base (shrHeadVt (Δ := Δ) (Γ := Γ) Z)).pairContractBlk?
      (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z))).isSome = true :=
  Gen.pairContractBlk?_isSome_of_pairContract? _ _
    (ce2_pairContract_isSome Z hD hwa)

/-- ⛔ **ARM 19 — the SCANNING arm — has nothing to scan.** -/
theorem ce2_asLoanCancelBlk_isSome (Z : Value) (hD : E.WellFormed)
    (hwa : Value.WellFormed E Δ (.shrBorrow none Z)) :
    ((ceChain2 (Δ := Δ) (Γ := Γ) Z).asLoanCancelBlk?).isSome = true := by
  have hb := ce2_pairContractBlk_isSome (Γ := Γ) Z hD hwa
  simp only [ceChain2, GenChain.asLoanCancelBlk?, ce2_pairStep_none]
  cases hbc : (Gen.base (shrHeadVt (Δ := Δ) (Γ := Γ) Z)).pairContractBlk?
      (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z)) with
  | none => rw [hbc] at hb; exact absurd hb (by simp)
  | some _ => rfl


/-! ### `hsi` / `hse` — the remaining two hypotheses of `globalCoverageA` -/

theorem ceChain2_noStrandedIntro (Z : Value) :
    (ceChain2 (Δ := Δ) (Γ := Γ) Z).NoStrandedIntro :=
  ⟨fun h => absurd h (by rintro (h | h | h) <;> exact Bool.noConfusion h), trivial⟩

theorem ceChain2_noStrandedElim (Z : Value) :
    (ceChain2 (Δ := Δ) (Γ := Γ) Z).NoStrandedElim :=
  -- ⚠ `<;>` is REQUIRED here: with `;` the second `rintro` case is left open
  -- and Lean records a `sorryAx` rather than an error.  The per-declaration
  -- axiom audit below is what caught that.
  ⟨fun h => absurd h (by rintro (h | h) <;> exact Bool.noConfusion h), trivial⟩

section
variable (Z : Value) (hD : E.WellFormed)

/-! ## ⛔⛔⛔ OBITUARIES — `ceChain2_allArmsDecline`, `ce2_dispatch_gap`,
     `globalCoverageA_residuals_jointly_unsatisfiable`  (retired by `laneInv`, L1)

⭐⭐⭐ **All three were TRUE when written and are now FALSE, and their death is
the acceptance test for the invariant contraction row.**

`SubtypeVT.pairContract?`'s `invariant` branch is open and
`SubtypeT.pairContract?` has the `(comparison, gate)` row, so **`ceChain2`'s only
pair CONTRACTS in both directions** — see `ce2_pairContract_isSome` above. The
chain scan therefore claims it and **arm 19 (`composeLoanCancel`) fires**, which
is exactly the arm `laneA1` proved was the only structurally available server.

⛔ **They must NOT be cited against the repair.**  Their content was
*"the nineteen-arm dispatch does not cover its domain **at this witness**"*, and
that is precisely what was repaired.  ⚠ **What they established remains true and
is not retracted**: the dispatch **was** incomplete, `Hinvgate` **is** false as
stated, and `globalCoverageA`'s residual programme **is** dead — the last of
those now rests on the independent refutations of `Hgated` and `Hgate` rather
than on this witness.

⭐ The positive replacement is `ce2_composeLoanCancel_isSome` below. -/

/-- ⭐⭐⭐ **THE ACCEPTANCE WITNESS.**  `ceChain2` — the chain on which all
    nineteen arms used to decline — is now **SERVED, by arm 19**. -/
theorem ce2_composeLoanCancel_isSome (hD' : E.WellFormed)
    (hwa hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (hr : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Reachable)
    (hf : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Fresh)
    (rec : ComposeRec E Δ ((ceChain2 (Δ := Δ) (Γ := Γ) Z).comp₁,
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).decl, (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass)) :
    (composeLoanCancel hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf
      (ceW2 Z) rec).isSome = true := by
  have h := ce2_asLoanCancelBlk_isSome (Γ := Γ) Z hD' hwa
  unfold composeLoanCancel
  split
  · rename_i hlc
    rw [ceW2_val] at hlc
    rw [hlc] at h
    exact absurd h (by simp)
  · rfl


end

end InvGatedDispatch
end BorrowCheck.BC

section Audit
/-! ⭐ EVERY declaration in this module is printed DIRECTLY. -/
#print axioms BorrowCheck.BC.InvGatedDispatch.ce2_pairContract_isSome
#print axioms BorrowCheck.BC.InvGatedDispatch.ce2_pairStep_none
#print axioms BorrowCheck.BC.InvGatedDispatch.ce2_asShrBorrowF_none
#print axioms BorrowCheck.BC.InvGatedDispatch.ce2_pairContractBlk_isSome
#print axioms BorrowCheck.BC.InvGatedDispatch.ce2_asLoanCancelBlk_isSome
#print axioms BorrowCheck.BC.InvGatedDispatch.ceChain2_noStrandedIntro
#print axioms BorrowCheck.BC.InvGatedDispatch.ceChain2_noStrandedElim
#print axioms BorrowCheck.BC.InvGatedDispatch.ce2_composeLoanCancel_isSome
end Audit
