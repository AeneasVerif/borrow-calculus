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
theorem ce2_pairContract_none (Z : Value) :
    (Gen.base (shrHeadVt (Δ := Δ) (Γ := Γ) Z)).pairContract?
      (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z)) = none := by
  simp only [Gen.pairContract?]
  split <;> rfl

theorem ce2_pairStep_none (Z : Value) :
    (Gen.base (shrHeadVt (Δ := Δ) (Γ := Γ) Z)).pairStep?
      (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z)) = none := by
  rfl

theorem ce2_asShrBorrowF_none (Z : Value) :
    (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z)).asShrBorrowF? = none := by
  rfl

theorem ce2_pairContractBlk_none (Z : Value) :
    (Gen.base (shrHeadVt (Δ := Δ) (Γ := Γ) Z)).pairContractBlk?
      (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z)) = none := by
  simp only [Gen.pairContractBlk?, ce2_pairContract_none]
  split
  · rename_i hw
    rw [Gen.contractShrBlk?_eq_none_of_noShrBorrow hw.1 hw.2 _ _ (ce2_asShrBorrowF_none Z)]
    rfl
  · rfl

/-- ⛔ **ARM 19 — the SCANNING arm — has nothing to scan.** -/
theorem ce2_asLoanCancelBlk_none (Z : Value) :
    (ceChain2 (Δ := Δ) (Γ := Γ) Z).asLoanCancelBlk? = none := by
  simp only [ceChain2, GenChain.asLoanCancelBlk?, ce2_pairStep_none,
    ce2_pairContractBlk_none]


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

/-- ⭐ **THE NINETEEN-ARM DECLINE TEST on `ceChain2`.**

    ⭐⭐ **EVIDENCE CLASSIFICATION (laneH3's classical-`dite` hazard, applied).**
    "A stuck term is not a verdict" — so each of the nineteen is classified by
    HOW it was obtained.  ⭐ A **succeeding** `rfl` is immune to the hazard by
    construction: had the term been stuck on a guard, `rfl` would have FAILED,
    not succeeded.  The hazard is exclusively about *inferring from failure*.

    * **A — succeeding `rfl` (17 arms: 1–16 and 18).**  Closed by `all_goals try
      rfl`; verified empirically that exactly `refine_17` and `refine_19` survive
      it.  ⚠ Arms 15/16 are forget-gate arms but are `| invariant => exact none`
      **by construction** (`SubtypeTCompose.lean`), so their `rfl` never enters
      `forgetGateBackOr?` / `forgetGateFrontWalk?` and never reaches any of
      `ForgetBack.lean`'s classical guards.  Arm 18's `rfl` reduces its first
      discriminant `forgetGateBack? … reverse.covHalf` to `none` through
      `forgetGateBack?`'s `.cons` short-circuit, which never calls `forgetBack`.
    * **B — exhaustive case-split, succeeding `rfl` in EVERY branch (arm 17).**
      `InvGatedServe.ce2_composeForgetGateInv_none` does
      `cases (forgetGateBack? … covHalf …) <;> rfl`.  ⛔ Nothing is inferred from
      the stuck discriminant: it is split exhaustively, and both branches close
      because the SECOND discriminant is `none` by a succeeding `rfl`
      (`ceChain2_reverse_covHalf_forgetGateBack_none`).
    * **C — classical `dite` SPLIT, never reduced through (arm 19).**
      `ce2_pairContract_none` is `simp only [Gen.pairContract?]; split <;> rfl`;
      `ce2_pairContractBlk_none` splits the second `dite` and discharges its
      `then` branch with the *theorem*
      `Gen.contractShrBlk?_eq_none_of_noShrBorrow` (not a reduction).

    ⇒ ⭐ **ZERO of the nineteen were inferred from a stuck term.**  Both classical
    `dite`s reachable from this chain were *split*; none was reduced through. -/
theorem ceChain2_allArmsDecline
    (hwa hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (hr : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Reachable)
    (hf : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Fresh)
    (rec : ComposeRec E Δ ((ceChain2 (Δ := Δ) (Γ := Γ) Z).comp₁,
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).decl, (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass)) :
    DeclineSpec.AllArmsDecline hD hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf
      (ceW2 Z) rec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rfl
  · exact ce2_composeForgetGateInv_none Z hD hwa hwb (ceW2 Z) (ceW2_val Z) rec
  · simp only [composeLoanCancel, ceW2_val]
    split
    · rfl
    · rename_i heq
      rw [ce2_asLoanCancelBlk_none] at heq
      exact absurd heq (by simp)

/-- ⛔⛔⛔ **THE NINETEEN-ARM DISPATCH DOES NOT COVER ITS DOMAIN.**

    This is `Assembly.globalCoverageA`'s CONCLUSION, negated, at a point where
    every one of its non-residual hypotheses holds:

    * `hwa`, `hwb` — endpoint well-formedness, from `hZ`;
    * `hr` — `InvGatedServe.ceChain2_reachable`;
    * `hf` — `InvGatedServe.ceChain2_fresh`;
    * `w` — `InvGatedServe.ceW2`, with `w.1 = c` (`ceW2_val`);
    * `hev` — `InvGatedServe.ceChain2_allElemViewQ` (`AllElemViewQ`, which is
      what the spine asks for since Lane C's weakening);
    * `hsi`, `hse` — `ceChain2_noStrandedIntro`, `ceChain2_noStrandedElim`.

    ⇒ the defect is NOT confined to `Hinvgate`'s statement.  No restatement of
    `InvGatedResidual`, and no change to the marker or the producer, can serve
    this chain: **there is no arm to route it to.** -/
theorem ce2_dispatch_gap
    (hwa hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (hr : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Reachable) (hf : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Fresh)
    (rec : ComposeRec E Δ ((ceChain2 (Δ := Δ) (Γ := Γ) Z).comp₁, (ceChain2 (Δ := Δ) (Γ := Γ) Z).decl, (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass)) :
    ¬ ((composeBox hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true ∨
      (composeTuple hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true ∨
      (composeAdt hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true ∨
      (composeField hD hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true ∨
      (composeMutLoan hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true ∨
      (composeShrLoan hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true ∨
      (composeMutBorrow hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true ∨
      (composeShrBorrow hD hwa (ceChain2 (Δ := Δ) (Γ := Γ) Z) (ceW2 Z)).isSome = true ∨
      (composeMutLoanSame hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true ∨
      (composeShrLoanRight hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true ∨
      (composeMutLoanDeadLeft hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true ∨
      (composeShrLoanDeadLeft hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true ∨
      (composeMutLoanRight hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true ∨
      (composeMutLoanRightContra hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true ∨
      (composeForgetGate hD hwa (ceChain2 (Δ := Δ) (Γ := Γ) Z) (ceW2 Z) rec).isSome = true ∨
      (composeForgetGateContra hD hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) (ceW2 Z) rec).isSome = true ∨
      (composeForgetGateInv hD hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) (ceW2 Z) rec).isSome = true ∨
      (composeMutLoanRightInv hD hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true ∨
      (composeLoanCancel hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true) := by
  intro h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩ := ceChain2_allArmsDecline Z hD hwa hwb hr hf rec
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals simp_all

/-! ## ⛔⛔⛔ THE CONSEQUENCE — `globalCoverageA`'s FIVE RESIDUALS ARE JOINTLY
     UNSATISFIABLE -/

/-- ⛔⛔⛔ **THE FIVE RESIDUALS OF `Assembly.globalCoverageA` CANNOT ALL BE TRUE.**

    Supply all five and apply the theorem at `InvGatedServe.ceChain2`: the
    conclusion is the nineteen-way disjunction, and `ce2_dispatch_gap` refutes it
    there.  So the conjunction

      `GateResidual ∧ AdtResidual ∧ GatedGuardResidual ∧ InvGatedResidual ∧ EndElimResidual`

    is **inconsistent** at `D = DeclCtx.empty`, `p = .invariant`.

    ⭐ **What this does and does not say.**  It does NOT say `globalCoverageA` is
    wrong — the theorem is proved and stays proved.  It says the programme of
    discharging its five hypotheses **cannot succeed as stated**: at least one of
    the five must remain false.  `InvGatedResidual` is a known member of that set
    (`InvGatedServe.invGatedResidualStmt_false`), but repairing it alone cannot
    help, because the obstruction is that **no arm serves `ceChain2` at all**.
    ⇒ the dispatch needs a new arm (or a widened one), not a new hypothesis. -/
theorem globalCoverageA_residuals_jointly_unsatisfiable
    (hD : E.WellFormed) (ctor : Nat) (Z : Value)
    (hwa hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (rec : ComposeRec E Δ ((ceChain2 (Δ := Δ) (Γ := Γ) Z).comp₁, (ceChain2 (Δ := Δ) (Γ := Γ) Z).decl, (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass))
    (Hgated   : Assembly.GateResidual E Δ Γ .invariant hD ctor)
    (Hadt     : Assembly.AdtResidual E Δ Γ .invariant hD)
    (Hgate    : Assembly.GatedGuardResidual E Δ Γ .invariant hD)
    (Hinvgate : Assembly.InvGatedResidual E Δ Γ .invariant hD)
    (Hendelim : EndElimResidual E Δ Γ .invariant hD ctor) :
    False :=
  ce2_dispatch_gap Z hD hwa hwb (ceChain2_reachable Z) (ceChain2_fresh Z) rec
    (Assembly.globalCoverageA hD ctor Hgated Hadt Hgate Hinvgate Hendelim
      hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) (ceChain2_reachable Z) (ceChain2_fresh Z) (ceW2 Z) rec
      (ceChain2_allElemViewQ Z (ceW2 Z).2.2.2.1)
      (ceChain2_noStrandedIntro Z) (ceChain2_noStrandedElim Z))

end

end InvGatedDispatch
end BorrowCheck.BC

section Audit
/-! ⭐ EVERY declaration in this module is printed DIRECTLY. -/
#print axioms BorrowCheck.BC.InvGatedDispatch.ce2_pairContract_none
#print axioms BorrowCheck.BC.InvGatedDispatch.ce2_pairStep_none
#print axioms BorrowCheck.BC.InvGatedDispatch.ce2_asShrBorrowF_none
#print axioms BorrowCheck.BC.InvGatedDispatch.ce2_pairContractBlk_none
#print axioms BorrowCheck.BC.InvGatedDispatch.ce2_asLoanCancelBlk_none
#print axioms BorrowCheck.BC.InvGatedDispatch.ceChain2_noStrandedIntro
#print axioms BorrowCheck.BC.InvGatedDispatch.ceChain2_noStrandedElim
#print axioms BorrowCheck.BC.InvGatedDispatch.ceChain2_allArmsDecline
#print axioms BorrowCheck.BC.InvGatedDispatch.ce2_dispatch_gap
#print axioms BorrowCheck.BC.InvGatedDispatch.globalCoverageA_residuals_jointly_unsatisfiable
end Audit
