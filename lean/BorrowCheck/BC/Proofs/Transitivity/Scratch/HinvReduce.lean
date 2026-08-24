import BorrowCheck.BC.Proofs.Transitivity.Scratch.HcontraServe
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block2Seam

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.HinvReduce — `laneIntegrate`.

  ⭐⭐ `hinv` — the last conjunct of the canonical headline nobody else owns.

  `hinv` serves the **invariant** slice of the gated difference `block4 ∖ block4′`
  by **arm 17 ∨ arm 19**.  This module:

  1. §1 — proves the gated difference **lives entirely at invariant**
     (`gateDiff_imp_invariant`), from `not_gateDiff_covariant` (laneBlock4) and
     `not_gateDiff_contravariant` (laneGB) — so `hinv` really is the *only*
     remaining slice.
  2. §2 — reduces `hinv` to two named gaps, exactly mirroring laneBlock23's
     `Hserve_of_gaps`: `GapInvCons` (≥2 elements, arm 17 ∨ 19) and `GapInvSingle`
     (single, arm 17).  `hinv_of_gaps : GapInvSingle → GapInvCons → hinv`.
  3. §3 — the verdict: **`hinv` is OPEN**, and the obstruction is precisely the
     ∨/∧ gap I named with `oneSidedVt`: `GateBlockCov` at a single is the
     **disjunction** (one half a gate), but arm 17 needs the **conjunction**
     (both halves), and arm 19 is blind at length one
     (`asLoanCancelBlk?_single_eq_none`).  So `GapInvSingle` is NOT free; whether
     it is *vacuous* is the open question "is a one-sided single invariant gate an
     admitted state?" — the same `oneSidedChain` reachability question I twice
     declined to overclaim.  `GapInvCons` is the invariant analogue of laneBlock23's
     `GapArm19` (arm-19 scan on interior gates) and holds at the canonical witness
     `ceChain2` (`InvGatedDispatch.ce2_composeLoanCancel_isSome`, unconditional).

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace HinvReduce

open InvGatedServe BotReach

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — ⭐⭐ THE GATED DIFFERENCE LIVES ENTIRELY AT INVARIANT -/

/-- ⭐⭐ **`GateDiff → s.p = .invariant`.**  Covariant is empty
    (`Block4Serve.not_gateDiff_covariant`), contravariant is empty
    (`HcontraServe.not_gateDiff_contravariant`) — so the gated difference is a
    one-polarity object.  ⇒ `hinv`'s `s.p = .invariant` hypothesis is *implied* by
    `GateDiff`, and `hinv` is the whole of the difference obligation. -/
theorem gateDiff_imp_invariant (s : AdmittedState D Δ) (hd : s.GateDiff) :
    s.p = .invariant := by
  cases hp : s.p with
  | covariant => exact absurd hd (s.not_gateDiff_covariant hp)
  | contravariant => exact absurd hd (HcontraServe.not_gateDiff_contravariant s hp)
  | invariant => rfl

/-! ## §2 — ⭐⭐ `hinv` FROM TWO NAMED GAPS (mirror of `Hserve_of_gaps`) -/

/-- ⭐ **GAP (single).**  Every invariant single-element gated-difference
    `blockView` state is served by arm 17.  ⚠ Arm 17 needs BOTH covariant halves
    to end in a gate; `GateBlockCov` gives only one (§3), so this is a genuine
    obligation, not free. -/
def GapInvSingle : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → s.GateDiff → s.p = .invariant → s.IsSingle →
    (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true

/-- ⭐ **GAP (cons).**  Every invariant ≥2-element gated-difference `blockView`
    state is served by arm 17 ∨ arm 19.  ⚠ The invariant analogue of
    `GateBlockServe.GapArm19` — arm 19's scan finds a contractible adjacent pair
    ([gate, subst/both] adjacency).  Holds at `ceChain2`. -/
def GapInvCons : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → s.GateDiff → s.p = .invariant → ¬ s.IsSingle →
    (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true
    ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true

/-- ⭐⭐⭐ **`hinv` FROM THE TWO GAPS.**  The exact `hinv` hypothesis shape of
    `ResidualCurrent.trans_of_current_residual` / `Block4Serve.trans_of_residue_and_diff`,
    reduced to `GapInvSingle` + `GapInvCons` by a single split on chain length. -/
theorem hinv_of_gaps (HS : GapInvSingle) (HC : GapInvCons) :
    ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → s.GateDiff → s.p = .invariant →
      (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true
      ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true := by
  intro D Δ s hv hd hp
  rcases s.isSingle_or_not with hsingle | hns
  · exact Or.inl (HS s hv hd hp hsingle)
  · exact HC s hv hd hp hns

/-! ## §3 — ⭐⭐ THE SINGLE-CASE OBSTRUCTION: the ∨/∧ gap, concretely

`GapInvSingle` demands arm 17 on a single, and arm 17 needs BOTH halves to end in
a gate.  `oneSidedVt` (laneGB, `Block2Seam`) — invariant single, backward half a
gate, forward half a comparison — is in `GateBlockCov` (hence the gated difference,
since `GateDiff` at invariant is exactly `GateBlockCov`) yet arm 17 DECLINES on it
for every `w`/`rec`.  So `GapInvSingle` cannot be discharged by arm 17 alone. -/

/-- The `oneSidedVt` chain is in the gated difference reading at invariant: it has
    `GateBlockCov` (its backward half is a gate).  ⚠ `GateDiff` at a *state* also
    needs `¬GateBlock`, which is automatic at invariant
    (`GenChain.not_anyGate_of_invariant`); this is the chain-level half. -/
theorem oneSided_gateBlockCov_and_not_anyGate (Z : Value) :
    (Block2Seam.oneSidedChain (Δ := Δ) (Γ := Γ) Z).GateBlockCov
    ∧ ¬ (Block2Seam.oneSidedChain (Δ := Δ) (Γ := Γ) Z).AnyGate :=
  ⟨Block2Seam.oneSided_gateBlockCov Z, GenChain.not_anyGate_of_invariant _⟩

/-- ⛔⛔ **The single-case gap, as a theorem.**  On `oneSidedVt`'s single chain —
    which is in the gated difference — arm 17 declines for every `w`/`rec`.  So
    `GapInvSingle` is NOT provable by arm 17; it holds only if such states are not
    admitted (the open `oneSidedChain` reachability question). -/
theorem gapInvSingle_obstruction (Z : Value) (hD : E.WellFormed)
    (hwa hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (w : Normalised (Block2Seam.oneSidedChain (Δ := Δ) (Γ := Γ) Z))
    (hw : w.1 = Block2Seam.oneSidedChain Z)
    (rec : ComposeRec E Δ ((Block2Seam.oneSidedChain (Δ := Δ) (Γ := Γ) Z).comp₁,
      (Block2Seam.oneSidedChain (Δ := Δ) (Γ := Γ) Z).decl,
      (Block2Seam.oneSidedChain (Δ := Δ) (Γ := Γ) Z).mass)) :
    composeForgetGateInv hD hwa hwb (Block2Seam.oneSidedChain (Δ := Δ) (Γ := Γ) Z) w rec
      = none :=
  Block2Seam.oneSided_composeForgetGateInv_none Z hD hwa hwb w hw rec

end HinvReduce
end BorrowCheck.BC

/-! ## §4 — GENERATED AUDIT — scope BY FILE PATH; wrapping control. -/

section Audit
#print axioms BorrowCheck.BC.HinvReduce.gateDiff_imp_invariant
#print axioms BorrowCheck.BC.HinvReduce.GapInvSingle
#print axioms BorrowCheck.BC.HinvReduce.GapInvCons
#print axioms BorrowCheck.BC.HinvReduce.hinv_of_gaps
#print axioms BorrowCheck.BC.HinvReduce.oneSided_gateBlockCov_and_not_anyGate
#print axioms BorrowCheck.BC.HinvReduce.gapInvSingle_obstruction
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
