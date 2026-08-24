import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockServe
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Residual

/-!
# `laneBlock4` (v2) — **`h4` on the OLD gate block**, factored through the repair

⭐ **UNREGISTERED, add-only.**  All prior infrastructure this lane built in v1 has since
landed in the live tree and is **adopted here, not re-declared**:
`GenChain.GateBlockCov` / `AdmittedState.GateBlockR` (`GateBlockRepair`), the repaired
cover `blocks_exhaustive'` / `covered_of_blocks'` / `coverageProviderN_of_blocks'`
(`GateBlockRepair`), `GenChain.not_anyGate_of_contravariant` and `block{2,3R}_served`
(`GateBlockServe`), and the containment `AdmittedState.gateBlockR_of_gateBlock`
(`Residual`).  ⛔ v1's `Block4Serve` was a byte-for-byte duplicate of all of these and is
deleted.

## What is new here

`Residual.trans_of_residual` closes `Subtype.trans` through the **OLD** cover, whose fourth
block is `h4 : ∀ s, blockView s → ¬ s.GateBlock → s.Covered`.  As this lane measured in v1,
that block still contains the **entire contravariant- and invariant-gated population**
(because `GateBlock = AnyGate` is covariant-only).  This module **factors** that `h4`:

```
h4 (old)  ⟺  h4R (repaired block 4 — the genuinely gate-free residue)
             ∧  hdiff (the gated difference  ¬GateBlock ∧ GateBlockR)
```

and discharges the difference structurally: it is **empty at covariant**, and at
contravariant / invariant it is served by the gate arms (16 / 17 / 19) — realising the
repair's payoff *inside* `h4`, exactly as `laneIntegrate` recommended (arm-19 route for
`ceChain2`'s family), **without switching the whole cover**.
-/

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — Per-arm "fires ⇒ Covered" projections (single-agnostic)

These project a single firing arm into the 19-way `Covered` disjunction, with **no**
`IsSingle` and **no** polarity hypothesis (the arm's own `isSome` already pins the
polarity).  `GateBlockServe.block3R_served` bundles the same dispatch but needlessly
requires `¬ IsSingle`; these do not, which is what lets them serve the *single* members of
the gated difference too. -/

/-- Arm 16 (`composeForgetGateContra`) fires ⇒ the state is served. -/
theorem AdmittedState.covered_of_composeForgetGateContra_isSome (s : AdmittedState D Δ)
    (harm : (composeForgetGateContra s.hD s.hwb s.c s.w s.recur).isSome = true) :
    s.Covered := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  iterate 15 (apply Or.inr)
  exact Or.inl harm

/-- Arm 17 (`composeForgetGateInv`) fires ⇒ the state is served. -/
theorem AdmittedState.covered_of_composeForgetGateInv_isSome (s : AdmittedState D Δ)
    (harm : (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true) :
    s.Covered := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  iterate 16 (apply Or.inr)
  exact Or.inl harm

/-- Arm 19 (`composeLoanCancel`) fires ⇒ the state is served. -/
theorem AdmittedState.covered_of_composeLoanCancel_isSome (s : AdmittedState D Δ)
    (harm : (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true) :
    s.Covered := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  iterate 18 (apply Or.inr)
  exact harm

/-! ## §2 — The gated difference `block 4 \ block 4'` -/

/-- ⭐ The **difference** block: gate-free under the OLD `GateBlock`, gated under the
    repaired `GateBlockR`.  This is exactly `block 4 \ block 4'`.  Its members are the
    contravariant- and invariant-gated states that `GateBlock` (covariant-only) fails to
    see. -/
def AdmittedState.GateDiff (s : AdmittedState D Δ) : Prop :=
  ¬ s.GateBlock ∧ s.GateBlockR

/-- ⭐ The difference is **EMPTY at covariant**: there `GateBlockCov` is defeq to `AnyGate`
    (`GenChain.gateBlockCov_covariant`), so `¬ GateBlock` and `GateBlockR` cannot both
    hold. -/
theorem AdmittedState.not_gateDiff_covariant (s : AdmittedState D Δ)
    (hp : s.p = .covariant) : ¬ s.GateDiff := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  subst hp
  rintro ⟨hg, hR⟩
  exact hg hR

/-- ⭐⭐ **The difference is SERVED given the gate arms** (single-agnostic).  At covariant
    the difference is empty; at contravariant arm 16 serves it; at invariant arm 17 or
    arm 19 serves it.  ⚠ The arm-`isSome` hypotheses are genuine *added* hypotheses (they
    are `EndsInGate`-bracketed, not free — see
    `GateBlockServe.ceChain2_block3_member_all_gate_arms_decline`), kept usable per the
    disposition rule. -/
theorem AdmittedState.covered_of_gateDiff_of_arms (s : AdmittedState D Δ)
    (hd : s.GateDiff)
    (hcontra : s.p = .contravariant →
        (composeForgetGateContra s.hD s.hwb s.c s.w s.recur).isSome = true)
    (hinv : s.p = .invariant →
        (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true) :
    s.Covered := by
  cases hp : s.p with
  | covariant => exact absurd hd (s.not_gateDiff_covariant hp)
  | contravariant =>
      exact s.covered_of_composeForgetGateContra_isSome (hcontra hp)
  | invariant =>
      rcases hinv hp with h17 | h19
      · exact s.covered_of_composeForgetGateInv_isSome h17
      · exact s.covered_of_composeLoanCancel_isSome h19

/-! ## §3 — ⭐⭐ THE FACTORISATION OF `h4` ON THE OLD BLOCK -/

/-- ⭐⭐ **`h4` on the OLD block ⟸ `h4R` (repaired residue) ∧ the difference served.**

    `by_cases` on `GateBlockR`: a state that is old-gate-free either is *also*
    repaired-gate-free (handed to `h4R`, the genuinely gate-free residue) or lies in the
    gated difference (handed to `hdiff`).  Because `AdmittedState.gateBlockR_of_gateBlock`
    (landed) gives `GateBlock → GateBlockR`, proving `h4` on the OLD block is strictly
    stronger than `h4R` and subsumes it — this theorem exhibits the exact extra content. -/
theorem h4_old_of_h4R_of_diff (V : AdmittedState D Δ → Prop)
    (h4R : ∀ s : AdmittedState D Δ, V s → ¬ s.GateBlockR → s.Covered)
    (hdiff : ∀ s : AdmittedState D Δ, V s → s.GateDiff → s.Covered)
    (s : AdmittedState D Δ) (hv : V s) (hg : ¬ s.GateBlock) : s.Covered := by
  by_cases hR : s.GateBlockR
  · exact hdiff s hv ⟨hg, hR⟩
  · exact h4R s hv hR

/-- ⭐⭐ **The fully unfolded factorisation**: `h4` on the OLD block reduces to exactly two
    obligations — the repaired residue `h4R`, and the gate-arm firing on the gated
    difference — with the covariant case discharged for free. -/
theorem h4_old_of_h4R_of_arms (V : AdmittedState D Δ → Prop)
    (h4R : ∀ s : AdmittedState D Δ, V s → ¬ s.GateBlockR → s.Covered)
    (hcontra : ∀ s : AdmittedState D Δ, V s → s.GateDiff → s.p = .contravariant →
        (composeForgetGateContra s.hD s.hwb s.c s.w s.recur).isSome = true)
    (hinv : ∀ s : AdmittedState D Δ, V s → s.GateDiff → s.p = .invariant →
        (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    (s : AdmittedState D Δ) (hv : V s) (hg : ¬ s.GateBlock) : s.Covered :=
  h4_old_of_h4R_of_diff V h4R
    (fun s hv hd => s.covered_of_gateDiff_of_arms hd (hcontra s hv hd) (hinv s hv hd))
    s hv hg

/-! ## §4 — The headline instance, at the project `V := Block1Empty.blockView`

Plugging the factorisation into `Residual.trans_of_residual` reduces the whole `h4`
hypothesis of the headline to (residue) ∧ (difference arms), keeping `HevQuantN` and `h3`
untouched. -/

/-- ⭐ `Subtype D Δ Γ a c` (the headline conclusion, mirroring `Residual.trans_of_residual`)
    from: block-1 emptiness `HQ`, block-3 `h3`, the repaired residue `h4R`, and the
    gate-arm firing on the gated difference.  The old-block `h4` never appears — it is
    manufactured here from `h4R` + the difference arms. -/
theorem trans_of_residue_and_diff
    (HQ : ∀ {D : DeclCtx} {Δ : TyVarCtx}, QuantProvider.HevQuantN D Δ)
    (h3 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle → s.Covered)
    (h4R : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → ¬ s.GateBlockR → s.Covered)
    (hcontra : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateDiff → s.p = .contravariant →
        (composeForgetGateContra s.hD s.hwb s.c s.w s.recur).isSome = true)
    (hinv : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateDiff → s.p = .invariant →
        (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Residual.trans_of_residual (fun {_ _} => HQ) (fun {_ _} => h3)
    (fun {_ _} s hv hg =>
      h4_old_of_h4R_of_arms Block1Empty.blockView
        (fun s hv hR => h4R s hv hR) (fun s hv hd hp => hcontra s hv hd hp)
        (fun s hv hd hp => hinv s hv hd hp) s hv hg)
    hD hwa h₀ h₁

/-! ## §5 — Axiom audit (scoped BY FILE PATH: this file only)

Control = `DeclineSpec.declineInhabitedWeak_of_declineInhabited` (LONG ⇒ wraps ⇒ carries
`sorryAx` on a continuation line: defect 6/7).  Verify coverage by `comm -23` of
declared-vs-audited NAMES, not by counting lines. -/

#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
#print axioms AdmittedState.covered_of_composeForgetGateContra_isSome
#print axioms AdmittedState.covered_of_composeForgetGateInv_isSome
#print axioms AdmittedState.covered_of_composeLoanCancel_isSome
#print axioms AdmittedState.not_gateDiff_covariant
#print axioms AdmittedState.covered_of_gateDiff_of_arms
#print axioms h4_old_of_h4R_of_diff
#print axioms h4_old_of_h4R_of_arms
#print axioms trans_of_residue_and_diff

end BorrowCheck.BC
