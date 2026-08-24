/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantRecProbe —
  ⭐ **laneQuant's WORKING module (UNREGISTERED — do not add to `Scratch.lean`).**

  ⭐⭐ **THE RULE 59 LEG OF THE FLEET RE-PLAN.**

  `InvGatedDispatch.ce2_dispatch_gap` proves all nineteen arms decline on
  `InvGatedServe.ceChain2`, and
  `InvGatedDispatch.globalCoverageA_residuals_jointly_unsatisfiable` concludes
  `False` from the five residuals.  Both take

      rec : ComposeRec E Δ (ceChain2.comp₁, ceChain2.decl, ceChain2.mass)

  as a HYPOTHESIS, and `ComposeRec` (`Transitivity/ForgetBack.lean`) returns a
  **`SubtypeVT` derivation**, not an `Option` — so it is **not** trivially
  inhabited.  ⚠ RULE 59: a refutation must satisfy EVERY hypothesis.  Until `rec`
  is exhibited, neither theorem refutes anything; both are implications from a
  possibly-empty type.

  ⭐ `MLt` is lexicographic on `Nat × Nat × Nat` (`SubtypeTMeasure.lean`, `def MLt`),
  so `MLt m' m` is uninhabited for every `m'` **iff** `m = (0, 0, 0)`.  If
  `ceChain2`'s measure is `(0, 0, 0)` then `rec` is FREE — inhabited by
  `fun _ _ _ _ _ h => absurd h …` — and the two theorems bite.

  This module settles that, and draws the consequence for
  `FallThrough.CoverageProvider`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.InvGatedDispatch
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FallThrough
import BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantProvider

namespace BorrowCheck.BC
namespace QuantRecProbe

open BotReach InvGatedServe InvGatedDispatch

variable {Δ : TyVarCtx} {Γ : LftCtx}

/-! # §1 — `ceChain2`'s measure -/

theorem ceChain2_comp₁ (Z : Value) : (ceChain2 (Δ := Δ) (Γ := Γ) Z).comp₁ = 0 := by
  rw [GenChain.comp₁, ceChain2_nodes]; rfl

theorem ceChain2_decl (Z : Value) : (ceChain2 (Δ := Δ) (Γ := Γ) Z).decl = 0 := rfl

theorem ceChain2_mass_ne_zero (Z : Value) : (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass ≠ 0 := by
  simp [GenChain.mass, ceChain2, Gen.mass, shrHeadVt, shrGateVt, SubtypeVT.size,
    SubtypeT.size]

/-! # §2 — ⛔ the measure is `(0, 0, m)` with `m ≠ 0`, so `rec` is NOT free by vacuity

`MLt` is lexicographic (`SubtypeTMeasure.lean`, `def MLt`), so `MLt m' (0, 0, m)`
reduces to `m'.1 = 0 ∧ m'.2.1 = 0 ∧ m'.2.2 < m`.  With `m ≠ 0` that is
**satisfiable**, so the "nothing is strictly below, take `absurd`" escape is
CLOSED: inhabiting `rec` at `ceChain2` genuinely requires composing every smaller
reachable state. -/

theorem mlt_below_ceChain2_satisfiable (Z : Value) (z : Nat)
    (hz : z < (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass) :
    MLt (0, 0, z) ((ceChain2 (Δ := Δ) (Γ := Γ) Z).comp₁,
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).decl, (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass) := by
  refine Or.inr ⟨(ceChain2_comp₁ Z).symm, Or.inr ⟨(ceChain2_decl Z).symm, hz⟩⟩

/-! # §3 — ⭐⭐ THE REPAIR: the provider SUPPLIES ITS OWN `rec`

⭐ The RULE 59 leg does not need an external `rec` at all.  A `CoverageProvider`
is strong enough to build one: `coverageProviderN_of_coverageProvider` weakens it
to the form `composeFuelCov` consumes, and `composeFuelCov` then returns a
`SubtypeVT` at every reachable/fresh state — which is exactly a `ComposeRec` at
**any** measure.  Feeding that `rec` back into the provider at `ceChain2` and
contradicting it with `ce2_dispatch_gap` refutes the provider outright. -/

/-- ✅ **A `CoverageProvider` manufactures a `ComposeRec` at every measure.** -/
noncomputable def composeRec_of_coverageProvider {D : DeclCtx} {Δ' : TyVarCtx}
    (cov : CoverageProvider D Δ') (hD : D.WellFormed) (m : Nat × Nat × Nat) :
    ComposeRec D Δ' m :=
  fun c' hr' hf' hwa' hwb' _ =>
    composeFuelCov c'.comp₁ c'.decl c'.mass
      (coverageProviderN_of_coverageProvider cov) hD hwa' hwb' c' hr' hf'
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

/-! ## ⛔⛔⛔ **`CoverageProvider` AT `DeclCtx.empty` IS FALSE** — ⛔ RETIRED

    ⭐ No external `rec` is assumed: §3's `composeRec_of_coverageProvider` builds
    it from `cov` itself.  ⇒ `ce2_dispatch_gap`'s `rec` hypothesis is discharged
    *by the very thing being refuted*, which is what makes this a refutation and
    not an implication from a possibly-empty type.

    ⛔⛔ **OBITUARY (laneInv, L1)**: the theorem this docstring introduced,
    `coverageProvider_empty_false`, is retired — see the obituary block below. -/
/-! # §5 — ⚠ DOES IT CARRY TO `CoverageProviderN` (the form the cascade consumes)?

`composeFuelCov` consumes `CoverageProviderN`, which additionally demands
`_hw : normaliseFullFlip (c.decl + 1) c _ = .inr w`.  So `ceChain2` refutes the
*actual* obligation only if normalisation really returns `ceChain2` itself.
⚠ It could instead return `.inl` (a single `Gen`), in which case `composeFuel`
never consults coverage there and the counterexample would NOT bite. -/

theorem ce2_normaliseFullFlip_self (Z : Value) :
    GenChain.normaliseFullFlip ((ceChain2 (Δ := Δ) (Γ := Γ) Z).decl + 1)
      (ceChain2 (Δ := Δ) (Γ := Γ) Z) (Nat.lt_succ_self _) = .inr (ceW2 Z) := by
  rfl


/-- ✅ **A `CoverageProviderN` also manufactures a `ComposeRec` at every measure** —
    this is the form `composeFuelCov` consumes directly. -/
noncomputable def composeRec_of_coverageProviderN {D : DeclCtx} {Δ' : TyVarCtx}
    (cov : CoverageProviderN D Δ') (hD : D.WellFormed) (m : Nat × Nat × Nat) :
    ComposeRec D Δ' m :=
  fun c' hr' hf' hwa' hwb' _ =>
    composeFuelCov c'.comp₁ c'.decl c'.mass cov hD hwa' hwb' c' hr' hf'
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

/-! # §4 — ⛔⛔⛔ UNCONDITIONAL: `CoverageProvider` at `DeclCtx.empty` IS FALSE

⚠ RULE 59 applied to my own result: the two remaining hypotheses of §3 are
discharged here, so nothing is assumed.  `DeclCtx.empty` has no members, and
`Value.WellFormed`'s `.shrBorrow` clause is just the payload's well-formedness
(`BC/WellFormed.lean`, `def Value.WellFormed`), which `.lit` satisfies by `True`. -/

theorem empty_wellFormed : (BotReach.E).WellFormed := by
  intro T hT
  exact absurd hT (by simp [DeclCtx.Mem, BotReach.E, DeclCtx.empty])

theorem shrBorrowLit_wellFormed (Δ' : TyVarCtx) :
    Value.WellFormed BotReach.E Δ' (.shrBorrow none (.lit .i32)) := by
  simp

/-! ## ⛔⛔⛔ OBITUARY — THE `CoverageProvider`-IS-FALSE CASCADE  (retired by `laneInv`, L1)

Five theorems retired together, all resting on `InvGatedDispatch.ce2_dispatch_gap`:
`coverageProvider_empty_false`, `coverageProviderN_empty_false`,
`coverageProvider_empty_false_uncond`, `coverageProviderN_empty_false_uncond`,
and `globalCoverageProvider_false`.

⛔ **`ce2_dispatch_gap` is now FALSE**: `ceChain2` is served by arm 19
(`InvGatedDispatch.ce2_composeLoanCancel_isSome`), because
`SubtypeVT.pairContract?`'s `invariant` branch is open and
`SubtypeT.pairContract?` has the `(comparison, gate)` row.

⭐⭐⭐ **AND THAT IS THE POINT, NOT A LOSS.**  This cascade's terminal claim was

> *"`FallThrough.GlobalCoverageProvider` IS FALSE, so `Subtype.transOfComposeC`
> — the rehearsed closing edit — is **VACUOUS** as it stands: its hypothesis
> cannot be inhabited."*

⇒ ⭐⭐ **the repair removes the proof that the closing edit is vacuous.**  The
witness that killed the coverage obligation is gone, so the obligation is
**open again** rather than refuted.  ⚠ **Nothing here is retracted as an
argument**: the *reduction* `CoverageProviderN → CoverageProvider` (§3,
`composeRec_of_coverageProvider{,N}`) is untouched and is this section's reusable
content.  ⛔ **What is gone is the WITNESS.**  Anyone reinstating this cascade
needs a new unserved admitted chain, and `ceChain2` is no longer one. -/

/-! # §6 — ⭐ WHAT THE RE-SCOPE ACTUALLY BUYS (laneA1 §P, adjudicated)

§P asks laneQuant to target `CoverageProviderN` instead of `CoverageProvider`.
⭐ Adopted (`QuantProvider.coverageProviderN_of_quantN`).  ⛔ **But it does not
make the obligation satisfiable**, because §4 refutes `CoverageProviderN` itself —
and the refutation *uses* the `_hw` equation rather than dodging it
(`ce2_normaliseFullFlip_self`).

The corollary below is the honest scoreboard entry: the five residuals (∀-closed)
together with the three re-scoped obligations are **jointly unsatisfiable** at
`DeclCtx.empty`. -/

/-! ## ⛔⛔ **OBITUARY — `rescoped_programme_unsatisfiable` (retired by `laneInv`, L1).**
    It closed the loop *"the quantifier-form residual programme is
    unsatisfiable"* by feeding `QuantProvider.coverageProviderN_of_quantN` into
    `coverageProviderN_empty_false_uncond` — and that terminal theorem rested on
    `InvGatedDispatch.ce2_dispatch_gap`, which is now **FALSE** (`ceChain2` is
    served by arm 19).

    ⭐ **The reduction it used is untouched and is the reusable content**:
    `QuantProvider.coverageProviderN_of_quantN` still turns the five residuals
    into a `CoverageProviderN`.  ⛔ **What is gone is the refutation of the
    latter.**  ⚠ **The programme is still dead** — three of the five residuals
    (`Hinvgate`, `Hgated`, `Hgate`) are independently proved false — but it is no
    longer dead *by this route*, and this route must not be cited as if it
    were. -/

end QuantRecProbe
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.QuantRecProbe.ceChain2_comp₁
#print axioms BorrowCheck.BC.QuantRecProbe.ceChain2_decl
#print axioms BorrowCheck.BC.QuantRecProbe.ceChain2_mass_ne_zero
#print axioms BorrowCheck.BC.QuantRecProbe.mlt_below_ceChain2_satisfiable
#print axioms BorrowCheck.BC.QuantRecProbe.composeRec_of_coverageProvider
#print axioms BorrowCheck.BC.QuantRecProbe.empty_wellFormed
#print axioms BorrowCheck.BC.QuantRecProbe.shrBorrowLit_wellFormed
#print axioms BorrowCheck.BC.QuantRecProbe.ce2_normaliseFullFlip_self
#print axioms BorrowCheck.BC.QuantRecProbe.composeRec_of_coverageProviderN
end Audit

-- ⚠ AUDIT HAZARD, recorded where it bit: `#print axioms` output is emitted only on
-- a REAL (re)build.  On a cached `lake build` replay, lake prints nothing, so a
-- grep over a cached build sees ZERO axiom lines — which reads identically to
-- "no `sorryAx`" and to "unaudited".  Force a content change before auditing.
-- ⚠ And the axiom LIST WRAPS across lines, so grepping `sorryAx` on the line that
-- carries the declaration name cannot see it.  Match the whole `[...]` block.
