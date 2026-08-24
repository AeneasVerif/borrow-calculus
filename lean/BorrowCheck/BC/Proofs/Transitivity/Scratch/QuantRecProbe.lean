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

/-- ⛔⛔⛔ **`CoverageProvider` AT `DeclCtx.empty` IS FALSE.**

    ⭐ No external `rec` is assumed: §3's `composeRec_of_coverageProvider` builds
    it from `cov` itself.  ⇒ `ce2_dispatch_gap`'s `rec` hypothesis is discharged
    *by the very thing being refuted*, which is what makes this a refutation and
    not an implication from a possibly-empty type. -/
theorem coverageProvider_empty_false (Γ : LftCtx) (Z : Value) (hD : E.WellFormed)
    (hwZ : Value.WellFormed E Δ (.shrBorrow none Z)) :
    ¬ CoverageProvider E Δ := by
  intro cov
  exact ce2_dispatch_gap (Γ := Γ) Z hD hwZ hwZ (ceChain2_reachable Z) (ceChain2_fresh Z)
    (composeRec_of_coverageProvider cov hD _)
    (cov hD hwZ hwZ (ceChain2 (Δ := Δ) (Γ := Γ) Z) (ceChain2_reachable Z)
      (ceChain2_fresh Z) (ceW2 Z) (composeRec_of_coverageProvider cov hD _))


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

/-- ⛔⛔⛔ **`CoverageProviderN` — the WEAKER form the cascade actually consumes —
    IS FALSE at `DeclCtx.empty`.**

    ⭐ `ce2_normaliseFullFlip_self` closes the §Z escape hatch: `ceChain2` really
    is normalisation's own output, so the extra `_hw` hypothesis is available and
    buys the provider nothing. -/
theorem coverageProviderN_empty_false (Γ' : LftCtx) (Z : Value)
    (hD : (BotReach.E).WellFormed)
    (hwZ : Value.WellFormed BotReach.E Δ (.shrBorrow none Z)) :
    ¬ CoverageProviderN BotReach.E Δ := by
  intro cov
  exact ce2_dispatch_gap (Γ := Γ') Z hD hwZ hwZ (ceChain2_reachable Z) (ceChain2_fresh Z)
    (composeRec_of_coverageProviderN cov hD _)
    (cov hD hwZ hwZ (ceChain2 (Δ := Δ) (Γ := Γ') Z) (ceChain2_reachable Z)
      (ceChain2_fresh Z) (ceW2 Z) (ce2_normaliseFullFlip_self Z)
      (composeRec_of_coverageProviderN cov hD _))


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

/-- ⛔⛔⛔ **THE RESULT.**  `FallThrough.CoverageProvider` is FALSE at
    `DeclCtx.empty`, with **no hypotheses at all**.  Hence
    `FallThrough.GlobalCoverageProvider` is false a fortiori, and any theorem
    whose hypothesis is a `CoverageProvider` (in this strong form) is vacuous. -/
theorem coverageProvider_empty_false_uncond (Δ' : TyVarCtx) (Γ' : LftCtx) :
    ¬ CoverageProvider BotReach.E Δ' :=
  coverageProvider_empty_false (Δ := Δ') Γ' (.lit .i32) empty_wellFormed
    (shrBorrowLit_wellFormed Δ')

/-- ⛔⛔⛔ **THE STRONGER RESULT, UNCONDITIONAL.**  The *weaker* obligation
    `CoverageProviderN` — the one `composeFuelCov` consumes — is false too. -/
theorem coverageProviderN_empty_false_uncond (Δ' : TyVarCtx) (Γ' : LftCtx) :
    ¬ CoverageProviderN BotReach.E Δ' :=
  coverageProviderN_empty_false (Δ := Δ') Γ' (.lit .i32) empty_wellFormed
    (shrBorrowLit_wellFormed Δ')

/-- ⛔⛔⛔ **HENCE `FallThrough.GlobalCoverageProvider` IS FALSE**, so
    `Subtype.transOfComposeC` — laneA1's rehearsed closing edit — is **VACUOUS**
    as it stands: its hypothesis cannot be inhabited. -/
theorem globalCoverageProvider_false : ¬ GlobalCoverageProvider :=
  fun cov => coverageProviderN_empty_false_uncond TyVarCtx.empty LftCtx.empty
    (cov BotReach.E TyVarCtx.empty)

/-! # §6 — ⭐ WHAT THE RE-SCOPE ACTUALLY BUYS (laneA1 §P, adjudicated)

§P asks laneQuant to target `CoverageProviderN` instead of `CoverageProvider`.
⭐ Adopted (`QuantProvider.coverageProviderN_of_quantN`).  ⛔ **But it does not
make the obligation satisfiable**, because §4 refutes `CoverageProviderN` itself —
and the refutation *uses* the `_hw` equation rather than dodging it
(`ce2_normaliseFullFlip_self`).

The corollary below is the honest scoreboard entry: the five residuals (∀-closed)
together with the three re-scoped obligations are **jointly unsatisfiable** at
`DeclCtx.empty`. -/

/-- ⛔⛔ **THE RE-SCOPED PROGRAMME IS UNSATISFIABLE AS IT STANDS.**

    ⭐ Read it the right way round: this does **not** say `HevQuantN`/`HsiQuantN`/
    `HseQuantN` are false — `ceChain2` satisfies all three of the underlying
    predicates — it says that **completing them buys nothing until the dispatch is
    widened**, because the residuals are already jointly unsatisfiable
    (`InvGatedDispatch.globalCoverageA_residuals_jointly_unsatisfiable`) and the
    coverage conclusion they feed is refuted at `ceChain2`. -/
theorem rescoped_programme_unsatisfiable (Δ' : TyVarCtx) (Γ' : LftCtx) (ctor : Nat)
    (hD : (BotReach.E).WellFormed)
    (Hgated : ∀ {Γ : LftCtx} {p : Variance},
      Assembly.GateResidual BotReach.E Δ' Γ p hD ctor)
    (Hadt : ∀ {Γ : LftCtx} {p : Variance}, Assembly.AdtResidual BotReach.E Δ' Γ p hD)
    (Hgate : ∀ {Γ : LftCtx} {p : Variance},
      Assembly.GatedGuardResidual BotReach.E Δ' Γ p hD)
    (Hinvgate : ∀ {Γ : LftCtx} {p : Variance},
      Assembly.InvGatedResidual BotReach.E Δ' Γ p hD)
    (Hendelim : ∀ {Γ : LftCtx} {p : Variance},
      EndElimResidual BotReach.E Δ' Γ p hD ctor)
    (hev : QuantProvider.HevQuantN BotReach.E Δ')
    (hsi : QuantProvider.HsiQuantN BotReach.E Δ')
    (hse : QuantProvider.HseQuantN BotReach.E Δ') : False :=
  coverageProviderN_empty_false_uncond Δ' Γ'
    (QuantProvider.coverageProviderN_of_quantN hD ctor Hgated Hadt Hgate Hinvgate
      Hendelim hev hsi hse)

end QuantRecProbe
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.QuantRecProbe.ceChain2_comp₁
#print axioms BorrowCheck.BC.QuantRecProbe.ceChain2_decl
#print axioms BorrowCheck.BC.QuantRecProbe.ceChain2_mass_ne_zero
#print axioms BorrowCheck.BC.QuantRecProbe.mlt_below_ceChain2_satisfiable
#print axioms BorrowCheck.BC.QuantRecProbe.composeRec_of_coverageProvider
#print axioms BorrowCheck.BC.QuantRecProbe.coverageProvider_empty_false
#print axioms BorrowCheck.BC.QuantRecProbe.empty_wellFormed
#print axioms BorrowCheck.BC.QuantRecProbe.shrBorrowLit_wellFormed
#print axioms BorrowCheck.BC.QuantRecProbe.coverageProvider_empty_false_uncond
#print axioms BorrowCheck.BC.QuantRecProbe.ce2_normaliseFullFlip_self
#print axioms BorrowCheck.BC.QuantRecProbe.composeRec_of_coverageProviderN
#print axioms BorrowCheck.BC.QuantRecProbe.coverageProviderN_empty_false
#print axioms BorrowCheck.BC.QuantRecProbe.coverageProviderN_empty_false_uncond
#print axioms BorrowCheck.BC.QuantRecProbe.globalCoverageProvider_false
#print axioms BorrowCheck.BC.QuantRecProbe.rescoped_programme_unsatisfiable
end Audit

-- ⚠ AUDIT HAZARD, recorded where it bit: `#print axioms` output is emitted only on
-- a REAL (re)build.  On a cached `lake build` replay, lake prints nothing, so a
-- grep over a cached build sees ZERO axiom lines — which reads identically to
-- "no `sorryAx`" and to "unaudited".  Force a content change before auditing.
-- ⚠ And the axiom LIST WRAPS across lines, so grepping `sorryAx` on the line that
-- carries the declaration name cannot see it.  Match the whole `[...]` block.
