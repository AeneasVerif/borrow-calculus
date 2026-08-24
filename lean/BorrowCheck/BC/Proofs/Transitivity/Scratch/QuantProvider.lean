/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantProvider —
  ⭐ **laneQuant's WORKING module (UNREGISTERED — do not add to `Scratch.lean`).**

  ⭐⭐ **THE PURPOSE.**  `Assembly.globalCoverageA` proves the nineteen-way
  coverage disjunction *at one state*, from five residual hypotheses **plus**
  three state-level premises `hev`/`hsi`/`hse`.  `FallThrough.CoverageProvider`
  is the same disjunction **universally quantified over states**, and it is what
  `composeFuelCov` / `composeChainC` / `Subtype.transOfComposeC` consume.

  This module NAMES the exact quantifier gap between them — `HevQuant`,
  `HsiQuant`, `HseQuant` — and **machine-checks that those three, together with
  the ∀-forms of the five residuals, are EXACTLY what is missing**: nothing
  else, and no side condition (RULE 72).

  ⚠ It proves nothing new about coverage; it is a *statement* artefact.  Its
  value is that from now on step (1) of the endgame is a single named target
  instead of prose.

  ⛔ **It does NOT discharge `HevQuant`/`HsiQuant`/`HseQuant`.**  See
  `reports/report-laneQuant-arbitrary-states.md` for the per-hypothesis verdict
  (short version: `hev` is REFUTED as stated, `hsi`/`hse` are open).
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Assembly
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FallThrough

namespace BorrowCheck.BC
namespace QuantProvider

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! # §1 — the three state-level premises, universally quantified

⚠ Each is stated at **exactly** the arity `CoverageProvider` supplies: the state
is `(c, hr, hf, w)`, and the premise is about the *normalised* chain `w.1`. -/

/-- ⭐ **`hev` at arbitrary states.** -/
def HevQuant (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b),
    c.Reachable → c.Fresh → ∀ (w : Normalised c), w.1.AllElemViewQ w.2.2.2.1

/-- ⭐ **`hsi` at arbitrary states.** -/
def HsiQuant (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b),
    c.Reachable → c.Fresh → ∀ (w : Normalised c), w.1.NoStrandedIntro

/-- ⭐ **`hse` at arbitrary states.** -/
def HseQuant (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b),
    c.Reachable → c.Fresh → ∀ (w : Normalised c), w.1.NoStrandedElim

/-! # §2 — ✅ the quantifier step, machine-checked

`globalCoverageA` + the ∀-forms of its five residuals + the three above **is**
`CoverageProvider`.  ⚠ RULE 72: no hypothesis beyond those was added — the
statement below is the honest price. -/

/-- ✅✅ **THE QUANTIFIER STEP.**  ⚠ This is a *reduction*, not a discharge: it
    says step (1) of the endgame is exactly `HevQuant ∧ HsiQuant ∧ HseQuant`
    once the four racing lanes make the five residuals unconditional. -/
theorem coverageProvider_of_quant (hD : D.WellFormed) (ctor : Nat)
    (Hgated : ∀ {Γ : LftCtx} {p : Variance}, Assembly.GateResidual D Δ Γ p hD ctor)
    (Hadt : ∀ {Γ : LftCtx} {p : Variance}, Assembly.AdtResidual D Δ Γ p hD)
    (Hgate : ∀ {Γ : LftCtx} {p : Variance}, Assembly.GatedGuardResidual D Δ Γ p hD)
    (Hinvgate : ∀ {Γ : LftCtx} {p : Variance}, Assembly.InvGatedResidual D Δ Γ p hD)
    (Hendelim : ∀ {Γ : LftCtx} {p : Variance}, EndElimResidual D Δ Γ p hD ctor)
    (hev : HevQuant D Δ) (hsi : HsiQuant D Δ) (hse : HseQuant D Δ) :
    CoverageProvider D Δ := by
  intro Γ p a b hD' hwa hwb c hr hf w rec
  exact Assembly.globalCoverageA hD' ctor Hgated Hadt Hgate Hinvgate Hendelim
    hwa hwb c hr hf w rec (hev c hr hf w) (hsi c hr hf w) (hse c hr hf w)


/-! # §5 — ⭐ THE RE-SCOPED (`N`) FORMS — laneA1's §P interlock, adopted

`composeFuelCov` consumes `CoverageProviderN`, which applies coverage **only at
normalisation's own output** and hands the builder the equation
`_hw : normaliseFullFlip (c.decl + 1) c _ = .inr w` for free.  ⭐ So the three
obligations are needed only at those `w`, with `_hw` available.

⚠ Point 3 of §P confirmed at source and NOT weakened here: `Γ`, `p`, `a`, `b` stay
universally quantified — **all three polarities** — because `CoverageProviderN`
quantifies over them. -/

/-- ⭐ `hev` at normalisation's own outputs. -/
def HevQuantN (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b),
    c.Reachable → c.Fresh → ∀ (w : Normalised c),
      GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) = .inr w →
      w.1.AllElemViewQ w.2.2.2.1

/-- ⭐ `hsi` at normalisation's own outputs. -/
def HsiQuantN (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b),
    c.Reachable → c.Fresh → ∀ (w : Normalised c),
      GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) = .inr w →
      w.1.NoStrandedIntro

/-- ⭐ `hse` at normalisation's own outputs. -/
def HseQuantN (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : LftCtx} {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b),
    c.Reachable → c.Fresh → ∀ (w : Normalised c),
      GenChain.normaliseFullFlip (c.decl + 1) c (Nat.lt_succ_self _) = .inr w →
      w.1.NoStrandedElim

/-- ✅ **THE RE-SCOPED QUANTIFIER STEP.**  Same shape as
    `coverageProvider_of_quant`, at the weaker target `CoverageProviderN` and with
    the three obligations in their `N`-forms.  ⚠ RULE 72: no hypothesis added. -/
theorem coverageProviderN_of_quantN (hD : D.WellFormed) (ctor : Nat)
    (Hgated : ∀ {Γ : LftCtx} {p : Variance}, Assembly.GateResidual D Δ Γ p hD ctor)
    (Hadt : ∀ {Γ : LftCtx} {p : Variance}, Assembly.AdtResidual D Δ Γ p hD)
    (Hgate : ∀ {Γ : LftCtx} {p : Variance}, Assembly.GatedGuardResidual D Δ Γ p hD)
    (Hinvgate : ∀ {Γ : LftCtx} {p : Variance}, Assembly.InvGatedResidual D Δ Γ p hD)
    (Hendelim : ∀ {Γ : LftCtx} {p : Variance}, EndElimResidual D Δ Γ p hD ctor)
    (hev : HevQuantN D Δ) (hsi : HsiQuantN D Δ) (hse : HseQuantN D Δ) :
    CoverageProviderN D Δ := by
  intro Γ p a b hD' hwa hwb c hr hf w hw rec
  exact Assembly.globalCoverageA hD' ctor Hgated Hadt Hgate Hinvgate Hendelim
    hwa hwb c hr hf w rec (hev c hr hf w hw) (hsi c hr hf w hw) (hse c hr hf w hw)

/-- ✅ The `N`-forms are **weaker**: an unrestricted supplier serves them. -/
theorem hevQuantN_of_hevQuant (h : HevQuant D Δ) : HevQuantN D Δ :=
  fun c hr hf w _ => h c hr hf w

theorem hsiQuantN_of_hsiQuant (h : HsiQuant D Δ) : HsiQuantN D Δ :=
  fun c hr hf w _ => h c hr hf w

theorem hseQuantN_of_hseQuant (h : HseQuant D Δ) : HseQuantN D Δ :=
  fun c hr hf w _ => h c hr hf w

end QuantProvider
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.QuantProvider.HevQuant
#print axioms BorrowCheck.BC.QuantProvider.HsiQuant
#print axioms BorrowCheck.BC.QuantProvider.HseQuant
#print axioms BorrowCheck.BC.QuantProvider.coverageProvider_of_quant
#print axioms BorrowCheck.BC.QuantProvider.HevQuantN
#print axioms BorrowCheck.BC.QuantProvider.HsiQuantN
#print axioms BorrowCheck.BC.QuantProvider.HseQuantN
#print axioms BorrowCheck.BC.QuantProvider.coverageProviderN_of_quantN
#print axioms BorrowCheck.BC.QuantProvider.hevQuantN_of_hevQuant
#print axioms BorrowCheck.BC.QuantProvider.hsiQuantN_of_hsiQuant
#print axioms BorrowCheck.BC.QuantProvider.hseQuantN_of_hseQuant
end Audit

-- ⚠ AUDIT HAZARD, recorded where it bit: `#print axioms` output is emitted only on
-- a REAL (re)build.  On a cached `lake build` replay, lake prints nothing, so a
-- grep over a cached build sees ZERO axiom lines — which reads identically to
-- "no `sorryAx`" and to "unaudited".  Force a content change before auditing.
-- ⚠ And the axiom LIST WRAPS across lines, so grepping `sorryAx` on the line that
-- carries the declaration name cannot see it.  Match the whole `[...]` block.
