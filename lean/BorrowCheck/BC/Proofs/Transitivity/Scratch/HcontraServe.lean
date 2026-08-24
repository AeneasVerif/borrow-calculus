import BorrowCheck.BC.Proofs.Transitivity.Scratch.ResidualCurrent
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockContraFix

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.HcontraServe — `laneIntegrate`.

  ⭐⭐ TWO results:

  1. §1 — **the arm-16 characterisation** (`composeForgetGateContra`), the missing
     twin of laneBlock23's arm-15 (END-keyed) and arm-17 (both-halves)
     characterisations.  Arm 16 is **HEAD-keyed**: its reader
     `GenChain.forgetGateFrontWalk?` reads `Gen.asForgetGateFirst?` at the head and
     short-circuits if the head is not a front gate (RULE 39, `.cons` none-branch,
     `FrontWalk.lean:187`).

  2. §2 — **the `hcontra` verdict: PROVED, VACUOUSLY.**  The contravariant slice of
     the gated difference `block4 ∖ block4′` is **EMPTY**, because `GateBlockR`
     (= `GateBlockCov`) is *identically false* at contravariant
     (`GenChain.not_gateBlockCov_of_contravariant`, laneGB Part 2) and `GateDiff`
     requires it.  ⇒ `hcontra` holds with no appeal to arm 16 at all, and the
     canonical headline **drops the `hcontra` conjunct**.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace HcontraServe

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — THE ARM-16 CHARACTERISATION -/

/-- ⭐⭐ **Arm 16's `isSome` is exactly its reader's `isSome`**, on a contravariant
    chain — the exact analogue of `GateBlockServe.composeForgetGate_covariant_isSome_iff`.
    Reusable by any lane needing to fire or refute `composeForgetGateContra`. -/
theorem composeForgetGateContra_contravariant_isSome_iff
    {a b : Value} (hD : D.WellFormed) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .contravariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    (composeForgetGateContra hD hwb c w rec).isSome = true ↔
      (GenChain.forgetGateFrontWalk? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 hwb).isSome
        = true := by
  simp only [composeForgetGateContra]
  cases h : GenChain.forgetGateFrontWalk? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 hwb with
  | none => simp
  | some v => simp

/-- The reader at a `single` chain is the head element's front-gate view (`rfl`). -/
theorem forgetGateFrontWalk?_single {a b : Value} (hD : D.WellFormed)
    (gc : FrozenGC D Δ) (g : Gen D Δ Γ .contravariant a b) (hwb : b.WellFormed D Δ) :
    GenChain.forgetGateFrontWalk? hD gc (GenChain.single g) hwb = g.asForgetGateFirst? :=
  rfl

/-- ⭐ **Arm 16 is HEAD-keyed**: the reader declines whenever the head is not a
    front gate (`.cons` none-branch, `FrontWalk.lean:187`).  So a front gate **at
    the head** is *necessary* — the mirror of `EndsInGate` being necessary for
    arm 15. -/
theorem forgetGateFrontWalk?_cons_eq_none_of_head {a m b : Value} (hD : D.WellFormed)
    (gc : FrozenGC D Δ) (g : Gen D Δ Γ .contravariant a m)
    (t : GenChain D Δ Γ .contravariant m b) (hwb : b.WellFormed D Δ)
    (hhead : g.asForgetGateFirst? = none) :
    GenChain.forgetGateFrontWalk? hD gc (GenChain.cons g t) hwb = none := by
  simp only [GenChain.forgetGateFrontWalk?, hhead]

/-- ⭐ **Arm 16 FIRES on a single contravariant front gate**, for every `w`/`rec`
    — the `rfl`-level sufficient boundary (no transport, mirror of arm 15's
    single-gate boundary). -/
theorem composeForgetGateContra_single_isSome_of_frontGate {a b : Value}
    (hD : D.WellFormed) (hwb : b.WellFormed D Δ) (g : Gen D Δ Γ .contravariant a b)
    (w : Normalised (GenChain.single g)) (hw : w.1 = GenChain.single g)
    (rec : ComposeRec D Δ ((GenChain.single g).comp₁, (GenChain.single g).decl,
      (GenChain.single g).mass))
    (hg : g.asForgetGateFirst?.isSome = true) :
    (composeForgetGateContra hD hwb (GenChain.single g) w rec).isSome = true := by
  rw [composeForgetGateContra_contravariant_isSome_iff, hw, forgetGateFrontWalk?_single]
  exact hg

/-! ## §2 — ⭐⭐ `hcontra` IS VACUOUS: the contravariant gated difference is EMPTY -/

/-- ⭐⭐ **The gated difference `block4 ∖ block4′` is EMPTY at contravariant.**  A
    contravariant state has `GateBlockR = GateBlockCov` **false**
    (`GenChain.not_gateBlockCov_of_contravariant`), so `¬GateBlock ∧ GateBlockR`
    cannot hold.  Mirror of `AdmittedState.not_gateDiff_covariant`, but for the
    dual reason (the repaired predicate, not the old one, is the false conjunct). -/
theorem not_gateDiff_contravariant (s : AdmittedState D Δ)
    (hp : s.p = .contravariant) : ¬ s.GateDiff := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  subst hp
  rintro ⟨_hg, hR⟩
  exact GenChain.not_gateBlockCov_of_contravariant _ hR

/-- ⭐⭐⭐ **`hcontra` — PROVED, VACUOUSLY.**  The exact hypothesis shape
    `ResidualCurrent.trans_of_current_residual` (and `Block4Serve`) consumes: at
    contravariant, the gated difference is empty, so the arm-16 obligation never
    arises.  ⛔ Not served by arm 16 — served by the emptiness of its domain. -/
theorem hcontra_vacuous (s : AdmittedState D Δ)
    (_hv : Block1Empty.blockView s) (hd : s.GateDiff) (hp : s.p = .contravariant) :
    (composeForgetGateContra s.hD s.hwb s.c s.w s.recur).isSome = true :=
  absurd hd (not_gateDiff_contravariant s hp)

/-! ## §3 — THE UPDATED CANONICAL HEADLINE — `hcontra` dropped -/

/-- ⭐⭐⭐ **THE CURRENT SMALLEST RESIDUAL, with `hcontra` discharged.**  Four
    hypotheses now: `HevQuantN ∧ Hserve ∧ h4R ∧ hinv ⟹ Subtype.trans`.  The
    contravariant difference arm is supplied internally by `hcontra_vacuous`. -/
theorem trans_of_current_residual_noContra
    (HQ : ∀ {D : DeclCtx} {Δ : TyVarCtx}, QuantProvider.HevQuantN D Δ)
    (Hserve : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
        (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    (h4R : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → ¬ s.GateBlockR → s.Covered)
    (hinv : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateDiff → s.p = .invariant →
        (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  ResidualCurrent.trans_of_current_residual (fun {_ _} => HQ) (fun {_ _} => Hserve)
    (fun {_ _} => h4R) (fun {_ _} s => hcontra_vacuous s) (fun {_ _} => hinv)
    hD hwa h₀ h₁

/-- ⭐ Non-vacuity at the new (4-piece) shape: the residual is sufficient for
    coverage. -/
theorem coverageProviderN_of_current_residual_noContra {D : DeclCtx} {Δ : TyVarCtx}
    (HQ : QuantProvider.HevQuantN D Δ)
    (Hserve : ∀ (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
        (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    (h4R : ∀ (s : AdmittedState D Δ),
        Block1Empty.blockView s → ¬ s.GateBlockR → s.Covered)
    (hinv : ∀ (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateDiff → s.p = .invariant →
        (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true) :
    CoverageProviderN D Δ :=
  ResidualCurrent.coverageProviderN_of_current_residual HQ Hserve h4R
    (fun s => hcontra_vacuous s) hinv

end HcontraServe
end BorrowCheck.BC

/-! ## §4 — GENERATED AUDIT — scope BY FILE PATH; wrapping control. -/

section Audit
#print axioms BorrowCheck.BC.HcontraServe.composeForgetGateContra_contravariant_isSome_iff
#print axioms BorrowCheck.BC.HcontraServe.forgetGateFrontWalk?_single
#print axioms BorrowCheck.BC.HcontraServe.forgetGateFrontWalk?_cons_eq_none_of_head
#print axioms BorrowCheck.BC.HcontraServe.composeForgetGateContra_single_isSome_of_frontGate
#print axioms BorrowCheck.BC.HcontraServe.not_gateDiff_contravariant
#print axioms BorrowCheck.BC.HcontraServe.hcontra_vacuous
#print axioms BorrowCheck.BC.HcontraServe.trans_of_current_residual_noContra
#print axioms BorrowCheck.BC.HcontraServe.coverageProviderN_of_current_residual_noContra
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
