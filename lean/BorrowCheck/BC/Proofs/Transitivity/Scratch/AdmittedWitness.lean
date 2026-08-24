import BorrowCheck.BC.Proofs.Transitivity.Scratch.HinvReduce
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DropReflsCons
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.AdmittedWitness — `laneIntegrate`.

  ⭐⭐⭐ TWO results, both turning on a fact the three blocked lanes overlooked:
  **`hw` is NOT the barrier, and single-element admitted states do not exist.**

  §1 — **`hw` is already solved.**  `GlobalCoverage.normaliseFullFlip_eq_self`
  (Normal ∧ NoRefl ∧ FlipFree ⇒ normalisation is the identity, returning `.inr`)
  and `ComposeRec.ofFuel` (builds `recur` from the fuel) let an `AdmittedState`
  be **constructed mechanically** from a self-normal reachable fresh chain.  The
  witness kit `AdmittedState.ofSelfNormal` packages exactly this.  ⇒ the brief's
  premise "nobody can construct `hw`" is **stale** — the tools exist and
  `QuantRecProbe.ce2_normaliseFullFlip_self` even does the `ceChain2` case by `rfl`.

  §2 — **NO admitted state is `IsSingle`.**  `DropReflsCons.normaliseFullFlip_inr_isCons`
  proves the `.inr` output of normalisation is **always a `cons`** (a one-element
  normal form comes back as `.inl`, which `composeFuel` answers directly, never
  through coverage).  ⇒ `AdmittedState.not_isSingle`, ⇒ `HinvReduce.GapInvSingle`
  is **VACUOUS**, ⇒ ⭐⭐ **`hinv = GapInvCons`** — the single-element half of `hinv`
  closes, and my `oneSidedChain` reachability question is **moot** (a single chain
  can never be an admitted state's normal form, whatever its reachability).

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace AdmittedWitness

open InvGatedServe BotReach

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — ⭐⭐ THE WITNESS KIT: `AdmittedState.ofSelfNormal` -/

/-- ⭐⭐⭐ **THE WITNESS KIT.**  Package a `cons` chain that is `Reachable`,
    `Fresh`, and its own normal form (`Normal ∧ NoRefl ∧ FlipFree`) into a full
    `AdmittedState` — discharging `hw` via `GlobalCoverage.normaliseFullFlip_eq_self`.

    ⭐ `hw` is **NOT** the barrier the brief feared: it is `.inr`-by-construction
    on a self-normal chain, and `QuantRecProbe.ce2_normaliseFullFlip_self` even
    does the `ceChain2` case by `rfl`.  ⛔ **The real barrier is `recur`**: a
    `ComposeRec` at the chain's own measure can only be built by
    `DeclineSpec.ComposeRec.ofFuel`, which routes through `composeFuel` and
    therefore carries the `:2114` `sorry` — the project's *terminal* target.  So
    `recur` is taken **as a parameter** here, keeping the kit itself axiom-clean
    and isolating the one unavoidable dependency; see §5 of the report. -/
noncomputable def _root_.BorrowCheck.BC.AdmittedState.ofSelfNormal
    {a m b : Value} {p : Variance} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hr : (GenChain.cons g t).Reachable) (hf : (GenChain.cons g t).Fresh)
    (hn : (GenChain.cons g t).Normal) (hnr : (GenChain.cons g t).NoRefl)
    (hff : (GenChain.cons g t).FlipFree)
    (recur : ComposeRec D Δ ((GenChain.cons g t).comp₁,
      (GenChain.cons g t).decl, (GenChain.cons g t).mass)) : AdmittedState D Δ :=
  let he := GlobalCoverage.normaliseFullFlip_eq_self
    ((GenChain.cons g t).decl + 1) g t (Nat.lt_succ_self _) hn hnr hff
  { Γ := Γ, p := p, a := a, b := b, hD := hD, hwa := hwa, hwb := hwb,
    c := GenChain.cons g t, hr := hr, hf := hf,
    w := he.choose, hw := he.choose_spec.1,
    recur := recur }

/-- ⭐ The kit's normalised chain is the input chain (normalisation is the
    identity on a self-normal chain). -/
theorem admittedState_ofSelfNormal_w1
    {a m b : Value} {p : Variance} (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hr : (GenChain.cons g t).Reachable) (hf : (GenChain.cons g t).Fresh)
    (hn : (GenChain.cons g t).Normal) (hnr : (GenChain.cons g t).NoRefl)
    (hff : (GenChain.cons g t).FlipFree)
    (recur : ComposeRec D Δ ((GenChain.cons g t).comp₁,
      (GenChain.cons g t).decl, (GenChain.cons g t).mass)) :
    (AdmittedState.ofSelfNormal hD hwa hwb g t hr hf hn hnr hff recur).w.1
      = GenChain.cons g t :=
  (GlobalCoverage.normaliseFullFlip_eq_self ((GenChain.cons g t).decl + 1) g t
    (Nat.lt_succ_self _) hn hnr hff).choose_spec.2

/-! ## §2 — ⭐⭐ NO ADMITTED STATE IS `IsSingle` ⇒ `GapInvSingle` VACUOUS -/

/-- ⭐⭐ **The normalised chain of every admitted state is a `cons`.**  Directly
    from `DropReflsCons.normaliseFullFlip_inr_isCons` applied to the state's own
    `hw`. -/
theorem _root_.BorrowCheck.BC.AdmittedState.w1_isCons (s : AdmittedState D Δ) :
    s.w.1.IsCons :=
  DropReflsCons.normaliseFullFlip_inr_isCons (s.c.decl + 1) s.c
    (Nat.lt_succ_self _) s.w s.hw

/-- ⭐⭐⭐ **NO ADMITTED STATE IS `IsSingle`.**  A one-element normal form is
    returned by normalisation as `.inl` (a bare `Gen`), never as the `.inr w` an
    `AdmittedState` carries — so `w.1` is always a `cons`.  ⇒ block 2 of the whole
    cover, and the single half of `hinv`, have **empty domains**. -/
theorem _root_.BorrowCheck.BC.AdmittedState.not_isSingle (s : AdmittedState D Δ) :
    ¬ s.IsSingle := by
  rintro ⟨g, hg⟩
  have hc := s.w1_isCons
  rw [hg] at hc
  exact (DropReflsCons.not_isCons_single g) hc

/-- ⭐⭐ **`GapInvSingle` IS VACUOUS.**  Its `IsSingle` hypothesis is never
    satisfied (§2), so the obligation holds with nothing to prove. -/
theorem gapInvSingle_vacuous : HinvReduce.GapInvSingle :=
  fun s _hv _hd _hp hs => absurd hs s.not_isSingle

/-- ⭐⭐⭐ **`hinv` REDUCES TO `GapInvCons` ALONE.**  The single case is discharged
    by vacuity; only the ≥2-element gap remains.  This is the exact `hinv`
    hypothesis shape the canonical headline consumes. -/
theorem hinv_of_gapInvCons (HC : HinvReduce.GapInvCons) :
    ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → s.GateDiff → s.p = .invariant →
      (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true
      ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true :=
  HinvReduce.hinv_of_gaps gapInvSingle_vacuous HC

/-! ## §2b — ⭐⭐ THE SHARPENED CANONICAL HEADLINE: `hinv` → `GapInvCons` -/

/-- ⭐⭐⭐ **THE CURRENT SMALLEST RESIDUAL, `hinv` replaced by `GapInvCons`.**  Since
    `GapInvSingle` is vacuous, `hinv`'s single-element half is discharged; only the
    ≥2-element invariant gated case (`GapInvCons`) remains.  Four hypotheses, the
    fourth strictly smaller than before:
    **`HevQuantN ∧ Hserve ∧ h4R ∧ GapInvCons ⟹ Subtype.trans`.** -/
theorem trans_of_current_residual_gapInvCons
    (HQ : ∀ {D : DeclCtx} {Δ : TyVarCtx}, QuantProvider.HevQuantN D Δ)
    (Hserve : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
        (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    (h4R : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → ¬ s.GateBlockR → s.Covered)
    (HC : HinvReduce.GapInvCons)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  HcontraServe.trans_of_current_residual_noContra HQ Hserve h4R
    (fun {_ _} s => hinv_of_gapInvCons HC s) hD hwa h₀ h₁

/-- ⭐ Non-vacuity at the sharpened shape. -/
theorem coverageProviderN_of_current_residual_gapInvCons {D : DeclCtx} {Δ : TyVarCtx}
    (HQ : QuantProvider.HevQuantN D Δ)
    (Hserve : ∀ (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
        (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    (h4R : ∀ (s : AdmittedState D Δ),
        Block1Empty.blockView s → ¬ s.GateBlockR → s.Covered)
    (HC : HinvReduce.GapInvCons) :
    CoverageProviderN D Δ :=
  HcontraServe.coverageProviderN_of_current_residual_noContra HQ Hserve h4R
    (fun s => hinv_of_gapInvCons HC s)

/-! ## §3 — ⭐ WORKED EXAMPLE: `ceChain2` as a genuine `AdmittedState`

Demonstrates the kit end-to-end on the canonical witness (given `Z`'s
well-formedness).  `ceChain2 = cons (base shrHeadVt) (single (base shrGateVt))`,
and all five self-normal/reachability certificates are already in the tree. -/

/-- ⭐⭐ `ceChain2`, packaged as a real `AdmittedState` by the kit — the
    construction the endgame previously could only *assume*.  ⚠ `recur` is a
    parameter: supplying `DeclineSpec.ComposeRec.ofFuel` for it makes the result
    carry the `composeFuel` `sorry` (§5), which is why the kit does not build it. -/
noncomputable def admittedCe2 (Z : Value) (hD : E.WellFormed)
    (hwa hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (recur : ComposeRec E Δ ((ceChain2 (Δ := Δ) (Γ := Γ) Z).comp₁,
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).decl, (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass)) :
    AdmittedState E Δ :=
  AdmittedState.ofSelfNormal hD hwa hwb
    (Gen.base (shrHeadVt (Δ := Δ) (Γ := Γ) Z))
    (GenChain.single (Gen.base (shrGateVt (Δ := Δ) (Γ := Γ) Z)))
    (ceChain2_reachable Z) (ceChain2_fresh Z)
    (ceChain2_normal Z) (ceChain2_noRefl Z) (ceChain2_flipFree Z) recur

/-- ✅ Its normalised chain is `ceChain2` — the kit produced the intended state. -/
theorem admittedCe2_w1 (Z : Value) (hD : E.WellFormed)
    (hwa hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (recur : ComposeRec E Δ ((ceChain2 (Δ := Δ) (Γ := Γ) Z).comp₁,
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).decl, (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass)) :
    (admittedCe2 (Δ := Δ) (Γ := Γ) Z hD hwa hwb recur).w.1 = ceChain2 Z :=
  admittedState_ofSelfNormal_w1 hD hwa hwb _ _ _ _ _ _ _ recur

end AdmittedWitness
end BorrowCheck.BC

/-! ## §4 — GENERATED AUDIT — scope BY FILE PATH; wrapping control. -/

section Audit
#print axioms BorrowCheck.BC.AdmittedState.ofSelfNormal
#print axioms BorrowCheck.BC.AdmittedWitness.admittedState_ofSelfNormal_w1
#print axioms BorrowCheck.BC.AdmittedState.w1_isCons
#print axioms BorrowCheck.BC.AdmittedState.not_isSingle
#print axioms BorrowCheck.BC.AdmittedWitness.gapInvSingle_vacuous
#print axioms BorrowCheck.BC.AdmittedWitness.hinv_of_gapInvCons
#print axioms BorrowCheck.BC.AdmittedWitness.trans_of_current_residual_gapInvCons
#print axioms BorrowCheck.BC.AdmittedWitness.coverageProviderN_of_current_residual_gapInvCons
#print axioms BorrowCheck.BC.AdmittedWitness.admittedCe2
#print axioms BorrowCheck.BC.AdmittedWitness.admittedCe2_w1
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
