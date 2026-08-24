import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block4Serve

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ResidualCurrent — `laneIntegrate`.

  ⭐⭐ THE SINGLE CANONICAL HEADLINE of the *current* smallest residual between
  the tree and `Subtype.trans`, absorbing everything landed since
  `Residual.trans_of_residual`:

  * block 3 (`h3`, old block) is discharged to `Hserve` (laneBlock23's
    `GateBlockServe.h3_oldBlock_of_covGateServed`): "every covariant `blockView`
    block-3 state has arm 15 ∨ arm 19 fire";
  * block 4 (`h4`, old block) is factored (laneBlock4's
    `trans_of_residue_and_diff`) into the repaired residue `h4R` plus
    the gated-difference arms (`hcontra`/`hinv`), the covariant difference being
    empty;
  * block 1 stays the atomic `QuantProvider.HevQuantN` — ⛔ its constructor
    decomposition routes through the `sorry`-measurement
    `QuantRemeasure.normal_noRefl_hasElemViewQ`, so wiring it would poison the
    axiom set; kept opaque on purpose.

  This module supersedes `Residual.trans_of_residual` and
  `trans_of_residue_and_diff` as the headline — both are intermediate
  factorings this one chains through.  Additive, `Scratch/` only.  No `sorry`.
-/

namespace BorrowCheck.BC
namespace ResidualCurrent

/-! ## §1 — THE CANONICAL HEADLINE -/

/-- ⭐⭐⭐ **THE CURRENT SMALLEST RESIDUAL ⟹ `Subtype.trans`.**  Five hypotheses,
    each the finest currently available:

    * `HQ`     — block 1: `HevQuantN` (down to 3 element-view constructors internally);
    * `Hserve` — block 3: covariant gate ≥2 elements fire arm 15 ∨ arm 19;
    * `h4R`    — block 4 residue: genuinely gate-free states (repaired block 4);
    * `hcontra`— gated difference at contravariant: arm 16 fires;
    * `hinv`   — gated difference at invariant: arm 17 ∨ arm 19 fires.

    Everything already proved (blocks 2, the covariant difference, the quantifier
    crossing, the arm→`Covered` injections) is discharged inside. -/
theorem trans_of_current_residual
    (HQ : ∀ {D : DeclCtx} {Δ : TyVarCtx}, QuantProvider.HevQuantN D Δ)
    (Hserve : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
        (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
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
  trans_of_residue_and_diff
    (fun {_ _} => HQ)
    (GateBlockServe.h3_oldBlock_of_covGateServed (fun {_ _} s => Hserve s))
    (fun {_ _} s => h4R s)
    (fun {_ _} s => hcontra s)
    (fun {_ _} s => hinv s)
    hD hwa h₀ h₁
/-! ## §2 — NON-VACUITY at the new shape

The five pieces reconstruct all four serving lemmas at `V := blockView` and hence
`CoverageProviderN D Δ` — the honest domain-indexed obligation, open (not
refuted).  So the residual is not jointly unsatisfiable in any way
`CoverageProviderN` is not; the `globalCoverageA` failure cannot recur. -/

/-- ⭐ The current residual is SUFFICIENT for coverage. -/
theorem coverageProviderN_of_current_residual {D : DeclCtx} {Δ : TyVarCtx}
    (HQ : QuantProvider.HevQuantN D Δ)
    (Hserve : ∀ (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
        (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    (h4R : ∀ (s : AdmittedState D Δ),
        Block1Empty.blockView s → ¬ s.GateBlockR → s.Covered)
    (hcontra : ∀ (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateDiff → s.p = .contravariant →
        (composeForgetGateContra s.hD s.hwb s.c s.w s.recur).isSome = true)
    (hinv : ∀ (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateDiff → s.p = .invariant →
        (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true) :
    CoverageProviderN D Δ :=
  Residual.coverageProviderN_of_residual HQ
    (fun s hv hg hns => GateBlockServe.covered_of_arm15_or_arm19 s (Hserve s hv hg hns))
    (fun s hv hg =>
      h4_old_of_h4R_of_arms Block1Empty.blockView h4R
        (fun s hv hd hp => hcontra s hv hd hp) (fun s hv hd hp => hinv s hv hd hp)
        s hv hg)

end ResidualCurrent
end BorrowCheck.BC

/-! ## §3 — GENERATED AUDIT — scope BY FILE PATH; validate on the WRAPPING control. -/

section Audit
#print axioms BorrowCheck.BC.ResidualCurrent.trans_of_current_residual
#print axioms BorrowCheck.BC.ResidualCurrent.coverageProviderN_of_current_residual
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
