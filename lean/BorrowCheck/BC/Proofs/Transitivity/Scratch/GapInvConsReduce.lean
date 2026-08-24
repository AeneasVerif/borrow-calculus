import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Arm
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block4Serve

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.GapInvConsReduce — `laneIntegrate`.

  ⭐⭐ Closing `hinv`'s remaining half (`GapInvCons`) **through** `laneBlock1`'s
  `GapHeadStructural`, as I recommended last round.

  `hinv` reduced (round 6) to `GapInvCons` — the ≥2-element invariant gated
  difference, served by arm 17 ∨ 19.  ⛔ But `GapInvCons`'s *arm17∨19* form cannot
  hold on a **structural-head** state, which is served by a structural arm
  (`composeBox`/`Tuple`/`Adt`/`Field`/`MutLoan`/`ShrLoan`), not by 17/19.  So the
  right move is the **Covered-form** difference obligation, split by whether a
  structural arm fires:

  * structural head fires  → `Covered` by `Block1Arm.covered_of_gapHeadStructural`;
  * no structural arm      → the residue, served by arm 17 ∨ 19.

  ⇒ **`GapInvCons` is REDUCED to `GapInvConsResidue`** — invariant gated
  `blockView` states on which **no structural arm fires**, served by arm 17 ∨ 19.
  `ceChain2` (shrBorrow-comparison head, not one of the six structural arms) lives
  in this residue and is served there by arm 19
  (`InvGatedDispatch.ce2_composeLoanCancel_isSome`), so the residue is
  non-vacuously approachable; its general closure is `laneBlock23`'s `GapArm19`
  adjacency (`composeLoanCancel_eq_none_of_cons_single_rightNotBase`), invariant
  instance.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace GapInvConsReduce

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — the residue, and the reduction of the difference obligation to it -/

/-- ⭐ **`GapInvConsResidue`** — the residue after peeling structural heads: an
    invariant gated-difference `blockView` state on which **no** structural arm
    fires is served by arm 17 ∨ 19.  Strictly smaller than `HinvReduce.GapInvCons`
    (no `p`/`IsSingle` hypotheses — both are implied: `GateDiff → invariant`, and
    no admitted state is single). -/
def GapInvConsResidue : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → s.GateDiff → ¬ Block1Arm.GapHeadStructural s →
    (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true
    ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true

/-- ⭐⭐ **The gated difference is `Covered`, from the residue.**  For each
    difference state, either a structural arm fires (`GapHeadStructural` ⇒
    `Covered`) or the residue serves it by arm 17 ∨ 19.  This is the Covered-form
    `hdiff` that `Block4Serve.h4_old_of_h4R_of_diff` consumes — more general than
    the arm17∨19 `hinv`, so it admits the structural arms `GapInvCons` could not. -/
theorem gatedDiff_covered_of_residue (HR : GapInvConsResidue)
    (s : AdmittedState D Δ) (hv : Block1Empty.blockView s) (hd : s.GateDiff) :
    s.Covered := by
  by_cases hstr : Block1Arm.GapHeadStructural s
  · exact Block1Arm.covered_of_gapHeadStructural s hstr
  · rcases HR s hv hd hstr with h17 | h19
    · exact s.covered_of_composeForgetGateInv_isSome h17
    · exact s.covered_of_composeLoanCancel_isSome h19

/-! ## §2 — ⭐⭐ THE HEADLINE, with `hinv` replaced by `GapInvConsResidue` -/

/-- ⭐⭐⭐ **THE CURRENT SMALLEST RESIDUAL, `hinv` → `GapInvConsResidue`.**  Routes
    the block-4 difference through the Covered-form `h4_old_of_h4R_of_diff`, so a
    structural head serves the state directly.  Four hypotheses, the fourth
    strictly smaller than `GapInvCons` (structural-head states peeled off):
    **`HevQuantN ∧ Hserve ∧ h4R ∧ GapInvConsResidue ⟹ Subtype.trans`.** -/
theorem trans_of_current_residual_structural
    (HQ : ∀ {D : DeclCtx} {Δ : TyVarCtx}, QuantProvider.HevQuantN D Δ)
    (Hserve : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
        (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    (h4R : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → ¬ s.GateBlockR → s.Covered)
    (HR : GapInvConsResidue)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Residual.trans_of_residual (fun {_ _} => HQ)
    (GateBlockServe.h3_oldBlock_of_covGateServed (fun {_ _} s => Hserve s))
    (fun {_ _} s hv hg =>
      h4_old_of_h4R_of_diff Block1Empty.blockView (fun s => h4R s)
        (fun s hv hd => gatedDiff_covered_of_residue HR s hv hd) s hv hg)
    hD hwa h₀ h₁

/-- ⭐ Non-vacuity at the sharpened shape. -/
theorem coverageProviderN_of_current_residual_structural {D : DeclCtx} {Δ : TyVarCtx}
    (HQ : QuantProvider.HevQuantN D Δ)
    (Hserve : ∀ (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
        (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    (h4R : ∀ (s : AdmittedState D Δ),
        Block1Empty.blockView s → ¬ s.GateBlockR → s.Covered)
    (HR : GapInvConsResidue) :
    CoverageProviderN D Δ :=
  Residual.coverageProviderN_of_residual HQ
    (fun s hv hg hns => GateBlockServe.covered_of_arm15_or_arm19 s (Hserve s hv hg hns))
    (fun s hv hg =>
      h4_old_of_h4R_of_diff Block1Empty.blockView h4R
        (fun s hv hd => gatedDiff_covered_of_residue HR s hv hd) s hv hg)

end GapInvConsReduce
end BorrowCheck.BC

/-! ## §3 — GENERATED AUDIT — scope BY FILE PATH; wrapping control. -/

section Audit
#print axioms BorrowCheck.BC.GapInvConsReduce.GapInvConsResidue
#print axioms BorrowCheck.BC.GapInvConsReduce.gatedDiff_covered_of_residue
#print axioms BorrowCheck.BC.GapInvConsReduce.trans_of_current_residual_structural
#print axioms BorrowCheck.BC.GapInvConsReduce.coverageProviderN_of_current_residual_structural
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
