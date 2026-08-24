import BorrowCheck.BC.Proofs.Transitivity.Scratch.GapInvConsReduce

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RReduce — `laneIntegrate`.

  ⭐⭐ The `h4R` (block-4 gate-free residue) obligation, peeled by
  `GapHeadStructural` exactly as `GapInvCons` was — the concrete half of the
  "must `h4R` go through `viewFires`?" answer.

  ⭐ **Answer (see report §MAP): PARTIALLY-NO.**  A block-4 state with a
  **structural head** (one of the six `composeBox`/`Tuple`/`Adt`/`Field`/`MutLoan`/
  `ShrLoan` arms) is served **directly** by `Block1Arm.covered_of_gapHeadStructural`
  — **no `viewFires`, no stranding**.  This module lands that peel, reducing `h4R`
  to `H4RResidue`: gate-free states with a **non-structural** head.

  ⛔ **The residue genuinely needs stranding.**  A gate-free non-structural head is
  a borrow/loan comparison or an isolated intro/elim; serving it goes through
  `GlobalCoverageHoles.GenChain.viewFires`, which demands
  `NoStrandedIntro ∧ NoStrandedElim` — the `hsi ∧ hse` half of the *original*
  coverage obligation, discharged (would-be) by `ReachStranded.reachable_noStranded{Intro,Elim}`
  (≈46 per-view commuting-conversion `sorry`s, "none closes for free").  ⇒ the peel
  removes the structural part for free; the rest is a dedicated lane.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace H4RReduce

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — the `h4R` structural peel -/

/-- ⭐ **`H4RResidue`** — block-4 gate-free `blockView` states on which **no**
    structural arm fires.  The part of `h4R` that genuinely needs `viewFires`
    (`hsi ∧ hse`); the structural-head part is peeled off for free. -/
def H4RResidue : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → ¬ s.GateBlockR → ¬ Block1Arm.GapHeadStructural s →
    s.Covered

/-- ⭐⭐ **`h4R` FROM `H4RResidue`** — a structural head serves the state directly
    (`Block1Arm.covered_of_gapHeadStructural`, no stranding); otherwise the residue
    applies.  ⇒ `h4R` is reduced; its structural-head part avoids `viewFires`. -/
theorem h4R_of_residue (HR : H4RResidue) :
    ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → ¬ s.GateBlockR → s.Covered := by
  intro D Δ s hv hg
  by_cases hstr : Block1Arm.GapHeadStructural s
  · exact Block1Arm.covered_of_gapHeadStructural s hstr
  · exact HR s hv hg hstr

/-! ## §2 — ⭐⭐ THE FULLY-PEELED CANONICAL HEADLINE

Both block-4 obligations (`h4R` and the gated difference) now route through
`GapHeadStructural`, so structural-head states are served without `viewFires` in
both.  The two residues are the genuine remaining work. -/

/-- ⭐⭐⭐ **THE CURRENT SMALLEST RESIDUAL**, with block 4 fully peeled:
    **`HevQuantN ∧ Hserve ∧ H4RResidue ∧ GapInvConsResidue ⟹ Subtype.trans`**.
    Both fourth/third conjuncts are the non-structural residues; structural heads
    are discharged inside. -/
theorem trans_of_current_residual_peeled
    (HQ : ∀ {D : DeclCtx} {Δ : TyVarCtx}, QuantProvider.HevQuantN D Δ)
    (Hserve : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
        (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    (HR4 : H4RResidue) (HRI : GapInvConsReduce.GapInvConsResidue)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  GapInvConsReduce.trans_of_current_residual_structural (fun {_ _} => HQ)
    (fun {_ _} s => Hserve s) (fun {_ _} s => h4R_of_residue HR4 s) HRI hD hwa h₀ h₁

/-- ⭐ Non-vacuity at the fully-peeled shape. -/
theorem coverageProviderN_of_current_residual_peeled {D : DeclCtx} {Δ : TyVarCtx}
    (HQ : QuantProvider.HevQuantN D Δ)
    (Hserve : ∀ (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
        (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    (HR4 : H4RResidue) (HRI : GapInvConsReduce.GapInvConsResidue) :
    CoverageProviderN D Δ :=
  GapInvConsReduce.coverageProviderN_of_current_residual_structural HQ Hserve
    (fun s => h4R_of_residue HR4 s) HRI

end H4RReduce
end BorrowCheck.BC

/-! ## §3 — GENERATED AUDIT — scope BY FILE PATH; wrapping control. -/

section Audit
#print axioms BorrowCheck.BC.H4RReduce.H4RResidue
#print axioms BorrowCheck.BC.H4RReduce.h4R_of_residue
#print axioms BorrowCheck.BC.H4RReduce.trans_of_current_residual_peeled
#print axioms BorrowCheck.BC.H4RReduce.coverageProviderN_of_current_residual_peeled
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
