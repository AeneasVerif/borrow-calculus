/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LegsClose — laneThird.

  ⭐⭐⭐ **THE THREE-LEG ASSEMBLY: `∀ s, coveredPlusG s`, conditional ONLY on the two
  remaining firing hypotheses, and the transitivity payoff.**

  `Block1Split3` is the `em`-total split `blockView ∨ AllElemBlkFlip ∨ Third`.  The
  three legs, at the `coveredPlusG` level:

    * **Leg 1 — `blockView s`**: the viewable states, served by the shipped arms
      (`s.Covered`, blocks 2–4 of `blocks_exhaustive`).  Explicit hypothesis
      `Hbv : ∀ s, blockView s → s.Covered`.  ⚠ NOTE: `blockView` is **not** served
      by `composeMutBorrowBlk` — the block arm serves `asMutBorrowBlk?`-firing
      chains, which is *decorrelated* from `blockView` (`Block1Route` trap).  The
      viewable states are covered by the nineteen shipped arms.
    * **Leg 2 — `AllElemBlkFlip s.w.1`**: `allElemBlkFlip_leg` — **UNCONDITIONAL**
      (`Block1FlipLeg`), served by the 21st arm.
    * **Leg 3 — `Third s`**: `Block1Third.third_leg_of_firing` — conditional on
      `Hfire : ∀ s, Third s → GateInvMirrorFires s` (laneFire's target).

  ⇒ `forall_coveredPlusG_of_firing Hbv Hfire : ∀ s, coveredPlusG s`, and through
  `Subtype.transOfForallCoveredPlusG` this yields `Subtype.trans` **conditional on
  exactly `Hbv` and `Hfire`.**  Leg 2 contributes NO open hypothesis.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipLeg
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ThirdServe

namespace BorrowCheck.BC
namespace Block1LegsClose

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐⭐⭐ **THE THREE-LEG ASSEMBLY, `sorry`-free.**  Every admitted state is
    `coveredPlusG`, given leg 1 (`blockView → Covered`) and leg 3's firing
    (`Third → GateInvMirrorFires`); leg 2 is discharged internally.

    ⭐ The elimination is the literal `em`-total three-way split — pasted here so the
    totality is visible: `by_cases blockView`, then `by_cases AllElemBlkFlip`, whose
    two-negative branch is *definitionally* `Block1Split3.Third s`. -/
theorem forall_coveredPlusG_of_firing
    (Hbv : ∀ s : AdmittedState D Δ, Block1Empty.blockView s → s.Covered)
    (Hfire : ∀ s : AdmittedState D Δ,
      Block1Split3.Third s → Block1Third.GateInvMirrorFires s) :
    ∀ s : AdmittedState D Δ, Block1CoveredPlus.coveredPlusG s := by
  intro s
  by_cases hbv : Block1Empty.blockView s
  · -- leg 1: viewable ⇒ shipped-arm covered ⇒ coveredPlusG
    exact Or.inl (Hbv s hbv)
  · by_cases hab : s.w.1.AllElemBlkFlip
    · -- leg 2: uniform flip-block ⇒ 21st arm fires (unconditional)
      exact allElemBlkFlip_leg s hab
    · -- leg 3: Third = ⟨¬blockView, ¬AllElemBlkFlip⟩ ⇒ mirror arm fires (Hfire)
      exact Block1Third.third_leg_of_firing Hfire s ⟨hbv, hab⟩

/-- ⭐⭐⭐ **TRANSITIVITY, conditional on exactly `Hbv` and `Hfire`.**  With leg 1's
    viewable coverage and leg 3's mirror-arm firing, `Subtype.trans` holds
    `sorry`-free.  These two hypotheses ARE the entire remaining work for the
    development. -/
theorem Subtype.transOfBlockViewCoveredAndFiring
    (Hbv : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → s.Covered)
    (Hfire : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s → Block1Third.GateInvMirrorFires s)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.transOfForallCoveredPlusG
    (fun {D Δ} s => forall_coveredPlusG_of_firing (fun s' => Hbv s') (fun s' => Hfire s') s)
    hD hwa h₀ h₁

end Block1LegsClose
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1LegsClose.forall_coveredPlusG_of_firing
#print axioms BorrowCheck.BC.Block1LegsClose.Subtype.transOfBlockViewCoveredAndFiring
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
