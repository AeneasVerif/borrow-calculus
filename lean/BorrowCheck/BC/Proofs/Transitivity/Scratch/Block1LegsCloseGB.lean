/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1LegsCloseGB — laneThird.

  ⭐⭐⭐ **The three-leg assembly against the `.both`-widened cover `coveredPlusGB`,
  and the transitivity payoff — factored so BOTH anticipated changes are one-liners.**

  Same `em`-total split `blockView ∨ AllElemBlkFlip ∨ Third` as `Block1LegsClose`,
  but every leg now concludes `coveredPlusGB` (serving `.both` loan heads too).

  ⭐ **Deliberately factored for the two changes the supervisor flagged:**
    * the gate case is an **abstract named hypothesis** `Hgate : blockView →
      GateBlockR → Covered` — swapping `GatedScanComplete → GatedScanComplete'`
      touches only its discharge, not this file;
    * each leg is an **independent** `… → coveredPlusGB` hypothesis, so a polarity
      re-split of `Third` (if `Hfire` falls) does not disturb the others.

  Leg 2 (`AllElemBlkFlip`) is discharged UNCONDITIONALLY (lifted from
  `allElemBlkFlip_leg`).  Leg 3 (`Third`) reduces to `Hfire`.  Leg 1 (`blockView`)
  splits gate (`Hgate`) / gate-free (`Hgf`, the `.base`+`.both` residual).
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlusGB
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1FlipLeg
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ThirdServe

namespace BorrowCheck.BC
namespace Block1LegsCloseGB

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! # §1 — legs 2 and 3, lifted to `coveredPlusGB` -/

/-- ✅ **Leg 2 (`AllElemBlkFlip`), UNCONDITIONAL, at `coveredPlusGB`.** -/
theorem allElemBlkFlip_leg_GB (s : AdmittedState D Δ)
    (h : s.w.1.AllElemBlkFlip) : Block1CoveredPlus.coveredPlusGB s :=
  Block1CoveredPlus.coveredPlusGB_of_coveredPlusG s (allElemBlkFlip_leg s h)

/-- ⭐ **Leg 3 (`Third`), at `coveredPlusGB`, conditional on `Hfire`.** -/
theorem third_leg_GB
    (Hfire : ∀ s : AdmittedState D Δ,
      Block1Split3.Third s → Block1Third.GateInvMirrorFires s)
    (s : AdmittedState D Δ) (h : Block1Split3.Third s) :
    Block1CoveredPlus.coveredPlusGB s :=
  Block1CoveredPlus.coveredPlusGB_of_coveredPlusG s
    (Block1Third.third_leg_of_firing Hfire s h)

/-! # §2 — leg 1 (`blockView`), split gate / gate-free -/

/-- ⭐⭐ **Leg 1 (`blockView`), at `coveredPlusGB`.**  Gate case via the abstract
    `Hgate` (⭐ swap `GatedScanComplete → GatedScanComplete'` here only); gate-free
    case via `Hgf` (the `.base`+`.both` residual). -/
theorem blockView_leg_GB
    (Hgate : ∀ s : AdmittedState D Δ,
      Block1Empty.blockView s → s.GateBlockR → s.Covered)
    (Hgf : ∀ s : AdmittedState D Δ,
      Block1Empty.blockView s → ¬ s.GateBlockR → Block1CoveredPlus.coveredPlusGB s)
    (s : AdmittedState D Δ) (hbv : Block1Empty.blockView s) :
    Block1CoveredPlus.coveredPlusGB s := by
  by_cases hgR : s.GateBlockR
  · exact Block1CoveredPlus.coveredPlusGB_of_covered s (Hgate s hbv hgR)
  · exact Hgf s hbv hgR

/-! # §3 — the three-leg assembly and the transitivity payoff -/

/-- ⭐⭐⭐ **THE ASSEMBLY, `sorry`-free.**  Every state is `coveredPlusGB`, given leg 1
    (`Hbv`) and leg 3's firing (`Hfire`); leg 2 is discharged internally.  The `em`
    three-way split is pasted so its totality is visible. -/
theorem forall_coveredPlusGB_of_firing
    (Hbv : ∀ s : AdmittedState D Δ,
      Block1Empty.blockView s → Block1CoveredPlus.coveredPlusGB s)
    (Hfire : ∀ s : AdmittedState D Δ,
      Block1Split3.Third s → Block1Third.GateInvMirrorFires s) :
    ∀ s : AdmittedState D Δ, Block1CoveredPlus.coveredPlusGB s := by
  intro s
  by_cases hbv : Block1Empty.blockView s
  · exact Hbv s hbv
  · by_cases hab : s.w.1.AllElemBlkFlip
    · exact allElemBlkFlip_leg_GB s hab
    · exact third_leg_GB Hfire s ⟨hbv, hab⟩

/-- ⭐⭐⭐ **TRANSITIVITY from the factored legs, `sorry`-free.**  Conditional on:
    `Hgate` (gate case — swappable to `GatedScanComplete'`), `Hgf` (gate-free
    `.base`+`.both` residual), `Hfire` (Third).  ⭐ `hboth` eliminated (T30): the
    `.both` arms discharge their reachability internally from their own `hr`. -/
theorem Subtype.transOfLegsGB
    (Hgate : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → s.GateBlockR → s.Covered)
    (Hgf : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → ¬ s.GateBlockR →
      Block1CoveredPlus.coveredPlusGB s)
    (Hfire : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s → Block1Third.GateInvMirrorFires s)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.transOfForallCoveredPlusGB
    (fun {D Δ} s =>
      forall_coveredPlusGB_of_firing
        (fun s => blockView_leg_GB (fun s => Hgate s) (fun s => Hgf s) s)
        (fun s => Hfire s) s)
    hD hwa h₀ h₁

end Block1LegsCloseGB
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1LegsCloseGB.allElemBlkFlip_leg_GB
#print axioms BorrowCheck.BC.Block1LegsCloseGB.forall_coveredPlusGB_of_firing
#print axioms BorrowCheck.BC.Block1LegsCloseGB.Subtype.transOfLegsGB
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
