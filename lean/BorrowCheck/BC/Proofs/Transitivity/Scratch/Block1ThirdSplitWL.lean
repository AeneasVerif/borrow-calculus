import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1CoveredPlusGBL
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ThirdSplitW

/-! # Third-split assembly for the interior-loan widening -/

namespace BorrowCheck.BC
namespace Block1ThirdSplitWL

variable {D : DeclCtx} {Δ : TyVarCtx}

theorem allElemBlkFlip_leg_GBL (s : AdmittedState D Δ)
    (h : s.w.1.AllElemBlkFlip) :
    Block1CoveredPlus.coveredPlusGBL s :=
  Block1CoveredPlus.coveredPlusGBL_of_coveredPlusGB s
    (Block1NoSubstLift.coveredPlusGB_of_allElemBlkFlip s h)

theorem third_leg_GBL
    (Hinv : ∀ s : AdmittedState D Δ, Block1Split3.Third s →
      s.p = .invariant → Block1Third.GateInvMirrorFires s)
    (HsplitW : ∀ s : AdmittedState D Δ, Block1Split3.Third s →
      (s.p = .invariant ∨ Block1CoveredPlus.coveredPlusGB s))
    (s : AdmittedState D Δ) (h : Block1Split3.Third s) :
    Block1CoveredPlus.coveredPlusGBL s :=
  Block1CoveredPlus.coveredPlusGBL_of_coveredPlusGB s
    (Block1ThirdSplitW.third_leg_of_splitW Hinv HsplitW s h)

theorem blockView_leg_GBL
    (Hgate : ∀ s : AdmittedState D Δ,
      Block1Empty.blockView s → s.GateBlockR →
      Block1CoveredPlus.coveredPlusGBL s)
    (Hgf : ∀ s : AdmittedState D Δ,
      Block1Empty.blockView s → ¬ s.GateBlockR →
      Block1CoveredPlus.coveredPlusGBL s)
    (s : AdmittedState D Δ) (hbv : Block1Empty.blockView s) :
    Block1CoveredPlus.coveredPlusGBL s := by
  by_cases hgR : s.GateBlockR
  case pos =>
    exact Hgate s hbv hgR
  case neg =>
    exact Hgf s hbv hgR

theorem forall_coveredPlusGBL_of_legs
    (Hgate : ∀ s : AdmittedState D Δ,
      Block1Empty.blockView s → s.GateBlockR →
      Block1CoveredPlus.coveredPlusGBL s)
    (Hgf : ∀ s : AdmittedState D Δ,
      Block1Empty.blockView s → ¬ s.GateBlockR →
      Block1CoveredPlus.coveredPlusGBL s)
    (Hinv : ∀ s : AdmittedState D Δ, Block1Split3.Third s →
      s.p = .invariant → Block1Third.GateInvMirrorFires s)
    (HsplitW : ∀ s : AdmittedState D Δ, Block1Split3.Third s →
      (s.p = .invariant ∨ Block1CoveredPlus.coveredPlusGB s)) :
    ∀ s : AdmittedState D Δ, Block1CoveredPlus.coveredPlusGBL s := by
  intro s
  by_cases hbv : Block1Empty.blockView s
  case pos =>
    exact blockView_leg_GBL Hgate Hgf s hbv
  case neg =>
    by_cases hab : s.w.1.AllElemBlkFlip
    case pos =>
      exact allElemBlkFlip_leg_GBL s hab
    case neg =>
      exact third_leg_GBL Hinv HsplitW s ⟨hbv, hab⟩

theorem Subtype.transOfThirdSplitWL
    (Hgate : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → s.GateBlockR →
      Block1CoveredPlus.coveredPlusGBL s)
    (Hgf : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → ¬ s.GateBlockR →
      Block1CoveredPlus.coveredPlusGBL s)
    (Hinv : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s → s.p = .invariant →
      Block1Third.GateInvMirrorFires s)
    (HsplitW : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s →
      (s.p = .invariant ∨ Block1CoveredPlus.coveredPlusGB s))
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) :
    Subtype D Δ Γ a c :=
  Subtype.transOfForallCoveredPlusGBL
    (fun s => forall_coveredPlusGBL_of_legs
      (fun s => Hgate s) (fun s => Hgf s)
      (fun s => Hinv s) (fun s => HsplitW s) s)
    hD hwa h₀ h₁

/-- Monotonicity: every old third-split input lifts unchanged. -/
theorem Subtype.transOfThirdSplitWL_of_old
    (Hgate : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → s.GateBlockR →
      Block1CoveredPlus.coveredPlusGB s)
    (Hgf : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → ¬ s.GateBlockR →
      Block1CoveredPlus.coveredPlusGB s)
    (Hinv : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s → s.p = .invariant →
      Block1Third.GateInvMirrorFires s)
    (HsplitW : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s →
      (s.p = .invariant ∨ Block1CoveredPlus.coveredPlusGB s))
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) :
    Subtype D Δ Γ a c :=
  Subtype.transOfThirdSplitWL
    (fun s hbv hg => Block1CoveredPlus.coveredPlusGBL_of_coveredPlusGB s
      (Hgate s hbv hg))
    (fun s hbv hg => Block1CoveredPlus.coveredPlusGBL_of_coveredPlusGB s
      (Hgf s hbv hg))
    Hinv HsplitW hD hwa h₀ h₁

end Block1ThirdSplitWL
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1ThirdSplitWL.allElemBlkFlip_leg_GBL
#print axioms BorrowCheck.BC.Block1ThirdSplitWL.third_leg_GBL
#print axioms BorrowCheck.BC.Block1ThirdSplitWL.forall_coveredPlusGBL_of_legs
#print axioms BorrowCheck.BC.Block1ThirdSplitWL.Subtype.transOfThirdSplitWL
#print axioms BorrowCheck.BC.Block1ThirdSplitWL.Subtype.transOfThirdSplitWL_of_old
#print axioms BorrowCheck.BC.Block1ThirdSplitW.substDecl_mutBorrow_ne_bot
end Audit
