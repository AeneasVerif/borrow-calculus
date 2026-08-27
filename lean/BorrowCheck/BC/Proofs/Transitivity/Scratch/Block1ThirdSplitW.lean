import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ThirdSplit

namespace BorrowCheck.BC
namespace Block1ThirdSplitW

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- The corrected third leg with its non-invariant branch generalized from the
    shipped cover to `coveredPlusGB`. -/
theorem third_leg_of_splitW
    (Hinv : ∀ s : AdmittedState D Δ, Block1Split3.Third s →
      s.p = .invariant → Block1Third.GateInvMirrorFires s)
    (HsplitW : ∀ s : AdmittedState D Δ, Block1Split3.Third s →
      (s.p = .invariant ∨ Block1CoveredPlus.coveredPlusGB s)) :
    ∀ s : AdmittedState D Δ, Block1Split3.Third s →
      Block1CoveredPlus.coveredPlusGB s :=
  fun s ht => (HsplitW s ht).elim
    (fun hp => Block1CoveredPlus.coveredPlusGB_of_coveredPlusG s
      (Block1Third.coveredPlusG_of_gateInvMirror_isSome s (Hinv s ht hp)))
    id

/-- The block-view leg with both gate branches stated directly at the widened
    cover. -/
theorem blockView_leg_GBW
    (Hgate : ∀ s : AdmittedState D Δ, Block1Empty.blockView s →
      s.GateBlockR → Block1CoveredPlus.coveredPlusGB s)
    (Hgf : ∀ s : AdmittedState D Δ, Block1Empty.blockView s →
      ¬ s.GateBlockR → Block1CoveredPlus.coveredPlusGB s)
    (s : AdmittedState D Δ) (hbv : Block1Empty.blockView s) :
    Block1CoveredPlus.coveredPlusGB s := by
  by_cases hgR : s.GateBlockR
  · exact Hgate s hbv hgR
  · exact Hgf s hbv hgR

/-- Transitivity from the corrected third split, with every coverage-producing
    hypothesis stated at `coveredPlusGB`. -/
theorem Subtype.transOfThirdSplitW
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
  Subtype.transOfForallCoveredPlusGB
    (fun s =>
      Block1ThirdSplit.forall_coveredPlusGB_of_legs'
        (fun s => blockView_leg_GBW
          (fun s => Hgate s) (fun s => Hgf s) s)
        (fun s => third_leg_of_splitW
          (fun s => Hinv s) (fun s => HsplitW s) s) s)
    hD hwa h₀ h₁

/-- The old coverage hypotheses imply the generalized hypotheses, so the
    generalized assembly preserves the original interface. -/
theorem Subtype.transOfThirdSplitW_of_old
    (Hgate : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → s.GateBlockR → s.Covered)
    (Hgf : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → ¬ s.GateBlockR →
      Block1CoveredPlus.coveredPlusGB s)
    (Hinv : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s → s.p = .invariant →
      Block1Third.GateInvMirrorFires s)
    (Hsplit : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s → (s.p = .invariant ∨ s.Covered))
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) :
    Subtype D Δ Γ a c :=
  Subtype.transOfThirdSplitW
    (fun s hbv hg => Block1CoveredPlus.coveredPlusGB_of_covered s
      (Hgate s hbv hg))
    Hgf Hinv
    (fun s ht => (Hsplit s ht).elim Or.inl
      (fun hcov => Or.inr
        (Block1CoveredPlus.coveredPlusGB_of_covered s hcov)))
    hD hwa h₀ h₁

/-- The exact non-invariant third-leg obligation at the widened cover. -/
def NonInvariantThirdCoveredW : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Split3.Third s → s.p ≠ .invariant →
      Block1CoveredPlus.coveredPlusGB s

/-- The widened non-invariant obligation supplies `HsplitW`. -/
theorem HsplitW_of_nonInvariantThirdCoveredW
    (H : NonInvariantThirdCoveredW)
    {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ)
    (ht : Block1Split3.Third s) :
    s.p = .invariant ∨ Block1CoveredPlus.coveredPlusGB s := by
  by_cases hp : s.p = .invariant
  · exact Or.inl hp
  · exact Or.inr (H s ht hp)

/-- Conversely, `HsplitW` contains exactly the widened non-invariant
    obligation. -/
theorem nonInvariantThirdCoveredW_of_HsplitW
    (HsplitW : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Split3.Third s →
      (s.p = .invariant ∨ Block1CoveredPlus.coveredPlusGB s)) :
    NonInvariantThirdCoveredW := by
  intro D Δ s ht hp
  rcases HsplitW s ht with hi | hcov
  · exact absurd hi hp
  · exact hcov

/-- Arm 20 is a uniform walk: a block in the tail does not make it fire when
    the head itself declines the mutable-borrow block view. -/
theorem asMutBorrowBlk?_cons_eq_none_of_head_none
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a m b : Value} (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hg : Gen.asMutBorrowBlk? g = none) :
    GenChain.asMutBorrowBlk? (GenChain.cons g t) = none := by
  simp only [GenChain.asMutBorrowBlk?, hg]

/-- A substitution block over a mutable-borrow declared type cannot have a
    `bot` left endpoint: substitution preserves the outer mutable-borrow
    constructor. This makes `[Subtype-Bot, subst@mutBorrow]` ill-typed as a
    composable chain. -/
theorem substDecl_mutBorrow_ne_bot
    (T_d : TypeDecl) (β : Option Lifetime) (σ_p σ_c : Value)
    (αs : List (Option Lifetime)) (τs : List Value) (τ_b : Value) :
    (Value.mutBorrow β σ_p σ_c).substDecl T_d αs τs ≠ .bot τ_b := by
  intro h
  have ht := Value.headTag_substDecl T_d αs τs
    (Value.mutBorrow β σ_p σ_c)
  rcases ht with hvar | heq
  · exact Value.HeadTag.noConfusion hvar
  · rw [h] at heq
    exact Value.HeadTag.noConfusion heq

end Block1ThirdSplitW
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.Block1CoveredPlus.coveredPlusGB_of_coveredPlusG
#print axioms BorrowCheck.BC.Block1CoveredPlus.coveredPlusGB_of_covered
#print axioms BorrowCheck.BC.Block1ThirdSplit.forall_coveredPlusGB_of_legs'
#print axioms BorrowCheck.BC.Subtype.transOfForallCoveredPlusGB
#print axioms BorrowCheck.BC.Block1ThirdSplitW.third_leg_of_splitW
#print axioms BorrowCheck.BC.Block1ThirdSplitW.blockView_leg_GBW
#print axioms BorrowCheck.BC.Block1ThirdSplitW.Subtype.transOfThirdSplitW
#print axioms BorrowCheck.BC.Block1ThirdSplitW.Subtype.transOfThirdSplitW_of_old
#print axioms BorrowCheck.BC.Block1ThirdSplitW.NonInvariantThirdCoveredW
#print axioms BorrowCheck.BC.Block1ThirdSplitW.HsplitW_of_nonInvariantThirdCoveredW
#print axioms BorrowCheck.BC.Block1ThirdSplitW.nonInvariantThirdCoveredW_of_HsplitW
#print axioms BorrowCheck.BC.Block1ThirdSplitW.asMutBorrowBlk?_cons_eq_none_of_head_none
#print axioms BorrowCheck.BC.Value.headTag_substDecl
#print axioms BorrowCheck.BC.Value.headTag_of_substDecl_eq
#print axioms BorrowCheck.BC.Block1ThirdSplitW.substDecl_mutBorrow_ne_bot
end Audit
