module

public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
public import BorrowCheck.LLBCA.Proofs.Typing.SharedViewPreservation

@[expose] public section

namespace BorrowCheck.LLBCA

theorem subtypedValSequence.subtypeSteps {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {views : List BC.Value}
    (hseq : subtypedValSequence D Δ Γ Λ source views target) :
    SubtypeSteps D Δ Γ source target := by
  induction views generalizing Λ source with
  | nil =>
      simp only [subtypedValSequence] at hseq
      subst target
      exact .refl
  | cons τ views ih =>
      simp only [subtypedValSequence] at hseq
      obtain ⟨next, hsub, hto, hrest⟩ := hseq
      exact .trans (.step hsub) (ih hrest)

theorem subtypedValSequence.sharedLoanUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {views : List BC.Value}
    (hseq : subtypedValSequence D Δ Γ Λ source views target)
    (huniq : source.SharedLoanUnique) :
    target.SharedLoanUnique := by
  induction views generalizing Λ source with
  | nil =>
      simp only [subtypedValSequence] at hseq
      subst target
      exact huniq
  | cons τ views ih =>
      simp only [subtypedValSequence] at hseq
      obtain ⟨next, hsub, hto, hrest⟩ := hseq
      exact ih hrest (hsub.sharedLoanUnique_of_retarget huniq)

private theorem SubtypeSteps.wellFormed_of_le (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {source target : Value}
    (hsteps : SubtypeSteps D Δ Γ source target)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hwf : source.WellFormed D Δ Γ') :
    target.WellFormed D Δ Γ' := by
  induction hsteps with
  | refl =>
      exact hwf
  | step hsub =>
      exact Value.WellFormed.subtype_of_le hD hΓΓ' hwf hsub
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      exact ih₁₂ (ih₀₁ hwf)
theorem SubtypeSteps.sharedSubtype_of_le {Δ : TyVarCtx}
    {Γ Γ' Γwf : BC.LftCtx} {source target : Value}
    (hsteps : SubtypeSteps D Δ Γ source target)
    (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hwf : source.WellFormed D Δ Γwf)
    {τ : BC.Value}
    (hview : SharedSubtypeVT D Δ Γ' source τ) :
    SharedSubtypeVT D Δ Γ' target τ := by
  induction hsteps with
  | refl =>
      exact hview
  | step hsub =>
      exact hview.subtype_of_le hD hΓΓ' hΓwf hWfΓ' hwf hsub
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      have hview₁ := ih₀₁ hwf hview
      have hwf₁ := h₀₁.wellFormed_of_le hD hΓwf hwf
      exact ih₁₂ hwf₁ hview₁
end BorrowCheck.LLBCA

end
