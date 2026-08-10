import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
import BorrowCheck.LLBCA.Proofs.Typing.SharedViewPreservation

namespace BorrowCheck.LLBCA

variable {Ξ : TyVarCtx}

theorem subtypedValSequence.subtypeSteps
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {views : List BC.Value}
    (hseq : subtypedValSequence Ξ Γ Λ source views target) :
    SubtypeSteps Ξ Γ source target := by
  induction views generalizing Λ source with
  | nil =>
      simp only [subtypedValSequence] at hseq
      subst target
      exact .refl
  | cons τ views ih =>
      simp only [subtypedValSequence] at hseq
      obtain ⟨next, hsub, hto, hrest⟩ := hseq
      exact .trans (.step hsub) (ih hrest)

theorem subtypedValSequence.sharedLoanUnique
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {views : List BC.Value}
    (hseq : subtypedValSequence Ξ Γ Λ source views target)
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

theorem SubtypeSteps.wellFormed_of_le
    {Γ Δ : BC.LftCtx} {source target : Value}
    (hsteps : SubtypeSteps Ξ Γ source target)
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (hwf : source.WellFormed Ξ Δ) :
    target.WellFormed Ξ Δ := by
  induction hsteps with
  | refl =>
      exact hwf
  | step hsub =>
      exact Value.WellFormed.subtype_of_le hΓΔ hwf hsub
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      exact ih₁₂ (ih₀₁ hwf)

theorem SubtypeSteps.sharedSubtype_of_le
    {Γ Δ Γwf : BC.LftCtx} {source target : Value}
    (hsteps : SubtypeSteps Ξ Γ source target)
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hWfΔ : BC.Ctx.Le Γwf Δ)
    (hwf : source.WellFormed Ξ Γwf)
    {τ : BC.Value}
    (hview : SharedSubtypeVT Ξ Δ source τ) :
    SharedSubtypeVT Ξ Δ target τ := by
  induction hsteps with
  | refl =>
      exact hview
  | step hsub =>
      exact hview.subtype_of_le hΓΔ hΓwf hWfΔ hwf hsub
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      have hview₁ := ih₀₁ hwf hview
      have hwf₁ := h₀₁.wellFormed_of_le hΓwf hwf
      exact ih₁₂ hwf₁ hview₁

end BorrowCheck.LLBCA
