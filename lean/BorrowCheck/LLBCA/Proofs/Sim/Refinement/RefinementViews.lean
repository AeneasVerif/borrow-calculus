module

public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem CompatType.borrow_views {D : BC.DeclCtx}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ τ' σ : BC.Value}
    {α : Option Lifetime}
    (hcurrent : BC.Compat D τ' τ)
    (h : CompatType D (.shrBorrow ℓ α₀ τ₀ α τ) σ) :
    CompatType D (.shrBorrow ℓ α₀ τ'₀ α τ') σ := by
  simp only [CompatType, Value.toBC] at h ⊢
  exact BC.Compat.trans (.shrBorrow rfl rfl hcurrent) h

private theorem SharedSubtypeVT.borrow_views_aux
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {σ : BC.Value}
    (hD : D.WellFormed) (h : SharedSubtypeVT D Δ Γ v σ) :
    ∀ {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ τ' : BC.Value}
      {α : Option Lifetime},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      τ'₀.WellFormed D Δ.toBC →
      BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀ →
      BC.Compat D τ' τ →
      SharedSubtypeVT D Δ Γ (.shrBorrow ℓ α₀ τ'₀ α τ') σ := by
  induction h with
  | shrBorrow hv hσ hge hs =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [hv] at heq
      cases heq
      exact .shrBorrow rfl hσ hge (BC.SharedSubtype.trans hD hwf hsub hs)
  | @mutLoanRight Γ v σ β σ' hσ h ih =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      have hsub' : BC.SharedSubtype D Δ.toBC (Γ.kill β) τ'₀ τ₀ := by
        rw [LftCtx.toLftCtx_kill]
        exact hsub.kill_mono β
      exact .mutLoanRight hσ (ih heq hwf hsub' hcurrent)
  | shrLoanRight hσ h ih =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      exact .shrLoanRight hσ (ih heq hwf hsub hcurrent)
  | resLoanDeadRight hσ hd hpc hcf h ih =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      exact .resLoanDeadRight hσ hd hpc hcf (ih heq hwf hsub hcurrent)
  | resBorrowRight hσ h ih =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      exact .resBorrowRight hσ (ih heq hwf hsub hcurrent)
  | bot hσ hc =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [heq] at hc
      exact .bot hσ (hc.borrow_views hcurrent)
  | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrow hv | deadShrBorrow hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | fakeMutLoan hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | box hv | botBot hv | botEnter hv | adt hv | adtExists hv | cons hv | shrLoanLeft hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | fnPtr hv =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [hv] at heq
      cases heq
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [hv] at heq
      cases heq

/-- Decreasing a shared borrow's initial view preserves every old shared
    typing, including derivations that enter killed lifetime contexts. -/
theorem SharedSubtypeVT.initial_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ'₀ τ σ : BC.Value} {α : Option Lifetime}
    (hD : D.WellFormed) (hwf : τ'₀.WellFormed D Δ.toBC)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (h : SharedSubtypeVT D Δ Γ (.shrBorrow ℓ α₀ τ₀ α τ) σ) :
    SharedSubtypeVT D Δ Γ (.shrBorrow ℓ α₀ τ'₀ α τ) σ :=
  h.borrow_views_aux hD rfl hwf hsub (.refl rfl)

/-- Current-view refinement leaves the initial view available to shared typing;
    compatibility-only typing rules transport through the refined BC image. -/
theorem SharedSubtypeVT.current_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' σ : BC.Value} {α : Option Lifetime}
    (hD : D.WellFormed) (hwf₀ : τ₀.WellFormed D Δ.toBC)
    (hwf' : τ'.WellFormed D Δ.toBC)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ' τ)
    (h : SharedSubtypeVT D Δ Γ (.shrBorrow ℓ α₀ τ₀ α τ) σ) :
    SharedSubtypeVT D Δ Γ (.shrBorrow ℓ α₀ τ₀ α τ') σ :=
  h.borrow_views_aux hD rfl hwf₀ (.refl rfl) (hsub.toCompat hD hwf')

end BorrowCheck.LLBCA

end
