import BorrowCheck.LLBCA.Proofs.Subtyping.WellFormed

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Subtype.narrowLoans
    {Γ : LftCtx} {Λ Λ' : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Λ' v v')
    (hΛ : Λ ⊆ Λ') :
    Subtype Γ Λ v v' := by
  revert Λ
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Λ' v v' _ =>
      ∀ Λ, Λ ⊆ Λ' → Subtype Γ Λ v v')
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intros
    subst_vars
    exact .refl rfl
  case transRule =>
    intro Λ' v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ Λ hΛ
    exact .transRule (ih₀₁ Λ hΛ) (ih₁₂ Λ hΛ)
  case mutBorrow =>
    intros
    subst_vars
    exact .mutBorrow rfl rfl (by assumption) (by assumption)
      (by aesop)
  case deadMutBorrow =>
    intros
    subst_vars
    exact .deadMutBorrow rfl rfl (by assumption)
      (by assumption) (by assumption)
  case shrBorrow =>
    intros
    subst_vars
    exact .shrBorrow rfl rfl (by assumption) (by assumption)
  case deadShrBorrow =>
    intros
    subst_vars
    exact .deadShrBorrow rfl rfl (by assumption) (by assumption)
  case mutLoan =>
    intros
    subst_vars
    exact .mutLoan rfl rfl (by assumption)
      (by assumption) (by assumption)
  case virtualMutLoan =>
    intros
    subst_vars
    exact .virtualMutLoan rfl rfl (by assumption) (by assumption)
      (by aesop) (by assumption) (by assumption)
      (by assumption) (by assumption)
  case fakeMutLoan =>
    intros
    subst_vars
    exact .fakeMutLoan rfl rfl (by assumption) (by aesop)
  case virtualMutLoanDeadLeft =>
    intro Λ' v v' v_inner α₀ α τ_f τs vl
      hv hdead hlen hfirst hlast hsubs htos ih Λ hΛ
    subst v
    exact .virtualMutLoanDeadLeft vl rfl hdead hlen
      hfirst hlast (fun i hi => ih i hi Λ hΛ) htos
  case fakeMutLoanDeadLeft =>
    intros
    subst_vars
    exact .fakeMutLoanDeadLeft rfl (by assumption) (by aesop)
  case shrLoan =>
    intros
    subst_vars
    exact .shrLoan rfl rfl (by assumption) (by aesop)
  case shrLoanDeadLeft =>
    intros
    subst_vars
    exact .shrLoanDeadLeft rfl (by assumption) (by aesop)
  case box =>
    intros
    subst_vars
    exact .box rfl rfl (by aesop)
  case pair =>
    intro Λ' v v' v₁ v₂ v'₁ v'₂ hv hv' hleft hright
      ihleft ihright Λ hΛ
    subst v
    subst v'
    exact .pair rfl rfl
      (ihleft Λ hΛ)
      (ihright (Λ ∪ v'₁.loanSet)
        (Finset.union_subset_union hΛ subset_rfl))
  case bot =>
    intros
    subst_vars
    exact .bot rfl rfl (by aesop) (by assumption) (by assumption)
  case botBotEmpty =>
    intros
    subst_vars
    exact .botBotEmpty rfl rfl (by assumption)
  case botBotSameValue =>
    intros
    subst_vars
    exact .botBotSameValue rfl rfl (by assumption)
      (by assumption) (by assumption)
  case botBotValue =>
    intros
    subst_vars
    exact .botBotValue rfl rfl (by assumption) (by aesop)
      (by assumption) (by assumption)
  case mutBorrowDeadRight =>
    intros
    subst_vars
    exact .mutBorrowDeadRight rfl (by assumption)
      (by assumption) (by assumption) (by assumption)
  case shrBorrowDeadRight =>
    intros
    subst_vars
    exact .shrBorrowDeadRight rfl (by assumption)
      (by assumption) (by assumption)
  case virtualMutLoanRight =>
    intros
    subst_vars
    exact .virtualMutLoanRight rfl rfl (by assumption) (by aesop)
      (by assumption) (by assumption) (by assumption) (by assumption)
  case fakeMutLoanRight =>
    intros
    subst_vars
    exact .fakeMutLoanRight rfl rfl (by aesop)
  case shrLoanRight =>
    intro Λ' v v' v_inner v'_inner ℓ α hv hv' hfresh
      hinner ih Λ hΛ
    subst v
    subst v'
    exact .shrLoanRight rfl rfl
      (fun hmem => hfresh (hΛ hmem))
      (ih (insert ℓ Λ) (Finset.insert_subset_insert ℓ hΛ))
  case lit => intros; trivial
  case pair => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

/-- Generalized transitivity of LLBCα value subtyping. -/
theorem Subtype.trans {Γ : LftCtx} {Λ Λ' : Finset LoanId}
    {v v' v'' : Value}
    (h₀₁ : Subtype Γ Λ v v')
    (h₁₂ : Subtype Γ Λ' v' v'')
    (_hloans : v.loanSet ⊆ Λ)
    (hΛ : Λ ⊆ Λ')
    (_hloans' : v'.loanSet ⊆ Λ') :
    Subtype Γ Λ v v'' :=
  .transRule h₀₁ (h₁₂.narrowLoans hΛ)

end BorrowCheck.LLBCA
