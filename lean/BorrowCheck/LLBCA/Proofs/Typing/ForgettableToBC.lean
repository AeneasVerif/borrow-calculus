import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward

namespace BorrowCheck.LLBCA

theorem Forgettable.toBC
    {Γ : BC.LftCtx} {track : Option Lifetime}
    {inside : Bool} {v : Value}
    (hforget : Forgettable Γ track inside v) :
    BC.Forgettable Γ track inside v.toBC := by
  apply Forgettable.rec (t := hforget)
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun track inside v _ =>
      BC.Forgettable Γ track inside v.toBC)
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case pair => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case mutBorrowDeadRight => intros; trivial
  case shrBorrowDeadRight => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case lit =>
      intros
      subst_vars
      exact .lit rfl
  case pair =>
      intros
      subst_vars
      exact .pair rfl (by assumption) (by assumption)
  case mutBorrow =>
      intros
      subst_vars
      rename_i α inside current ℓ β₀ β τ_p τ_c
        hto hsub hinner ih
      have ih' : BC.Forgettable Γ β true τ_c := by
        rw [← hto.toBC_eq]
        exact ih
      simp only [Value.toBC]
      rw [hto.toBC_eq]
      exact .mutBorrow rfl hsub ih'
  case deadMutBorrow =>
      intros
      subst_vars
      assumption
  case mutLoan =>
      intros
      subst_vars
      assumption
  case virtualMutLoan =>
      intros
      subst_vars
      assumption
  case fakeMutLoan =>
      intros
      subst_vars
      exact .mutLoan rfl (by assumption) (by assumption)
  case shrLoan =>
      intros
      subst_vars
      exact .shrLoan rfl (by assumption) (by assumption)
  case shrBorrow =>
      intros
      subst_vars
      exact .shrBorrow rfl
  case deadShrBorrow =>
      intros
      subst_vars
      exact .shrBorrow rfl
  case box =>
      intros
      subst_vars
      exact .box rfl (by assumption)
  case bot =>
      intros
      subst_vars
      exact .bot rfl

end BorrowCheck.LLBCA
