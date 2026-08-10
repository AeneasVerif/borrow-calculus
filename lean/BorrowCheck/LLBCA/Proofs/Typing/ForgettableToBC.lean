import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion

namespace BorrowCheck.LLBCA

theorem Forgettable.toBC {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {track : Option Lifetime}
    {inside : Bool} {v : Value}
    (hforget : Forgettable Δ Γ track inside v) :
    BC.Forgettable Δ.toBC Γ track inside v.toBC := by
  apply Forgettable.rec (t := hforget)
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun track inside v _ =>
      BC.Forgettable Δ.toBC Γ track inside v.toBC)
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
  case tuple => intros; trivial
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
      simp only [Value.toBC]
      exact .lit rfl
  case var =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .var rfl (by assumption)
  case tuple =>
      intros
      subst_vars
      rename_i α inside vs hcomponents ih
      simp only [Value.toBC]
      exact .tuple rfl (fun i hi => by
        simpa only [List.getElem_map] using ih i (by simpa using hi))
  case mutBorrow =>
      intros
      subst_vars
      rename_i α inside current ℓ β₀ β τ_p τ_c
        hto hsub hinner ih
      have ih' : BC.Forgettable Δ.toBC Γ β true τ_c := by
        rw [← hto.toBC_eq]
        exact ih
      simp only [Value.toBC]
      rw [hto.toBC_eq]
      exact .mutBorrow rfl hsub ih'
  case mutBorrowEndable =>
      intros
      subst_vars
      rename_i α inside current ℓ β₀ β τ_p τ_c hto hsub
      simp only [Value.toBC]
      rw [hto.toBC_eq]
      exact .mutBorrowEndable rfl hsub
  case deadMutBorrow =>
      intros
      subst_vars
      simp only [Value.toBC]
      assumption
  case mutLoan =>
      intros
      subst_vars
      simp only [Value.toBC]
      assumption
  case virtualMutLoan =>
      intros
      subst_vars
      simp only [Value.toBC]
      assumption
  case fakeMutLoan =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .mutLoan rfl (by assumption) (by assumption)
  case shrLoan =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .shrLoan rfl (by assumption) (by assumption)
  case shrBorrow =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .shrBorrow rfl
  case deadShrBorrow =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .shrBorrow rfl
  case box =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .box rfl (by assumption)
  case bot =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .bot rfl

theorem Forgettable.of_toBC {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {track : Option Lifetime} {inside : Bool}
    {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed Δ Γ)
    (hto : ToBC v τ)
    (hforget : BC.Forgettable Δ.toBC Γ track inside τ) :
    Forgettable Δ Γ track inside v := by
  exact transportForgettableBackward hwf hto hforget


end BorrowCheck.LLBCA
