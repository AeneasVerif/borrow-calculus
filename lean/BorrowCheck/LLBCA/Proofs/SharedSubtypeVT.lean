import BorrowCheck.LLBCA.SharedSubtyping
import BorrowCheck.LLBCA.Proofs.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem SharedSubtypeVT.subtype_structural {Γ : LftCtx} {Ω : Env}
    {v v' : Value} {τ : BC.Value} {Λ : Finset LoanId}
    (hrel : SharedSubtypeVT Γ Ω v τ) (hsub : Subtype Γ Λ v v') :
    SharedSubtypeVT Γ Ω v' τ := by
  induction hrel generalizing v' Λ
  case mutBorrowDeadRight hτ hinner hd hc ih =>
    exact .mutBorrowDeadRight hτ (ih hsub) hd hc
  case shrBorrowDeadRight hτ hinner hd hc ih =>
    exact .shrBorrowDeadRight hτ (ih hsub) hd hc
  case lit hv hτ hty =>
    induction hsub
    case refl heq =>
      exact .lit (heq.symm.trans hv) hτ hty
    case bot =>
      subst_vars
      exact .botEnter rfl (by solve_by_elim)
    case mutLoanRight =>
      subst_vars
      exact .virtualMutLoanSkip rfl (by solve_by_elim)
    case shrLoanRight =>
      subst_vars
      exact .shrLoanLeft rfl (by solve_by_elim)
    case mutBorrow => simp_all
    case shrBorrow => simp_all
    case mutLoan => simp_all
    case virtualMutLoan => simp_all
    case shrLoan => simp_all
    case box => simp_all
    case pair => simp_all
    case botBotEmpty => simp_all
    case botBotValue => simp_all
  case pair hv₀ hτ h₁ h₂ ih₁ ih₂ =>
    induction hsub
    case refl heq =>
      exact .pair (heq.symm.trans hv₀) hτ h₁ h₂
    case pair hv' hv'' hs₁ hs₂ _ _ =>
      have heq := hv'.symm.trans hv₀
      injection heq with heq₁ heq₂
      cases heq₁
      cases heq₂
      exact .pair hv'' hτ (ih₁ hs₁) (ih₂ hs₂)
    case bot =>
      subst_vars
      exact .botEnter rfl (by solve_by_elim)
    case mutLoanRight =>
      subst_vars
      exact .virtualMutLoanSkip rfl (by solve_by_elim)
    case shrLoanRight =>
      subst_vars
      exact .shrLoanLeft rfl (by solve_by_elim)
    case mutBorrow => simp_all
    case shrBorrow => simp_all
    case mutLoan => simp_all
    case virtualMutLoan => simp_all
    case shrLoan => simp_all
    case box => simp_all
    case botBotEmpty => simp_all
    case botBotValue => simp_all
  case mutBorrow hv₀ hτ hread hge hcompat hinner ih =>
    induction hsub
    case refl heq =>
      exact .mutBorrow (heq.symm.trans hv₀) hτ hread hge hcompat hinner
    case mutBorrow hv' hv'' _ hp hcur _ =>
      have heq := hv'.symm.trans hv₀
      injection heq
      subst_vars
      exact .mutBorrow rfl rfl hread hge
        (BC.Compat.trans hp.toCompat hcompat) (ih hcur)
    case bot =>
      subst_vars
      exact .botEnter rfl (by solve_by_elim)
    case mutLoanRight =>
      subst_vars
      exact .virtualMutLoanSkip rfl (by solve_by_elim)
    case shrLoanRight =>
      subst_vars
      exact .shrLoanLeft rfl (by solve_by_elim)
    case shrBorrow => simp_all
    case mutLoan => simp_all
    case virtualMutLoan => simp_all
    case shrLoan => simp_all
    case box => simp_all
    case pair => simp_all
    case botBotEmpty => simp_all
    case botBotValue => simp_all
  case shrBorrow hv₀ hτ hread hpe hinner hobs ih =>
    induction hsub
    case refl heq =>
      exact .shrBorrow (heq.symm.trans hv₀) hτ hread hpe hinner hobs
    case shrBorrow hv' hv'' _ _ =>
      have heq := hv'.symm.trans hv₀
      injection heq
      subst_vars
      exact .shrBorrow rfl rfl hread hpe hinner hobs
    case bot =>
      subst_vars
      exact .botEnter rfl (by solve_by_elim)
    case mutLoanRight =>
      subst_vars
      exact .virtualMutLoanSkip rfl (by solve_by_elim)
    case shrLoanRight =>
      subst_vars
      exact .shrLoanLeft rfl (by solve_by_elim)
    case mutBorrow => simp_all
    case mutLoan => simp_all
    case virtualMutLoan => simp_all
    case shrLoan => simp_all
    case box => simp_all
    case pair => simp_all
    case botBotEmpty => simp_all
    case botBotValue => simp_all
  case mutLoan hv₀ hτ hobs hshared =>
    induction hsub
    case refl heq =>
      exact .mutLoan (heq.symm.trans hv₀) hτ hobs hshared
    case mutLoan hv' hv'' _ heq _ _ =>
      have hshape := hv'.symm.trans hv₀
      injection hshape
      subst_vars
      have hrev := heq.toSharedSubtypeRev
      exact .mutLoan rfl rfl hobs
        (BC.SharedSubtype.trans
          (hrev.mono (BC.Ctx.Le.kill_self _ _)) hshared)
    case bot =>
      subst_vars
      exact .botEnter rfl (by solve_by_elim)
    case mutLoanRight =>
      subst_vars
      exact .virtualMutLoanSkip rfl (by solve_by_elim)
    case shrLoanRight =>
      subst_vars
      exact .shrLoanLeft rfl (by solve_by_elim)
    case mutBorrow => simp_all
    case shrBorrow => simp_all
    case virtualMutLoan => simp_all
    case shrLoan => simp_all
    case box => simp_all
    case pair => simp_all
    case botBotEmpty => simp_all
    case botBotValue => simp_all
  case virtualMutLoan hv₀ hτ hobs hold =>
    induction hsub
    case refl heq =>
      exact .virtualMutLoan (heq.symm.trans hv₀) hτ hobs hold
    case virtualMutLoan hv' hv'' _ heq _ _ _ _ _ _ =>
      have hshape := hv'.symm.trans hv₀
      injection hshape
      subst_vars
      have hrev := heq.toSharedSubtypeRev
      exact .virtualMutLoan rfl rfl hobs
        (BC.SharedSubtype.trans
          (hrev.mono (BC.Ctx.Le.kill_self _ _)) hold)
    case bot =>
      subst_vars
      exact .botEnter rfl (by solve_by_elim)
    case mutLoanRight =>
      subst_vars
      exact .virtualMutLoanSkip rfl (by solve_by_elim)
    case shrLoanRight =>
      subst_vars
      exact .shrLoanLeft rfl (by solve_by_elim)
    case mutBorrow => simp_all
    case shrBorrow => simp_all
    case mutLoan => simp_all
    case shrLoan => simp_all
    case box => simp_all
    case pair => simp_all
    case botBotEmpty => simp_all
    case botBotValue => simp_all
  case virtualMutLoanSkip hv₀ hinner ih =>
    induction hsub
    case refl heq =>
      exact .virtualMutLoanSkip (heq.symm.trans hv₀) hinner
    case virtualMutLoan hv' hv'' _ _ _ _ _ hcur _ _ =>
      have hshape := hv'.symm.trans hv₀
      injection hshape
      subst_vars
      exact .virtualMutLoanSkip rfl (ih hcur)
    case bot =>
      subst_vars
      exact .botEnter rfl (by solve_by_elim)
    case mutLoanRight =>
      subst_vars
      exact .virtualMutLoanSkip rfl (by solve_by_elim)
    case shrLoanRight =>
      subst_vars
      exact .shrLoanLeft rfl (by solve_by_elim)
    case mutBorrow => simp_all
    case shrBorrow => simp_all
    case mutLoan => simp_all
    case shrLoan => simp_all
    case box => simp_all
    case pair => simp_all
    case botBotEmpty => simp_all
    case botBotValue => simp_all
  case virtualMutLoanDeadLeft hv₀ hdead hold =>
    induction hsub
    case refl heq =>
      exact .virtualMutLoanDeadLeft (heq.symm.trans hv₀) hdead hold
    case virtualMutLoan hv' hv'' _ heq _ _ _ _ _ _ =>
      have hshape := hv'.symm.trans hv₀
      injection hshape
      subst_vars
      exact .virtualMutLoanDeadLeft rfl hdead
        (BC.SharedSubtype.trans heq.toSharedSubtypeRev hold)
    case bot =>
      subst_vars
      exact .botEnter rfl (by solve_by_elim)
    case mutLoanRight =>
      subst_vars
      exact .virtualMutLoanSkip rfl (by solve_by_elim)
    case shrLoanRight =>
      subst_vars
      exact .shrLoanLeft rfl (by solve_by_elim)
    case mutBorrow => simp_all
    case shrBorrow => simp_all
    case mutLoan => simp_all
    case shrLoan => simp_all
    case box => simp_all
    case pair => simp_all
    case botBotEmpty => simp_all
    case botBotValue => simp_all
  case shrLoan hv₀ hτ hobs hinner ih =>
    induction hsub
    case refl heq =>
      exact .shrLoan (heq.symm.trans hv₀) hτ hobs hinner
    case shrLoan hv' hv'' hle hcur _ =>
      have hshape := hv'.symm.trans hv₀
      injection hshape
      subst_vars
      exact .shrLoan rfl rfl (BC.LftLe.trans hobs hle) (ih hcur)
    case bot =>
      subst_vars
      exact .botEnter rfl (by solve_by_elim)
    case mutLoanRight =>
      subst_vars
      exact .virtualMutLoanSkip rfl (by solve_by_elim)
    case shrLoanRight =>
      subst_vars
      exact .shrLoanLeft rfl (by solve_by_elim)
    case mutBorrow => simp_all
    case shrBorrow => simp_all
    case mutLoan => simp_all
    case virtualMutLoan => simp_all
    case box => simp_all
    case pair => simp_all
    case botBotEmpty => simp_all
    case botBotValue => simp_all
  case box hv₀ hτ hinner ih =>
    induction hsub
    case refl heq =>
      exact .box (heq.symm.trans hv₀) hτ hinner
    case box hv' hv'' hcur _ =>
      have hshape := hv'.symm.trans hv₀
      injection hshape
      subst_vars
      exact .box rfl rfl (ih hcur)
    case bot =>
      subst_vars
      exact .botEnter rfl (by solve_by_elim)
    case mutLoanRight =>
      subst_vars
      exact .virtualMutLoanSkip rfl (by solve_by_elim)
    case shrLoanRight =>
      subst_vars
      exact .shrLoanLeft rfl (by solve_by_elim)
    case mutBorrow => simp_all
    case shrBorrow => simp_all
    case mutLoan => simp_all
    case virtualMutLoan => simp_all
    case shrLoan => simp_all
    case pair => simp_all
    case botBotEmpty => simp_all
    case botBotValue => simp_all
  case botBot hv₀ hτ hold =>
    induction hsub
    case refl heq =>
      exact .botBot (heq.symm.trans hv₀) hτ hold
    case botBotEmpty hv' hv'' hcompat =>
      have hshape := hv'.symm.trans hv₀
      injection hshape
      subst_vars
      exact .botBot rfl rfl
        (BC.Compat.trans (BC.Compat.symm hcompat) hold)
    case botBotValue hv' hv'' hcompat _ _ _ _ _ =>
      have hshape := hv'.symm.trans hv₀
      injection hshape
      subst_vars
      exact .botBot rfl rfl
        (BC.Compat.trans (BC.Compat.symm hcompat) hold)
    case bot =>
      subst_vars
      exact .botEnter rfl (by solve_by_elim)
    case mutLoanRight =>
      subst_vars
      exact .virtualMutLoanSkip rfl (by solve_by_elim)
    case shrLoanRight =>
      subst_vars
      exact .shrLoanLeft rfl (by solve_by_elim)
    case mutBorrow => simp_all
    case shrBorrow => simp_all
    case mutLoan => simp_all
    case virtualMutLoan => simp_all
    case shrLoan => simp_all
    case box => simp_all
    case pair => simp_all
  case botEnter hv₀ hinner ih =>
    induction hsub
    case refl heq =>
      exact .botEnter (heq.symm.trans hv₀) hinner
    case botBotValue hv' hv'' _ hcur _ _ _ _ =>
      have hshape := hv'.symm.trans hv₀
      injection hshape with hopt _
      injection hopt with hval
      cases hval
      exact .botEnter hv'' (ih hcur)
    case bot =>
      subst_vars
      exact .botEnter rfl (by solve_by_elim)
    case mutLoanRight =>
      subst_vars
      exact .virtualMutLoanSkip rfl (by solve_by_elim)
    case shrLoanRight =>
      subst_vars
      exact .shrLoanLeft rfl (by solve_by_elim)
    case mutBorrow => simp_all
    case shrBorrow => simp_all
    case mutLoan => simp_all
    case virtualMutLoan => simp_all
    case shrLoan => simp_all
    case box => simp_all
    case pair => simp_all
    case botBotEmpty => simp_all
  case bot hτ hinner hcompat ih =>
    exact .bot hτ (ih hsub) hcompat
  case mutLoanDeadLeft hv₀ hdead hold =>
    induction hsub
    case refl heq =>
      exact .mutLoanDeadLeft (heq.symm.trans hv₀) hdead hold
    case mutLoan hv' hv'' _ heq _ _ =>
      have hshape := hv'.symm.trans hv₀
      injection hshape
      subst_vars
      exact .mutLoanDeadLeft rfl hdead
        (BC.SharedSubtype.trans heq.toSharedSubtypeRev hold)
    case bot =>
      subst_vars
      exact .botEnter rfl (by solve_by_elim)
    case mutLoanRight =>
      subst_vars
      exact .virtualMutLoanSkip rfl (by solve_by_elim)
    case shrLoanRight =>
      subst_vars
      exact .shrLoanLeft rfl (by solve_by_elim)
    case mutBorrow => simp_all
    case shrBorrow => simp_all
    case virtualMutLoan => simp_all
    case shrLoan => simp_all
    case box => simp_all
    case pair => simp_all
    case botBotEmpty => simp_all
    case botBotValue => simp_all
  case shrLoanLeft hv₀ hinner ih =>
    induction hsub
    case refl heq =>
      exact .shrLoanLeft (heq.symm.trans hv₀) hinner
    case shrLoan hv' hv'' _ hcur _ =>
      have hshape := hv'.symm.trans hv₀
      injection hshape
      subst_vars
      exact .shrLoanLeft rfl (ih hcur)
    case bot =>
      subst_vars
      exact .botEnter rfl (by solve_by_elim)
    case mutLoanRight =>
      subst_vars
      exact .virtualMutLoanSkip rfl (by solve_by_elim)
    case shrLoanRight =>
      subst_vars
      exact .shrLoanLeft rfl (by solve_by_elim)
    case mutBorrow => simp_all
    case shrBorrow => simp_all
    case mutLoan => simp_all
    case virtualMutLoan => simp_all
    case box => simp_all
    case pair => simp_all
    case botBotEmpty => simp_all
    case botBotValue => simp_all
  case mutLoanRight hτ hinner ih =>
    exact .mutLoanRight hτ
      (ih (hsub.mono (BC.Ctx.Le.kill_self _ _)))
  case shrLoanDeadRight hτ hdead hinner ih =>
    exact .shrLoanDeadRight hτ hdead (ih hsub)

end BorrowCheck.LLBCA
