import BorrowCheck.LLBCA.SharedSubtyping
import BorrowCheck.LLBCA.Proofs.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem sizeOf_lt_botSome {v out : Value} {τ : BC.Value}
    (h : out = .bot (some v) τ) : sizeOf v < sizeOf out := by
  subst out
  simp_wf
  omega

private theorem sizeOf_lt_virtualMutLoan {v out : Value}
    {α_s α : Lifetime} {τ_s τ_f : BC.Value}
    (h : out = .virtualMutLoan α_s α v τ_s τ_f) :
    sizeOf v < sizeOf out := by
  subst out
  simp_wf
  omega

private theorem sizeOf_lt_shrLoan {v out : Value}
    {ℓ : LoanId} {α : Lifetime}
    (h : out = .shrLoan ℓ α v) : sizeOf v < sizeOf out := by
  subst out
  simp_wf
  omega

private theorem sizeOf_lt_rightWrapper {v out : Value}
    (h :
      (∃ τ, out = .bot (some v) τ) ∨
      (∃ α_s α τ_s τ_f,
        out = .virtualMutLoan α_s α v τ_s τ_f) ∨
      (∃ ℓ α, out = .shrLoan ℓ α v)) :
    sizeOf v < sizeOf out := by
  rcases h with ⟨τ, h⟩ | ⟨α_s, α, τ_s, τ_f, h⟩ | ⟨ℓ, α, h⟩
  · exact sizeOf_lt_botSome h
  · exact sizeOf_lt_virtualMutLoan h
  · exact sizeOf_lt_shrLoan h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem SharedSubtypeVT.subtype_structural_aux :
    ∀ fuel : Nat, ∀ {Γ : LftCtx} {Ω : Env}
      {v v' : Value} {τ : BC.Value} {Λ : Finset LoanId},
      sizeOf v' < fuel →
      SharedSubtypeVT Γ Ω v τ →
      Subtype Γ Ω Λ v v' →
      SharedSubtypeVT Γ Ω v' τ := by
  -- SEMANTIC BLOCKER: `Subtype-MutableLoan-Right` evolves the hidden value
  -- only in `Γ.kill α`, while the skip view required for an unrelated target
  -- remains indexed by outer `Γ`.
  sorry
/-
  intro fuel
  induction fuel with
  | zero =>
      intro Γ Ω v v' τ Λ hsize hrel hsub
      omega
  | succ fuel ihFuel =>
      intro Γ Ω v v' τ Λ hsize hrel hsub
      have rightSize {inner out : Value}
          (hinner : sizeOf inner < sizeOf out)
          (hout : sizeOf out < fuel + 1) :
          sizeOf inner < fuel :=
        Nat.lt_of_lt_of_le hinner (Nat.le_of_lt_succ hout)
      have recurseRight {Γ' : LftCtx} {Ω' : Env}
          {source inner out : Value} {τ' : BC.Value}
          {Λ' : Finset LoanId}
          (hrel' : SharedSubtypeVT Γ' Ω' source τ')
          (hsub' : Subtype Γ' Ω' Λ' source inner)
          (hinner : sizeOf inner < sizeOf out)
          (hout : sizeOf out < fuel + 1) :
          SharedSubtypeVT Γ' Ω' inner τ' :=
        ihFuel (rightSize hinner hout) hrel' hsub'
      induction hrel generalizing v' Λ
      case mutBorrowDeadRight hτ hinner hd hc ih =>
        exact .mutBorrowDeadRight hτ (ih hsize hsub) hd hc
      case shrBorrowDeadRight hτ hinner hd hc ih =>
        exact .shrBorrowDeadRight hτ (ih hsize hsub) hd hc
      case lit hv hτ hty =>
        cases hsub
        case refl heq =>
          subst heq
          exact .lit hv hτ hty
        case bot =>
          subst_vars
          exact .botEnter rfl
            (recurseRight (.lit rfl rfl rfl) (by assumption)
              (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutLoanRight =>
          subst_vars
          exact .virtualMutLoanSkip rfl
            (recurseRight (.lit rfl rfl rfl) (by assumption)
              (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case shrLoanRight =>
          subst_vars
          exact .shrLoanLeft rfl
            (recurseRight (.lit rfl rfl rfl) (by assumption)
              (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutBorrow => simp_all
        case shrBorrow => simp_all
        case mutLoan => simp_all
        case virtualMutLoan => simp_all
        case shrLoan => simp_all
        case box => simp_all
        case pair => simp_all
        case botBotEmpty => simp_all
        case botBotSameValue => simp_all
        case botBotValue => simp_all
      case pair hv₀ hτ h₁ h₂ ih₁ ih₂ =>
        have hself := SharedSubtypeVT.pair hv₀ hτ h₁ h₂
        cases hsub
        case refl heq =>
          subst heq
          exact .pair hv₀ hτ h₁ h₂
        case pair hs₁ hs₂ hv' hv'' =>
          have heq := hv'.symm.trans hv₀
          injection heq with heq₁ heq₂
          cases heq₁
          cases heq₂
          exact .pair hv'' hτ
            (ih₁ (by subst_vars; simp at hsize ⊢; omega) hs₁)
            (ih₂ (by subst_vars; simp at hsize ⊢; omega) hs₂)
        case bot =>
          subst_vars
          exact .botEnter rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutLoanRight =>
          subst_vars
          exact .virtualMutLoanSkip rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case shrLoanRight =>
          subst_vars
          exact .shrLoanLeft rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutBorrow => simp_all
        case shrBorrow => simp_all
        case mutLoan => simp_all
        case virtualMutLoan => simp_all
        case shrLoan => simp_all
        case box => simp_all
        case botBotEmpty => simp_all
        case botBotSameValue => simp_all
        case botBotValue => simp_all
      case mutBorrow hv₀ hτ hread hge hcompat hinner ih =>
        have hself :=
          SharedSubtypeVT.mutBorrow hv₀ hτ hread hge hcompat hinner
        cases hsub
        case refl heq =>
          subst heq
          exact .mutBorrow hv₀ hτ hread hge hcompat hinner
        case mutBorrow hloanSub hleSub hp hcur hv' hv'' =>
          have heq := hv'.symm.trans hv₀
          injection heq
          subst_vars
          exact .mutBorrow rfl rfl hread hge
            (BC.Compat.trans hp.toCompat hcompat)
            (ih (by subst_vars; simp at hsize ⊢; omega) hcur)
        case bot =>
          subst_vars
          exact .botEnter rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutLoanRight =>
          subst_vars
          exact .virtualMutLoanSkip rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case shrLoanRight =>
          subst_vars
          exact .shrLoanLeft rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case shrBorrow => simp_all
        case mutLoan => simp_all
        case virtualMutLoan => simp_all
        case shrLoan => simp_all
        case box => simp_all
        case pair => simp_all
        case botBotEmpty => simp_all
        case botBotSameValue => simp_all
        case botBotValue => simp_all
      case shrBorrow hv₀ hτ hread hpe hinner hobs ih =>
        have hself :=
          SharedSubtypeVT.shrBorrow hv₀ hτ hread hpe hinner hobs
        cases hsub
        case refl heq =>
          subst heq
          exact .shrBorrow hv₀ hτ hread hpe hinner hobs
        case shrBorrow hle hs hv' hv'' =>
          have heq := hv'.symm.trans hv₀
          injection heq
          subst_vars
          exact .shrBorrow rfl rfl hread hpe hinner hobs
        case bot =>
          subst_vars
          exact .botEnter rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutLoanRight =>
          subst_vars
          exact .virtualMutLoanSkip rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case shrLoanRight =>
          subst_vars
          exact .shrLoanLeft rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutBorrow => simp_all
        case mutLoan => simp_all
        case virtualMutLoan => simp_all
        case shrLoan => simp_all
        case box => simp_all
        case pair => simp_all
        case botBotEmpty => simp_all
        case botBotSameValue => simp_all
        case botBotValue => simp_all
      case mutLoan hv₀ hτ hobs hshared =>
        cases hsub
        case refl heq =>
          subst heq
          exact .mutLoan hv₀ hτ hobs hshared
        case mutLoan hle heq htarget hfuture hv' hv'' =>
          have hshape := hv'.symm.trans hv₀
          injection hshape
          subst_vars
          have hrev := heq.toSharedSubtypeRev
          exact .mutLoan rfl rfl hobs
            (BC.SharedSubtype.trans
              (hrev.mono (BC.Ctx.Le.kill_self _ _)) hshared)
        case bot hforget hto hp hc hcur hsource htarget =>
          have hrec := recurseRight
            (.mutLoan (hsource.symm.trans hv₀) hτ hobs hshared) hcur
            (by apply sizeOf_lt_rightWrapper; aesop) hsize
          subst_vars
          exact .botEnter rfl hrec
        case mutLoanRight hle hreg hshared' hty hcur hsource htarget =>
          have hrec := recurseRight
            (.mutLoan (hsource.symm.trans hv₀) hτ hobs hshared) hcur
            (by apply sizeOf_lt_rightWrapper; aesop) hsize
          subst_vars
          exact .virtualMutLoanSkip rfl hrec
        case shrLoanRight hfresh hcur hsource htarget =>
          have hrec := recurseRight
            (.mutLoan (hsource.symm.trans hv₀) hτ hobs hshared) hcur
            (by apply sizeOf_lt_rightWrapper; aesop) hsize
          subst_vars
          exact .shrLoanLeft rfl hrec
        case mutBorrow => simp_all
        case shrBorrow => simp_all
        case virtualMutLoan => simp_all
        case shrLoan => simp_all
        case box => simp_all
        case pair => simp_all
        case botBotEmpty => simp_all
        case botBotSameValue => simp_all
        case botBotValue => simp_all
      case virtualMutLoan hv₀ hτ hobs hold =>
        cases hsub
        case refl heq =>
          subst heq
          exact .virtualMutLoan hv₀ hτ hobs hold
        case virtualMutLoan hle heq htarget hshared hfuture hcur hty hv' hv'' =>
          have hshape := hv'.symm.trans hv₀
          injection hshape
          subst_vars
          have hrev := heq.toSharedSubtypeRev
          exact .virtualMutLoan rfl rfl hobs
            (BC.SharedSubtype.trans
              (hrev.mono (BC.Ctx.Le.kill_self _ _)) hold)
        case bot hforget hto hp hc hcur hsource htarget =>
          have hrec := recurseRight
            (.virtualMutLoan (hsource.symm.trans hv₀) hτ hobs hold) hcur
            (by apply sizeOf_lt_rightWrapper; aesop) hsize
          subst_vars
          exact .botEnter rfl hrec
        case mutLoanRight hle hreg hshared hty hcur hsource htarget =>
          have hrec := recurseRight
            (.virtualMutLoan (hsource.symm.trans hv₀) hτ hobs hold) hcur
            (by apply sizeOf_lt_rightWrapper; aesop) hsize
          subst_vars
          exact .virtualMutLoanSkip rfl hrec
        case shrLoanRight hfresh hcur hsource htarget =>
          have hrec := recurseRight
            (.virtualMutLoan (hsource.symm.trans hv₀) hτ hobs hold) hcur
            (by apply sizeOf_lt_rightWrapper; aesop) hsize
          subst_vars
          exact .shrLoanLeft rfl hrec
        case mutBorrow => simp_all
        case shrBorrow => simp_all
        case mutLoan => simp_all
        case shrLoan => simp_all
        case box => simp_all
        case pair => simp_all
        case botBotEmpty => simp_all
        case botBotSameValue => simp_all
        case botBotValue => simp_all
      case virtualMutLoanSkip hv₀ hinner ih =>
        have hself := SharedSubtypeVT.virtualMutLoanSkip hv₀ hinner
        cases hsub
        case refl heq =>
          subst heq
          exact .virtualMutLoanSkip hv₀ hinner
        case virtualMutLoan hle heq htarget hshared hfuture hty hcur hv' hv'' =>
          have hshape := hv'.symm.trans hv₀
          injection hshape
          subst_vars
          exact .virtualMutLoanSkip rfl
            (ih (by subst_vars; simp at hsize ⊢; omega)
              (by assumption))
        case bot =>
          subst_vars
          exact .botEnter rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutLoanRight =>
          subst_vars
          exact .virtualMutLoanSkip rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case shrLoanRight =>
          subst_vars
          exact .shrLoanLeft rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutBorrow => simp_all
        case shrBorrow => simp_all
        case mutLoan => simp_all
        case shrLoan => simp_all
        case box => simp_all
        case pair => simp_all
        case botBotEmpty => simp_all
        case botBotSameValue => simp_all
        case botBotValue => simp_all
      case virtualMutLoanDeadLeft hv₀ hdead hold =>
        cases hsub
        case refl heq =>
          subst heq
          exact .virtualMutLoanDeadLeft hv₀ hdead hold
        case virtualMutLoan hle heq htarget hshared hfuture hcur hty hv' hv'' =>
          have hshape := hv'.symm.trans hv₀
          injection hshape
          subst_vars
          exact .virtualMutLoanDeadLeft rfl hdead
            (BC.SharedSubtype.trans heq.toSharedSubtypeRev hold)
        case bot hforget hto hp hc hcur hsource htarget =>
          have hrec := recurseRight
            (.virtualMutLoanDeadLeft
              (hsource.symm.trans hv₀) hdead hold) hcur
            (by apply sizeOf_lt_rightWrapper; aesop) hsize
          subst_vars
          exact .botEnter rfl hrec
        case mutLoanRight hle hreg hshared hty hcur hsource htarget =>
          have hrec := recurseRight
            (.virtualMutLoanDeadLeft
              (hsource.symm.trans hv₀) hdead hold) hcur
            (by apply sizeOf_lt_rightWrapper; aesop) hsize
          subst_vars
          exact .virtualMutLoanSkip rfl hrec
        case shrLoanRight hfresh hcur hsource htarget =>
          have hrec := recurseRight
            (.virtualMutLoanDeadLeft
              (hsource.symm.trans hv₀) hdead hold) hcur
            (by apply sizeOf_lt_rightWrapper; aesop) hsize
          subst_vars
          exact .shrLoanLeft rfl hrec
        case mutBorrow => simp_all
        case shrBorrow => simp_all
        case mutLoan => simp_all
        case shrLoan => simp_all
        case box => simp_all
        case pair => simp_all
        case botBotEmpty => simp_all
        case botBotSameValue => simp_all
        case botBotValue => simp_all
      case shrLoan hv₀ hτ hobs hinner ih =>
        have hself := SharedSubtypeVT.shrLoan hv₀ hτ hobs hinner
        cases hsub
        case refl heq =>
          subst heq
          exact .shrLoan hv₀ hτ hobs hinner
        case shrLoan hle hcur hv' hv'' =>
          have hshape := hv'.symm.trans hv₀
          injection hshape
          subst_vars
          exact .shrLoan rfl rfl (BC.LftLe.trans hobs hle)
            (ih (by subst_vars; simp at hsize ⊢; omega) hcur)
        case bot =>
          subst_vars
          exact .botEnter rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutLoanRight =>
          subst_vars
          exact .virtualMutLoanSkip rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case shrLoanRight =>
          subst_vars
          exact .shrLoanLeft rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutBorrow => simp_all
        case shrBorrow => simp_all
        case mutLoan => simp_all
        case virtualMutLoan => simp_all
        case box => simp_all
        case pair => simp_all
        case botBotEmpty => simp_all
        case botBotSameValue => simp_all
        case botBotValue => simp_all
      case box hv₀ hτ hinner ih =>
        have hself := SharedSubtypeVT.box hv₀ hτ hinner
        cases hsub
        case refl heq =>
          subst heq
          exact .box hv₀ hτ hinner
        case box hcur hv' hv'' =>
          have hshape := hv'.symm.trans hv₀
          injection hshape
          subst_vars
          exact .box rfl rfl
            (ih (by subst_vars; simp at hsize ⊢; omega) hcur)
        case bot =>
          subst_vars
          exact .botEnter rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutLoanRight =>
          subst_vars
          exact .virtualMutLoanSkip rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case shrLoanRight =>
          subst_vars
          exact .shrLoanLeft rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutBorrow => simp_all
        case shrBorrow => simp_all
        case mutLoan => simp_all
        case virtualMutLoan => simp_all
        case shrLoan => simp_all
        case pair => simp_all
        case botBotEmpty => simp_all
        case botBotSameValue => simp_all
        case botBotValue => simp_all
      case botBot hv₀ hτ hold =>
        cases hsub
        case refl heq =>
          subst heq
          exact .botBot hv₀ hτ hold
        case botBotEmpty hcompat hv' hv'' =>
          have hshape := hv'.symm.trans hv₀
          injection hshape
          subst_vars
          exact .botBot rfl rfl
            (BC.Compat.trans (BC.Compat.symm hcompat) hold)
        case botBotSameValue hcompat hto hc hv' hv'' =>
          have hshape := hv'.symm.trans hv₀
          injection hshape
          subst_vars
          exact .botBot rfl rfl
            (BC.Compat.trans (BC.Compat.symm hcompat) hold)
        case botBotValue hcompat hcur hforget hto hp hc hv' hv'' =>
          have hshape := hv'.symm.trans hv₀
          injection hshape
          subst_vars
          exact .botBot rfl rfl
            (BC.Compat.trans (BC.Compat.symm hcompat) hold)
        case bot hforget hto hp hc hcur hsource htarget =>
          have hrec := recurseRight
            (.botBot (hsource.symm.trans hv₀) hτ hold) hcur
            (by apply sizeOf_lt_rightWrapper; aesop) hsize
          subst_vars
          exact .botEnter rfl hrec
        case mutLoanRight hle hreg hshared hty hcur hsource htarget =>
          have hrec := recurseRight
            (.botBot (hsource.symm.trans hv₀) hτ hold) hcur
            (by apply sizeOf_lt_rightWrapper; aesop) hsize
          subst_vars
          exact .virtualMutLoanSkip rfl hrec
        case shrLoanRight hfresh hcur hsource htarget =>
          have hrec := recurseRight
            (.botBot (hsource.symm.trans hv₀) hτ hold) hcur
            (by apply sizeOf_lt_rightWrapper; aesop) hsize
          subst_vars
          exact .shrLoanLeft rfl hrec
        case mutBorrow => simp_all
        case shrBorrow => simp_all
        case mutLoan => simp_all
        case virtualMutLoan => simp_all
        case shrLoan => simp_all
        case box => simp_all
        case pair => simp_all
      case botEnter hv₀ hinner ih =>
        have hself := SharedSubtypeVT.botEnter hv₀ hinner
        cases hsub
        case refl heq =>
          subst heq
          exact .botEnter hv₀ hinner
        case botBotValue hcompat hforget hcur hto hp hc hv' hv'' =>
          have hshape := hv'.symm.trans hv₀
          injection hshape with hopt _
          injection hopt with hval
          cases hval
          exact .botEnter hv''
            (ih (by subst_vars; simp at hsize ⊢; omega)
              (by assumption))
        case bot =>
          subst_vars
          exact .botEnter rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutLoanRight =>
          subst_vars
          exact .virtualMutLoanSkip rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case shrLoanRight =>
          subst_vars
          exact .shrLoanLeft rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutBorrow => simp_all
        case shrBorrow => simp_all
        case mutLoan => simp_all
        case virtualMutLoan => simp_all
        case shrLoan => simp_all
        case box => simp_all
        case pair => simp_all
        case botBotEmpty => simp_all
        case botBotSameValue hcompat hto hc hv' hv'' =>
          have hshape := hv'.symm.trans hv₀
          injection hshape with hopt hτ
          injection hopt
          subst_vars
          exact .botEnter rfl hinner
      case bot hτ hinner hcompat ih =>
        exact .bot hτ (ih hsize hsub) hcompat
      case mutLoanDeadLeft hv₀ hdead hold =>
        cases hsub
        case refl heq =>
          subst heq
          exact .mutLoanDeadLeft hv₀ hdead hold
        case mutLoan hle heq htarget hfuture hv' hv'' =>
          have hshape := hv'.symm.trans hv₀
          injection hshape
          subst_vars
          exact .mutLoanDeadLeft rfl hdead
            (BC.SharedSubtype.trans heq.toSharedSubtypeRev hold)
        case bot hforget hto hp hc hcur hsource htarget =>
          have hrec := recurseRight
            (.mutLoanDeadLeft (hsource.symm.trans hv₀) hdead hold) hcur
            (by apply sizeOf_lt_rightWrapper; aesop) hsize
          subst_vars
          exact .botEnter rfl hrec
        case mutLoanRight hle hreg hshared hty hcur hsource htarget =>
          have hrec := recurseRight
            (.mutLoanDeadLeft (hsource.symm.trans hv₀) hdead hold) hcur
            (by apply sizeOf_lt_rightWrapper; aesop) hsize
          subst_vars
          exact .virtualMutLoanSkip rfl hrec
        case shrLoanRight hfresh hcur hsource htarget =>
          have hrec := recurseRight
            (.mutLoanDeadLeft (hsource.symm.trans hv₀) hdead hold) hcur
            (by apply sizeOf_lt_rightWrapper; aesop) hsize
          subst_vars
          exact .shrLoanLeft rfl hrec
        case mutBorrow => simp_all
        case shrBorrow => simp_all
        case virtualMutLoan => simp_all
        case shrLoan => simp_all
        case box => simp_all
        case pair => simp_all
        case botBotEmpty => simp_all
        case botBotSameValue => simp_all
        case botBotValue => simp_all
      case shrLoanLeft hv₀ hinner ih =>
        have hself := SharedSubtypeVT.shrLoanLeft hv₀ hinner
        cases hsub
        case refl heq =>
          subst heq
          exact .shrLoanLeft hv₀ hinner
        case shrLoan hle hcur hv' hv'' =>
          have hshape := hv'.symm.trans hv₀
          injection hshape
          subst_vars
          exact .shrLoanLeft rfl
            (ih (by subst_vars; simp at hsize ⊢; omega) hcur)
        case bot =>
          subst_vars
          exact .botEnter rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutLoanRight =>
          subst_vars
          exact .virtualMutLoanSkip rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case shrLoanRight =>
          subst_vars
          exact .shrLoanLeft rfl
            (recurseRight hself (by assumption) (by apply sizeOf_lt_rightWrapper; aesop) hsize)
        case mutBorrow => simp_all
        case shrBorrow => simp_all
        case mutLoan => simp_all
        case virtualMutLoan => simp_all
        case box => simp_all
        case pair => simp_all
        case botBotEmpty => simp_all
        case botBotSameValue => simp_all
        case botBotValue => simp_all
      case mutLoanRight hτ hinner ih =>
        exact .mutLoanRight hτ
          (ih hsize (hsub.mono (BC.Ctx.Le.kill_self _ _)))
      case shrLoanDeadRight hτ hdead hinner ih =>
        exact .shrLoanDeadRight hτ hdead (ih hsize hsub)
-/

theorem SharedSubtypeVT.subtype_structural {Γ : LftCtx} {Ω : Env}
    {v v' : Value} {τ : BC.Value} {Λ : Finset LoanId}
    (hrel : SharedSubtypeVT Γ Ω v τ) (hsub : Subtype Γ Ω Λ v v') :
    SharedSubtypeVT Γ Ω v' τ :=
  SharedSubtypeVT.subtype_structural_aux (sizeOf v' + 1)
    (by omega) hrel hsub

end BorrowCheck.LLBCA
