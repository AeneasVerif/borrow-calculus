import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion

namespace BorrowCheck.LLBCA

/-- Inverting BC's `Forgettable-MutableLoan`: no other BC forgettability rule
    concludes about a BC mutable loan, so the wrapped view is itself forgettable.
    Needed because `ToBc-MutLoan-Hidden` erases the loan wrapper, leaving only
    that view in the BC image. -/
private theorem bcForgettable_mutLoan_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {inside : Bool} {β : Option Lifetime} {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ inside (.mutLoan β τ)) :
    BC.Forgettable D Δ Γ inside τ := by
  cases h with
  | var hv => simp at hv
  | box hv => simp at hv
  | tuple hv => simp at hv
  | lit hv => simp at hv
  | mutBorrow hv => simp at hv
  | mutBorrowEndable hv => simp at hv
  | shrBorrow hv => simp at hv
  | mutLoan hv hinner => injection hv with _ hτ; subst hτ; exact hinner
  | shrLoan hv => simp at hv
  | adt hv => simp at hv
  | cons hv => simp at hv
  | struct hv => simp at hv
  | bot hv => simp at hv

theorem Forgettable.toBC {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {inside : Bool} {v : Value}
    (hforget : Forgettable D Δ Γ inside v) :
    BC.Forgettable D Δ.toBC Γ inside v.toBC := by
  apply Forgettable.rec (t := hforget)
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun inside v _ =>
      BC.Forgettable D Δ.toBC Γ inside v.toBC)
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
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
  case adt => intros; trivial
  case lit =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .lit rfl
  case var =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .var rfl (by assumption) (by assumption)
  case tuple =>
      intros
      subst_vars
      rename_i inside vs hcomponents ih
      simp only [Value.toBC]
      exact .tuple rfl (fun i hi => by
        simpa only [List.getElem_map] using ih i (by simpa using hi))
  case mutBorrow =>
      intros
      subst_vars
      rename_i inside current ℓ β₀ β τ_p τ_c
        hto hsub hinner ih
      have ih' : BC.Forgettable D Δ.toBC Γ true τ_c := by
        rw [← hto.toBC_eq]
        exact ih
      simp only [Value.toBC]
      rw [hto.toBC_eq]
      exact .mutBorrow rfl hsub ih'
  case mutBorrowEndable =>
      intros
      subst_vars
      rename_i inside current ℓ β₀ β τ_p τ_c hto hsub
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
      rename_i inside vis ℓ β₀ β τ_f τ_seq hbc
      cases vis with
      | true =>
          /- ToBc-MutLoan-Visible: the BC image is the latest future view wrapped
             in a BC mutable loan, which is exactly what Forgettable-MutableLoan
             already provides. -/
          simp only [Value.toBC]
          exact hbc
      | false =>
          /- ToBc-MutLoan-Hidden: the loan vanishes from the BC view, so the image
             is the latest future view alone; strip the wrapper by inverting BC's
             Forgettable-MutableLoan. -/
          simp only [Value.toBC]
          exact bcForgettable_mutLoan_inv hbc
  case cyclicMutLoan =>
      intros
      subst_vars
      rename_i inside vis ℓ β τ_f τ_seq hbc
      cases vis with
      | true =>
          /- ToBc-CyclicMutLoan-Visible: the BC image is the latest future view
             wrapped in a BC mutable loan, which is exactly what
             Forgettable-CyclicMutableLoan already provides. -/
          simp only [Value.toBC]
          exact hbc
      | false =>
          /- ToBc-CyclicMutLoan-Hidden: the loan vanishes from the BC view, so
             the image is the latest future view alone; strip the wrapper by
             inverting BC's Forgettable-MutableLoan. -/
          simp only [Value.toBC]
          exact bcForgettable_mutLoan_inv hbc
  case cyclicMutBorrow =>
      intros
      subst_vars
      /- ToBc-CyclicMutBorrow: BC sees a mutable borrow at the *empty* lifetime
         built from the stored types, and `LftCtx.kill Γ ∅ = Γ`, so
         `Forgettable-CyclicMutableBorrow`'s `τ_c ≤ τ_p` premise is exactly
         BC's `Forgettable-MutableBorrow-Endable` premise. -/
      simp only [Value.toBC]
      exact .mutBorrowEndable rfl (by assumption)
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
  case adt =>
      intros
      rename_i inside v T n? m cons αs τs vs
        hv hlenα hlenτ hidx hm hlenvs hclause hfields ih
      subst hv
      subst hidx
      -- the value names its constructor, so it converts to `BC.Value.cons`
      -- exactly when it is seen as a constructor application
      cases hc : cons with
      | true =>
          subst hc
          simp only [Value.toBC]
          exact .cons rfl hlenα hlenτ hm (by simpa using hlenvs) (fun k hk => by
            simpa only [List.getElem_map] using ih k (by simpa using hk))
      | false =>
          subst hc
          -- a folded ADT converts to `BC.Value.adt` and `LLBCα.Forgettable-Adt`
          -- carries the BC judgement for exactly that type
          simp only [Value.toBC]
          exact hclause rfl

theorem Forgettable.of_toBC {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {inside : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ)
    (hto : ToBC v τ)
    (hforget : BC.Forgettable D Δ.toBC Γ inside τ) :
    Forgettable D Δ Γ inside v := by
  exact transportForgettableBackward hD hwf hto hforget


end BorrowCheck.LLBCA
