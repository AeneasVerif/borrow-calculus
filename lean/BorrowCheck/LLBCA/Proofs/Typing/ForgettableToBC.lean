import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion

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
      have ih' : BC.Forgettable Γ β true τ_c := by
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

theorem Forgettable.of_toBC
    {Γ : BC.LftCtx} {track : Option Lifetime} {inside : Bool}
    {v : Value} {τ : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hal : Value.AllLive Γ v)
    (hwf : v.WellFormed Γ)
    (hto : ToBC v τ)
    (hforget : BC.Forgettable Γ track inside τ) :
    Forgettable Γ track inside v := by
  have key : ∀ n, ∀ {track : Option Lifetime}
      {inside : Bool} {v : Value} {τ : BC.Value},
      Value.AllLive Γ v → v.WellFormed Γ → ToBC v τ →
      BC.Forgettable Γ track inside τ → sizeOf τ < n →
      Forgettable Γ track inside v := by
    intro n
    induction n with
    | zero =>
        intro track inside v τ hal hwf hto hforget hsize
        omega
    | succ n ih =>
        intro track inside v τ hal hwf hto hforget hsize
        cases hforget with
        | box hτ hinner =>
            subst hτ
            obtain ⟨v_inner, rfl, hto_inner⟩ :=
              toBC_box_inv hto
            exact .box rfl
              (ih hal hwf hto_inner hinner
                (by simp_all; omega))
        | tuple hτ hcomponents =>
            rename_i τs
            subst hτ
            obtain ⟨vs, rfl, hlen, htos⟩ :=
              toBC_tuple_inv hto
            exact .tuple rfl (fun i hi => by
              have hiTarget : i < τs.length := by omega
              apply ih
                (Values.AllValidLifetimes.get hal i hi)
                (Values.WellFormed.get hwf i hi)
                (htos i hi hiTarget)
                (hcomponents i hiTarget)
              have hcomponent :=
                BC.Value.getElem_size_lt τs i hiTarget
              omega)
        | lit hτ =>
            subst hτ
            cases hto with
            | lit hv _ =>
                exact .lit hv
            | _ => simp_all
        | mutBorrow hτ hsub hinner =>
            subst hτ
            rcases toBC_mutBorrow_inv hto with
              ⟨ℓ, α₀, v_cur, rfl, hto_cur⟩ |
              ⟨v_inner, rfl⟩
            · exact .mutBorrow rfl hto_cur hsub
                (ih hal.2.2.2 hwf.2.2 hto_cur hinner
                  (by simp_all; omega))
            · exact .deadMutBorrow rfl
                (.mutBorrow rfl hsub hinner)
        | mutBorrowEndable hτ hsub =>
            subst hτ
            rcases toBC_mutBorrow_inv hto with
              ⟨ℓ, α₀, v_cur, rfl, hto_cur⟩ |
              ⟨v_inner, rfl⟩
            · exact .mutBorrowEndable rfl hto_cur hsub
            · exact .deadMutBorrow rfl
                (.mutBorrowEndable rfl hsub)
        | shrBorrow hτ =>
            subst hτ
            rcases toBC_shrBorrow_inv hto with
              ⟨ℓ, P, α₀, τ₀, rfl⟩ |
              ⟨v_inner, rfl⟩
            · exact .shrBorrow rfl
            · exact .deadShrBorrow rfl
        | mutLoan hτ hinner hallow =>
            subst hτ
            rcases toBC_mutLoan_inv hto with
              ⟨ℓ, α₀, α, τ_f, τs, rfl, rfl, hlatest⟩ |
              ⟨α₀, α, v_inner, τ_f, τs,
                rfl, rfl, hlatest⟩ |
              ⟨v_inner, rfl, hto_inner⟩
            · subst hlatest
              exact .mutLoan rfl
                (.mutLoan rfl hinner hallow)
            · subst hlatest
              cases inside with
              | false =>
                  rcases hallow with hfalse | hdead
                  · simp at hfalse
                  · exact
                      (hΓ.not_live_of_dead hdead hal.2.1).elim
              | true =>
                  exact .virtualMutLoan rfl
                    (.mutLoan rfl hinner hallow)
                    hwf.2.2.2.2.retrack
            · exact .fakeMutLoan rfl hallow
                (ih hal.2 hwf hto_inner hinner
                  (by simp_all; omega))
        | shrLoan hτ hinner hallow =>
            subst hτ
            obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ :=
              toBC_shrLoan_inv hto
            exact .shrLoan rfl hallow
              (ih hal.2 hwf hto_inner hinner
                (by simp_all; omega))
        | bot hτ =>
            subst hτ
            cases hto with
            | bot hv _ =>
                exact .bot hv
            | lit _ hty =>
                simp [BC.Literal.Val.toType] at hty
            | tuple _ hty _ _ =>
                simp at hty
            | mutLoan _ hty =>
                simp at hty
            | mutBorrow _ _ hty =>
                simp at hty
            | deadMutBorrow _ hty =>
                simp at hty
            | virtualMutLoan _ hty =>
                simp at hty
            | fakeMutLoan _ _ hty =>
                simp at hty
            | shrLoan _ _ hty =>
                simp at hty
            | shrBorrow _ hty =>
                simp at hty
            | deadShrBorrow _ hty =>
                simp at hty
            | box _ _ hty =>
                simp at hty
  exact key (sizeOf τ + 1) hal hwf hto hforget
    (Nat.lt_succ_self _)


end BorrowCheck.LLBCA
