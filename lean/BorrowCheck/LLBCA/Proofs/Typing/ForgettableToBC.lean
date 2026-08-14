import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion

namespace BorrowCheck.LLBCA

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
  case adt =>
      intros
      rename_i inside v T n? cons C αs βs τs τs' vs
        hv hforget hCinside hfields ih
      subst hv
      match hn : n?, hc : cons with
      | some n, true =>
          subst hn; subst hc
          simp only [Value.toBC]
          exact .cons rfl hforget (fun k hk => by
            simpa only [List.getElem_map] using ih k (by simpa using hk))
      | some n, false
      | none, _ =>
          -- BLOCKER (genuine, with counterexample).
          --
          -- `LLBCα.Forgettable-Adt` (doc/Proofs/llbca.typ:1149) only requires the
          -- *field values* to be forgettable, while `BC.Forgettable-Adt`
          -- (doc/BC/06-subtyping.typ:555) requires the *type arguments* listed in
          -- the forget clause `C` to be forgettable.  Going from the former to
          -- the latter needs the declaration-level guarantee that the clause is
          -- consistent with the constructors' field types (`TypeDecl.WfForgettable`),
          -- i.e. a `ᴰ.WellFormed` hypothesis plus a substitution lemma for
          -- `TypeDecl.fieldTypes` — neither is available at this signature.
          --
          -- Counterexample without it: take `ᴰ` declaring `T⟨X⟩` with
          -- `forget = some (false, C)` where `C.vars = [some false]`, and a value
          -- `Adt T ∅ false [] [] [] [&'a mut u32] []` with no field at all.  The
          -- LLBCα premise "all fields forgettable" is vacuous, but
          -- `BC.Forgettable-Adt` demands `&'a mut u32` be forgettable, which fails
          -- for a live `'a`.
          sorry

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
