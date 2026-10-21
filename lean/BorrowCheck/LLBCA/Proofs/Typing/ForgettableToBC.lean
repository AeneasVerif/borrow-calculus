module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Mixed inversion of `ForgettableMixed-MutableLoan`. -/
private theorem mixedForgettable_mutLoan_inv {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset Lifetime} {ε : Polarity} {Α : BC.LftSet} {inside : Bool}
    {β : Option BC.LftVar} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G ε Α inside (.mutLoan β τ)) :
    ForgettableMixed D Δ Γ G ε Α inside τ := by
  cases h with
  | mutLoan hv hinner => injection hv with _ hτ; subst hτ; exact hinner
  | _ => simp only [reduceCtorEq] at *

/-- For a consistent source, annotated forgettability implies the mixed (`⊢_ghost`)
    forgettability of the BC image. A hidden mutable view exposes the forgettable future payload.
    The WF ambient index is independent
    of the forgettability index, as visible shared-loan descent requires. -/
theorem ForgettablePol.toBC {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {ε : Polarity} {Α Αwf : BC.LftSet}
    {inside allowDead : Bool} {v : Value}
    (hforget : ForgettablePol D Δ Γ ε Α inside v)
    (hwf : v.WellFormed D Δ Γ Αwf allowDead) :
    ForgettableGhostPol D Δ Γ ε Α inside v.toBC := by
  revert Αwf allowDead
  apply ForgettablePol.rec (t := hforget)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ ε Α inside v _ =>
      ∀ (Αwf : BC.LftSet) (allowDead : Bool), v.WellFormed D Δ Γ Αwf allowDead →
        ForgettableGhostPol D Δ Γ ε Α inside v.toBC)
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
  case fnPtr =>
      intro Γ ε Α inside v f τs τ_fn τ_fn_0 hv Αwf allowDead hwf
      subst hv
      obtain ⟨n, C, τs', τ', hτ⟩ := hwf.fnPtr_shape
      simp only [Value.toBC]
      exact .fnPtr hτ
  case ifThenElse =>
      intro Γ ε Α inside source v s b τ_i_0 τ he hf hτ ih Αwf allowDead hwf
      subst source
      have hv := ih Αwf allowDead hwf.1
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
          exact .ifThenElse rfl hτ hv
      | true =>
          simp only [Value.toBC, ↓reduceIte]
          exact .ifThenElse rfl hv hτ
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
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case activatedResLoanLeft => intros; trivial
  case activatedResBorrowLeft => intros; trivial
  case activatedResLoanRight => intros; trivial
  case activatedResBorrowRight => intros; trivial
  case lit =>
      intro Γ ε Α inside source q lv he Αwf allowDead hwf
      subst source
      cases q with
      | none =>
          simp only [Value.toBC]
          exact .lit rfl
      | some tag =>
          obtain ⟨s, vis⟩ := tag
          cases vis with
          | false =>
              simp only [Value.toBC]
              exact .lit rfl
          | true =>
              simp only [Value.toBC]
              exact .symbolic rfl
  case var =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .var rfl (by assumption)
  case tuple =>
      intros
      subst_vars
      rename_i inside vs hcomponents ih Αwf allowDead hwf
      simp only [Value.toBC]
      exact .tuple rfl (fun i hi => by
        simpa only [List.getElem_map] using
          ih i (by simpa using hi) _ _ (Values.WellFormed.get hwf i (by simpa using hi)))
  case mutBorrow =>
      intros
      subst_vars
      rename_i inside current ℓ β₀ β τ_p hsub hinner ih Αwf allowDead hwf
      simp only [Value.toBC]
      exact .mutBorrow rfl hsub (ih _ _ hwf.2.2.2.1)
  case deadMutBorrow =>
      intros
      subst_vars
      simp only [Value.toBC]
      assumption
  case mutLoan =>
      intros
      subst_vars
      rename_i inside vis ℓ β₀ β τ_f τ_seq hbc Αwf allowDead hwf
      cases vis with
      | true =>
          /- `toBC`'s visible-ML case: the BC image is the latest future view wrapped
             in a BC mutable loan, which is exactly what Forgettable-MutableLoan
             already provides. -/
          simp only [Value.toBC]
          exact hbc
      | false =>
          /- `toBC`'s hidden-ML case: the loan vanishes from the BC view, so the image
             is the latest future view alone; strip the wrapper by inverting BC's
             Forgettable-MutableLoan. -/
          simp only [Value.toBC]
          exact mixedForgettable_mutLoan_inv hbc
  case cyclicMutLoan =>
      intros
      subst_vars
      rename_i inside vis ℓ _ β τ_f τ_seq hbc Αwf allowDead hwf
      cases vis with
      | true =>
          /- `toBC`'s visible-CML case: the BC image is the latest future view
             wrapped in a BC mutable loan, which is exactly what
             Forgettable-CyclicMutableLoan already provides. -/
          simp only [Value.toBC]
          exact hbc
      | false =>
          /- `toBC`'s hidden-CML case: the loan vanishes from the BC view, so
             the image is the latest future view alone; strip the wrapper by
             inverting BC's Forgettable-MutableLoan. -/
          simp only [Value.toBC]
          exact mixedForgettable_mutLoan_inv hbc
  case cyclicMutBorrow =>
      intros
      subst_vars
      rename_i hsub hforget Αwf allowDead hwf
      /- `toBC`'s CMB case: BC sees a mutable borrow at the borrow's own
         (dead) lifetime over the stored types, so `Forgettable-MutableBorrow`
         applies directly: its give-back premise is checked in `Γ.kill β`, which
         is weaker than the `τ_c ≤ τ_p` that `Forgettable-CyclicMutableBorrow`
         supplies in `Γ`, and its recursive premise is the cyclic rule's own
         `Forgettable τ_c`. -/
      simp only [Value.toBC]
      exact .mutBorrow rfl (hsub.transport_pol (BC.Ctx.Le.kill_self _ _)
        (KillSubPol.of_killSub (KillSub.of_le_sub (BC.Ctx.Le.kill_self _ _) subset_rfl)) (AlphaRetargetIn.refl _ _) (Polarity.TransRel.refl _ _))
        hforget.change_alpha_inside
  case virtualMutLoan =>
      intros
      subst_vars
      simp only [Value.toBC]
      assumption
  case fakeMutLoan =>
      intros
      subst_vars
      rename_i hv hinner ih Αwf allowDead hwf
      simp only [Value.toBC]
      exact .mutLoan rfl (ih _ _ hwf) hv
  case shrLoan =>
      intros
      subst_vars
      rename_i vis ℓ β hguard hinner ih Αwf allowDead hwf
      cases vis with
      | true =>
          /- `toBC`'s visible-SL case: BC sees the loan, so `Forgettable-SharedLoan`
             applies and its side condition is exactly the one the LLBCα rule
             supplies at `vis = true`. -/
          simp only [Value.toBC]
          exact .shrLoan rfl (ih _ _ hwf.2) (hguard rfl)
      | false =>
          /- `toBC`'s hidden-SL case: the loan vanishes from the BC view, so
             forgetting the value is forgetting its payload. -/
          simp only [Value.toBC]
          exact ih _ _ hwf.2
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
  case resLoan =>
      intro Γ ε Α inside v current res vis ℓ α₀ β₀ α β p f ts hv ht hf hfuture ih Αwf allowDead hwf
      subst v
      cases res with
      | true =>
          simp only [Value.toBC]
          exact .resLoan rfl (.mutBorrow rfl ht (ih _ _ hwf.2.2.2.1)) hfuture
      | false =>
          cases vis with
          | true => simpa only [Value.toBC] using hfuture
          | false => simpa only [Value.toBC] using mixedForgettable_mutLoan_inv hfuture
  case resBorrow =>
      intro Γ ε Α inside res v ℓ α₀ α β₀ β p f₀ f ts hv hbc Αwf allowDead hwf
      subst v
      cases res with
      | false => simpa only [Value.toBC] using hbc
      | true =>
          simp only [Value.toBC]
          exact .resBorrow (α := some α) rfl hbc
  case activatedResLoan =>
      intros
      subst_vars
      rename_i hbc hi ih Αwf allowDead hwf
      simpa only [Value.toBC] using hbc
  case activatedResBorrow =>
      intros
      subst_vars
      rename_i hbc hi ih Αwf allowDead hwf
      simpa only [Value.toBC] using hbc
  case cyclicResLoan =>
      intro Γ ε Α inside v current vis ℓ _ β₀ β f ts hv hbc Αwf allowDead hwf
      subst v
      cases vis with
      | true => simpa only [Value.toBC] using hbc
      | false => simpa only [Value.toBC] using mixedForgettable_mutLoan_inv hbc
  case cyclicResBorrow =>
      intros
      subst_vars
      rename_i hbc Αwf allowDead hwf
      simpa only [Value.toBC] using hbc
  case box =>
      intros
      subst_vars
      rename_i hinner ih Αwf allowDead hwf
      simp only [Value.toBC]
      exact .box rfl (ih _ _ hwf)
  case bot =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .bot rfl
  case adt =>
      intros
      rename_i inside v T T_d n cons αs τs vs
        hv hd hshape hlenτ hm hlenvs hclause hfields ih Αwf allowDead hwf
      subst hv
      -- the value names its constructor, so it converts to `BC.Value.cons`
      -- exactly when it is seen as a constructor application
      cases hc : cons with
      | true =>
          subst hc
          simp only [Value.toBC]
          exact .cons rfl hd hlenτ hm (by simpa using hlenvs) (fun k hk => by
            simpa only [List.getElem_map] using
              ih k (by simpa using hk) _ _ (Values.WellFormed.get hwf.2.1 k (by simpa using hk)))
      | false =>
          subst hc
          -- a folded ADT converts to `BC.Value.adt` and `LLBCα.Forgettable-Adt`
          -- carries the BC judgement for exactly that type
          obtain ⟨lfts, hsome, _, hbc⟩ := hclause rfl
          subst αs
          simpa only [Value.toBC, coeLft_eq_map] using hbc

/-- `ForgettablePol.toBC` at `∘`. -/
theorem Forgettable.toBC {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Α Αwf : BC.LftSet}
    {inside allowDead : Bool} {v : Value}
    (hforget : Forgettable D Δ Γ Α inside v)
    (hwf : v.WellFormed D Δ Γ Αwf allowDead) :
    ForgettableGhost D Δ Γ Α inside v.toBC :=
  ForgettablePol.toBC hforget hwf

/-- An LLBCα lifetime, read as a BC lifetime variable, is locally closed. -/
theorem lftVar_LC_ofOpt (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.ClosedIn A (BC.LftVar.ofOpt a) := by
  cases a with
  | none => trivial
  | some _ => trivial

/-- An LLBCα lifetime, lifted monadically to a BC lifetime variable, is
    locally closed. -/
theorem lftVar_LC_bind (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.ClosedIn A (do let x ← a; pure (BC.LftVar.free x)) := by
  cases a with
  | none => trivial
  | some _ => trivial

theorem Forgettable.of_toBC {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    Forgettable D Δ Γ Α inside v := by
  exact transportForgettableBackward hD hwf hval hto (ForgettableMixed.of_bc hforget)

/-- `Forgettable.of_toBC` at `±Γ` (RC-16a): BC's forgettability gives the mixed one at every
    non-positive polarity. -/
theorem ForgettablePol.of_toBC_pm {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    ForgettablePol D Δ Γ (.pm Γ) Α inside v :=
  transportForgettableBackwardPol (Or.inr rfl) hD hwf hval hto
    (ForgettableMixed.of_bc_le_pol (fun _ h => nomatch h) hforget (BC.Ctx.Le.refl _))

/-- At `inside = true` the forgettability index is inert, so the value may be
    well formed at any index `Α'`. -/
theorem Forgettable.of_toBC_inside {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Α Α' : BC.LftSet} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α' allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : BC.Forgettable D Δ.toBC Γ Α true τ) :
    Forgettable D Δ Γ Α true v :=
  (transportForgettableBackward hD hwf hval hto
    ((ForgettableMixed.of_bc hforget).change_alpha (fun _ _ => Or.inl rfl))).change_alpha
    (fun _ _ => Or.inl rfl)


end BorrowCheck.LLBCA

end
