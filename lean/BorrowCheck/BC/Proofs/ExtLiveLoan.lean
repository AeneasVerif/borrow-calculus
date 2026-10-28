module

public import BorrowCheck.BC.Proofs.ExtSubtyping

@[expose] public section

/-! # Live loans on the spine of a BC type

Extended subtyping outside the shared modes never removes a loan of a live lifetime from the
spine of a type (the loans reached from the root through loan wrappers only), and extended
forgettability outside a mutable borrow rejects such a loan (Re-review 8: "chains cannot remove
a live loan"). -/

namespace BorrowCheck.BC

/-- A mutable or reserved loan of a live lifetime on the spine of `v`: at the root, or inside
    the content of a mutable loan, the payload of a shared loan, or the future of a reserved
    loan. -/
inductive LiveLoanSpine (Γ : LftCtx) : Value → Prop where
  | mutLoanLive {v τ : Value} {β : Option Lifetime} :
      v = .mutLoan β τ → ¬ LftDead Γ β → LiveLoanSpine Γ v
  | mutLoanInner {v τ : Value} {β : Option Lifetime} :
      v = .mutLoan β τ → LiveLoanSpine Γ τ → LiveLoanSpine Γ v
  | shrLoan {v τ : Value} {β : Option Lifetime} :
      v = .shrLoan β τ → LiveLoanSpine Γ τ → LiveLoanSpine Γ v
  | resLoanLive {v τ_p τ_c τ_f : Value} {α β : Option Lifetime} :
      v = .resLoan α τ_p τ_c β τ_f → ¬ LftDead Γ β → LiveLoanSpine Γ v
  | resLoanInner {v τ_p τ_c τ_f : Value} {α β : Option Lifetime} :
      v = .resLoan α τ_p τ_c β τ_f → LiveLoanSpine Γ τ_f → LiveLoanSpine Γ v

/-- The head of a type with a live loan on its spine is a loan. -/
def Value.IsLoanHead : Value → Prop
  | .mutLoan _ _ => True
  | .shrLoan _ _ => True
  | .resLoan _ _ _ _ _ => True
  | _ => False

theorem LiveLoanSpine.isLoanHead {Γ : LftCtx} {v : Value} (h : LiveLoanSpine Γ v) :
    v.IsLoanHead := by
  cases h with
  | mutLoanLive he _ => subst he; trivial
  | mutLoanInner he _ => subst he; trivial
  | shrLoan he _ => subst he; trivial
  | resLoanLive he _ => subst he; trivial
  | resLoanInner he _ => subst he; trivial

/-- Replacing dead lifetimes keeps a loan head. -/
theorem Value.IsLoanHead.replaceDead_ne_fnPtr {τ : Value} (h : τ.IsLoanHead) {Γ : LftCtx}
    {γ : Lifetime} {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ' : Value} :
    Value.replaceDead Γ γ τ ≠ .fnPtr n C τs τ' := by
  cases τ with
  | mutLoan _ _ => simp [Value.replaceDead, Value.mapOptLifetimes]
  | shrLoan _ _ => simp [Value.replaceDead, Value.mapOptLifetimes]
  | resLoan _ _ _ _ _ => simp [Value.replaceDead, Value.mapOptLifetimes]
  | lit _ | var _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | resBorrow _ _ _ _ | box _
  | bot _ | fnPtr _ _ _ _ | adt _ _ _ | cons _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ =>
    simp [Value.IsLoanHead] at h

/-- A type whose head is not a loan has no live loan on its spine. -/
theorem LiveLoanSpine.not_of_not_head {Γ : LftCtx} {v : Value} (hv : ¬ v.IsLoanHead) :
    ¬ LiveLoanSpine Γ v :=
  fun h => hv h.isLoanHead

/-- Inversion at a mutable loan. -/
theorem LiveLoanSpine.mutLoan_inv {Γ : LftCtx} {β : Option Lifetime} {τ : Value}
    (h : LiveLoanSpine Γ (.mutLoan β τ)) : ¬ LftDead Γ β ∨ LiveLoanSpine Γ τ := by
  cases h with
  | mutLoanLive he hl =>
    injection he with hβ hτ
    rw [LftVar.monadLift_inj] at hβ
    subst hβ hτ
    exact Or.inl hl
  | mutLoanInner he hi =>
    injection he with hβ hτ
    subst hτ
    exact Or.inr hi
  | shrLoan he _ => cases he
  | resLoanLive he _ => cases he
  | resLoanInner he _ => cases he

/-- Inversion at a shared loan. -/
theorem LiveLoanSpine.shrLoan_inv {Γ : LftCtx} {β : Option Lifetime} {τ : Value}
    (h : LiveLoanSpine Γ (.shrLoan β τ)) : LiveLoanSpine Γ τ := by
  cases h with
  | shrLoan he hi =>
    injection he with hβ hτ
    subst hτ
    exact hi
  | mutLoanLive he _ => cases he
  | mutLoanInner he _ => cases he
  | resLoanLive he _ => cases he
  | resLoanInner he _ => cases he

/-- Inversion at a reserved loan. -/
theorem LiveLoanSpine.resLoan_inv {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ_c τ_f : Value}
    (h : LiveLoanSpine Γ (.resLoan α τ_p τ_c β τ_f)) :
    ¬ LftDead Γ β ∨ LiveLoanSpine Γ τ_f := by
  cases h with
  | resLoanLive he hl =>
    injection he with _ _ _ hβ hτ
    rw [LftVar.monadLift_inj] at hβ
    subst hβ
    exact Or.inl hl
  | resLoanInner he hi =>
    injection he with _ _ _ _ hτ
    subst hτ
    exact Or.inr hi
  | mutLoanLive he _ => cases he
  | mutLoanInner he _ => cases he
  | shrLoan he _ => cases he

/-- A loan head carries its liveness to the same head with a longer lifetime. -/
private theorem not_dead_of_le {Γ : LftCtx} {α β : Option Lifetime} (hle : LftLe Γ α β)
    (hα : ¬ LftDead Γ α) : ¬ LftDead Γ β :=
  fun hβ => hα (hβ.leDead hle)

private theorem not_isShared_strict {m : ExtSubtypeMode} (hm : ¬ m.IsShared) :
    ¬ m.strict.IsShared := by
  cases m with
  | regular => exact hm
  | fnptr => exact hm
  | sharedStrict => exact absurd (Or.inl rfl) hm
  | sharedExists ρ => exact absurd (Or.inr ⟨ρ, rfl⟩) hm

/-- **A live loan on the spine is not forgettable outside a mutable borrow**
    (ExtForgettable-MutableLoan needs a dead lifetime at `inside = false`). -/
theorem ExtForgettable.not_liveLoanSpine {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (h : ExtForgettable D Δ Γ μ Α inside τ) (hin : inside = false) :
    ¬ LiveLoanSpine Γ.ctx τ := by
  revert hin
  apply ExtForgettable.recAll
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun Γ _ _ inside τ _ => inside = false → ¬ LiveLoanSpine Γ.ctx τ) (t := h)
  case refl | literalValue | transRule | mutBorrow | shrBorrow | mutLoan | resBorrow
    | resBorrowActivate | resBorrowRight | resLoan | resLoanActivate | resLoanDeadRight
    | shrLoan | shrLoanSubsumed | box | bot | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight
    | mutLoanSame | shrLoanRight | tuple | adt | cons | consAdt | adtStruct | fnPtr
    | symbolicElim | symbolicSubtype | ifThenElse | sharedShrLoanLeft | sharedBot
    | sharedMutLoanRight | sharedResLoan | sharedResLoanActivate | mutBorrowExists
    | sharedMutLoanExists | sharedResLoanExists | sharedResBorrowExists | sharedAdtStructView
    | sharedConsAdtView | covariant | contravariant | invariant =>
    intros
    trivial
  case fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr | fTuple | fMutBorrow | fResBorrow
    | fAdt | fCons | fConsExists | fStruct | fSymbolic | fIfThenElse =>
    intros
    subst_vars
    exact LiveLoanSpine.not_of_not_head (by simp [Value.IsLoanHead])
  case fMutLoan =>
    intro Γ _ _ _ _ _ _ hv _ _ hor ih hin hL
    subst hv hin
    rcases hor with h | hdead
    · cases h
    · rcases hL.mutLoan_inv with hl | hi
      · exact hl hdead
      · exact ih rfl hi
  case fShrLoan =>
    intro _ _ _ _ _ _ _ hv _ _ _ ih hin hL
    subst hv
    exact ih hin hL.shrLoan_inv
  case fResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ _ ihl hin hL
    subst hv
    rcases hL.resLoan_inv with hl | hi
    · exact ihl hin (.mutLoanLive rfl hl)
    · exact ihl hin (.mutLoanInner rfl hi)

/-- **Extended subtyping keeps a live loan on the spine** outside the shared modes: no rule
    removes a loan of a live lifetime (MutableLoan-Dead-Left and ReservedLoan-Activate need a
    dead one, ExtSubtype-Bot the forgettability rejected by
    `ExtForgettable.not_liveLoanSpine`), the loan rules only lengthen it, and a new wrapper
    `mutLoan α` (MutableLoan-Right) keeps its content's context when `α` is dead. -/
theorem ExtSubtype.liveLoanSpine {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {a b : Value} (h : ExtSubtype D Δ Γ Α m a b) (hm : ¬ m.IsShared)
    (hL : LiveLoanSpine Γ.ctx a) : LiveLoanSpine Γ.ctx b := by
  revert hm hL
  apply ExtSubtype.recAll
    (motive_1 := fun Γ _ m a b _ => ¬ m.IsShared → LiveLoanSpine Γ.ctx a →
      LiveLoanSpine Γ.ctx b)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case covariant | contravariant | invariant | fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr
    | fTuple | fMutLoan | fShrLoan | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons
    | fConsExists | fStruct | fSymbolic | fIfThenElse =>
    intros
    trivial
  case literalValue | mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight
    | box | tuple | adt | cons | consAdt | adtStruct | symbolicElim | symbolicSubtype
    | ifThenElse =>
    intros
    subst_vars
    exact absurd ‹LiveLoanSpine _ _›.isLoanHead (by simp [Value.IsLoanHead])
  case sharedShrLoanLeft | sharedBot | sharedMutLoanRight | sharedResLoan
    | sharedResLoanActivate =>
    intros
    exact absurd ‹ExtSubtypeMode.IsShared _› ‹¬ ExtSubtypeMode.IsShared _›
  case mutBorrowExists | sharedMutLoanExists | sharedResLoanExists | sharedResBorrowExists
    | sharedAdtStructView | sharedConsAdtView =>
    intros
    subst_vars
    exact absurd (Or.inr ⟨_, rfl⟩) ‹¬ ExtSubtypeMode.IsShared _›
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ hL
    subst he₀ he₁
    exact hL
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁ hm hL
    exact ih₁ hm (ih₀ hm hL)
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle _ _ ih hm hL
    subst he₀ he₁
    rcases hL.mutLoan_inv with hl | hi
    · exact .mutLoanLive rfl (not_dead_of_le hle hl)
    · exact .mutLoanInner rfl (ih (not_isShared_strict hm) hi)
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hle _ _ _ _ _ _ ihf hm hL
    subst he₀ he₁
    rcases hL.resLoan_inv with hl | hi
    · exact .resLoanLive rfl (not_dead_of_le hle hl)
    · exact .resLoanInner rfl (ihf (not_isShared_strict hm) hi)
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ hle _ _ _ _ _ ih hm hL
    subst he₀ he₁
    rcases hL.resLoan_inv with hl | hi
    · exact .mutLoanLive rfl (not_dead_of_le hle hl)
    · exact .mutLoanInner rfl (ih (not_isShared_strict hm) hi)
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ hL
    subst he₀ he₁
    rcases hL.mutLoan_inv with hl | hi
    · exact .resLoanLive rfl hl
    · exact .resLoanInner rfl hi
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hm hL
    subst he₀ he₁
    exact .shrLoan rfl (ih hm hL.shrLoan_inv)
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ ih hm hL
    subst he₀ he₁
    exact ih hm hL.shrLoan_inv
  case bot =>
    intro _ _ _ _ _ _ _ he₀ _ hxf _ _ _ _ hL
    subst he₀
    exact absurd hL (hxf.not_liveLoanSpine rfl)
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hdead _ ih hm hL
    subst he₀ he₁
    rcases hL.mutLoan_inv with hl | hi
    · exact absurd hdead hl
    · exact ih (not_isShared_strict hm) hi
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hm hL
    subst he₀ he₁
    exact ih hm hL.shrLoan_inv
  case mutLoanRight =>
    intro Γ _ _ _ _ α _ _ he₀ he₁ _ _ _ _ ih _ hm hL
    subst he₀ he₁
    by_cases hd : LftDead Γ.ctx α
    · have hctx : (Γ.seal.kill α).ctx = Γ.ctx := by
        simp only [ExtLftCtx.kill, ExtLftCtx.seal, LftCtx.kill_eq_of_dead hd]
      have hin := ih (not_isShared_strict hm) (by rw [hctx]; exact hL)
      rw [hctx] at hin
      exact .mutLoanInner rfl hin
    · exact .mutLoanLive rfl hd
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm hL
    subst he₀ he₁
    exact .mutLoanInner rfl (ih (not_isShared_strict hm) hL)
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm hL
    subst he₀ he₁
    exact .shrLoan rfl (ih hm hL)
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrep
    intros
    exact absurd hrep (‹LiveLoanSpine _ _›.isLoanHead.replaceDead_ne_fnPtr)

end BorrowCheck.BC

end
