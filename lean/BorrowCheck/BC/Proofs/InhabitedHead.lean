/-
  BorrowCheck.BC.Proofs.InhabitedHead — under the non-emptiness premises of
  Compat-Variants-Adt, Subtype-Variants and Subtype-Variants-Adt, an empty set of
  variants is never below a constructor view: the "inhabited constructor head"
  of the target of a subtyping step is inherited by its source. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.SubtypingBase

@[expose] public section

namespace BorrowCheck.BC

/-- The head of a type (under loans, reserved-loan futures and the first branch of
    conditionals) is a constructor application, an ADT, or a set of variants with at
    least one variant. -/
def Ty.InhabitedHead : Ty → Prop
  | .adt _ _ _ | .cons _ _ _ _ => True
  | .variants _ _ V => ∃ m, Variants.lookup V m ≠ none
  | .mutLoan _ τ | .shrLoan _ τ => τ.InhabitedHead
  | .resLoan _ _ _ _ τ_f => τ_f.InhabitedHead
  | .ifThenElse _ τ₀ _ => τ₀.InhabitedHead
  | _ => False

/-- The inhabited head of the target of a subtyping step (any mode) is inherited by
    its source. The variants rules carry the non-emptiness of their source. -/
theorem SubtypeM.inhabitedHead_target {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} (h : SubtypeM D Δ Γ Α m v₀ v₁)
    (hx : v₁.InhabitedHead) : v₀.InhabitedHead := by
  refine SubtypeM.recAll
    (motive_1 := fun _ _ _ v₀ v₁ _ => v₁.InhabitedHead → v₀.InhabitedHead)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
    ?sharedShrLoanLeft ?sharedBot
    ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
    ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
    ?covariant ?contravariant ?invariant
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse ?fVariants h hx
  case literalValue =>
      intro Γ Α _ v₀ v₁ lit he₀ he₁ hx
      subst v₁
      cases lit with
      | bool b => simp [Literal.Val.toType, Literal.Val.ty, Ty.InhabitedHead] at hx
      | int τ_int n => simp [Literal.Val.toType, Literal.Val.ty, Ty.InhabitedHead] at hx
  case symbolicElim =>
      intros
      subst_vars
      simp [Ty.InhabitedHead] at *
  case symbolicSubtype =>
      intros
      subst_vars
      simp [Ty.InhabitedHead] at *
  case ifThenElse =>
      intros
      rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ hx
      subst he₀
      subst he₁
      exact ih₀ hx
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case refl =>
      intro _ _ _ _ _ he₀
      subst he₀
      exact fun hx => hx
  case variants =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ hne _ _ _ _ _ _ _ _
      subst he₀; subst he₁
      exact hne
  case consVariants =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _
      subst he₀; subst he₁
      trivial
  case variantsCons =>
      intro _ _ _ _ _ _ _ n _ _ _ _ _ he₀ he₁ _ _ _ _ hn _ _ _ _ _
      subst he₀; subst he₁
      exact ⟨n, by simp [hn]⟩
  case variantsAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ hne _ _ _ _ _
      subst he₀; subst he₁
      exact hne
  case fVariants => intros; trivial
  case resLoan =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ _ _ ihf hx
      subst he₀
      subst he₁
      exact ihf hx
  case resBorrow =>
      intros
      rename_i he₁ _ _ _ _ _ _ hx
      subst he₁
      simp [Ty.InhabitedHead] at hx
  case resLoanActivate =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ hx
      subst he₀
      subst he₁
      exact hx
  case resBorrowActivate =>
      intros
      rename_i he₁ _ _ hx
      subst he₁
      simp [Ty.InhabitedHead] at hx
  case resLoanDeadRight =>
      intros
      rename_i he₀ he₁ _ _ _ _ hx
      subst he₀
      subst he₁
      exact hx
  case resBorrowRight =>
      intros
      rename_i he₁ hx
      subst he₁
      simp [Ty.InhabitedHead] at hx
  case transRule =>
      intro _ _ _ _ _ _ _ _ ih₀ ih₁ hx
      exact ih₀ (ih₁ hx)
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ hx
      subst he₁
      simp [Ty.InhabitedHead] at hx
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ hx
      subst he₁
      simp [Ty.InhabitedHead] at hx
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hx
      subst he₀; subst he₁
      simp only [Ty.InhabitedHead] at hx ⊢
      exact ih hx
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hx
      subst he₀; subst he₁
      simp only [Ty.InhabitedHead] at hx ⊢
      exact ih hx
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ ih hx
      subst he₀; subst he₁
      simp only [Ty.InhabitedHead]
      exact ih hx
  case box =>
      intro _ _ _ _ _ _ _ _ he₁ _ _ hx
      subst he₁
      simp [Ty.InhabitedHead] at hx
  case tuple =>
      intro _ _ _ _ _ _ _ _ he₁ _ _ _ hx
      subst he₁
      simp [Ty.InhabitedHead] at hx
  case bot =>
      intro _ _ _ _ _ _ _ _ he₁ _ _ _ _ hx
      subst he₁
      simp [Ty.InhabitedHead] at hx
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hx
      subst he₀; subst he₁
      simp only [Ty.InhabitedHead]
      exact ih hx
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hx
      subst he₀; subst he₁
      simp only [Ty.InhabitedHead]
      exact ih hx
  case mutLoanRightForget =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih _ hx
      subst he₀; subst he₁
      simp only [Ty.InhabitedHead] at hx
      exact ih hx
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ ih hx
      subst he₀; subst he₁
      simp only [Ty.InhabitedHead] at hx
      exact ih hx
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ ih hx
      subst he₀; subst he₁
      simp only [Ty.InhabitedHead] at hx
      exact ih hx
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ hx
      subst he₁
      simp [Ty.InhabitedHead] at hx
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ hx
      subst he₁
      simp [Ty.InhabitedHead] at hx
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _
      subst he₀; subst he₁
      trivial
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _
      subst he₀; subst he₁
      trivial
  case consAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ _ _
      subst he₀; subst he₁
      trivial
  case adtStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ _ _
      subst he₀; subst he₁
      trivial
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx
      obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes he₁
      simp [Ty.InhabitedHead] at hx
  case sharedShrLoanLeft =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ ih hx
      subst he₀; subst he₁
      exact ih hx
  case sharedBot =>
      intro _ _ _ _ _ _ _ _ _ he₁ _ hx
      subst he₁
      simp [Ty.InhabitedHead] at hx
  case sharedMutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ hx
      subst he₁
      simp [Ty.InhabitedHead] at hx
  case sharedShrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ _ he₁ _ _ hx
      subst he₁
      simp [Ty.InhabitedHead] at hx
  case sharedMutLoanRight =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ ih hx
      subst he₀; subst he₁
      exact ih hx
  case sharedResLoan =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ _ ihf hx
      subst he₀
      subst he₁
      exact ihf hx
  case sharedResLoanActivate =>
      intros
      rename_i he₀ he₁ _ _ _ hx
      subst he₀
      subst he₁
      exact hx
  case covariant | contravariant | invariant => intros; trivial
  case fSubtype | fVar | fBox | fTuple | fLit | fMutBorrow
    | fShrBorrow | fMutLoan | fShrLoan | fResLoan | fResBorrow
    | fAdt | fCons | fStruct | fBot | fFnPtr =>
      intros; trivial

end BorrowCheck.BC

end
