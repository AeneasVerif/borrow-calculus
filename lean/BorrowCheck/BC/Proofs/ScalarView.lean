module

public import BorrowCheck.BC.Proofs.Subtyping

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only scalar observation through loan and symbolic wrappers. -/
def Ty.ScalarAdmits (lit : Literal.Val) : Ty → Prop
  | .lit ty | .symbolic _ ty => ty = .val lit ∨ ty = lit.ty
  | .mutLoan _ τ | .shrLoan _ τ => τ.ScalarAdmits lit
  | .resLoan _ _ _ _ τ => τ.ScalarAdmits lit
  | .ifThenElse _ a b => a.ScalarAdmits lit ∧ b.ScalarAdmits lit
  | _ => True

theorem SharedSubtype.scalarAdmits {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Ty} (h : SharedSubtype D Δ Γ a b)
    (lit : Literal.Val) : a.ScalarAdmits lit → b.ScalarAdmits lit := by
  apply SharedSubtype.recShared
    (motive_1 := fun _ _ a b _ => a.ScalarAdmits lit → b.ScalarAdmits lit)
    (motive_2 := fun _ _ _ _ _ => True)
    (t := h)
  case refl =>
    intro Γ _ a b he ha
    simpa only [he] using ha
  case transRule =>
    intro Γ _ a b c hab hbc ihab ihbc ha
    exact ihbc (ihab ha)
  case literalValue =>
    intro Γ _ a b actual ha hb
    subst ha
    subst hb
    intro hs
    change Literal.Ty.val actual = .val lit ∨ Literal.Ty.val actual = lit.ty at hs
    change actual.ty = .val lit ∨ actual.ty = lit.ty
    rcases hs with he | he
    · cases he
      exact Or.inr rfl
    · cases lit with
      | bool b => cases he
      | int τ_int n => cases he
  case mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight
  | box | tuple | bot | sharedBot
  | mutBorrowDeadRight | shrBorrowDeadRight | sharedMutBorrowDeadRight | sharedShrBorrowDeadRight
  | adt | cons | consAdt | adtStruct | variants | consVariants | variantsCons | variantsAdt =>
    intros
    subst_vars
    trivial
  case fnPtr =>
    intros
    rename_i he₁ _ _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes he₁
    trivial
  case resLoan | sharedResLoan =>
    intros
    subst_vars
    rename_i ihf hsource
    exact ihf hsource
  case resLoanActivate | sharedResLoanActivate | resLoanDeadRight =>
    intros
    subst_vars
    assumption
  case mutLoan =>
    intro Γ _ a b α β τ τ' ha hb hl hs ih
    subst ha
    subst hb
    exact ih
  case shrLoan =>
    intro Γ _ a b α β τ τ' ha hb _ hs ih
    subst ha
    subst hb
    exact ih
  case mutLoanDeadLeft | shrLoanDeadLeft =>
    intro Γ _ a b α τ τ' ha hb hd hs ih
    subst ha
    subst hb
    exact ih
  case sharedShrLoanLeft =>
    intro Γ _ a b α τ τ' ha hb hs ih
    subst ha
    subst hb
    exact ih
  case sharedMutLoanRight | mutLoanRight =>
    intro Γ _ a b α τ τ' ha hb hs ih
    subst ha
    subst hb
    exact ih
  case mutLoanRightForget =>
    intro Γ _ a b α τ τ' ha hb hs _ ih
    subst ha
    subst hb
    exact ih
  case shrLoanSubsumed =>
    intro Γ _ a b α β τ τ' ha hb _ _ hs ih
    subst ha
    subst hb
    exact ih
  case shrLoanRight =>
    intro Γ _ a b α τ τ' ha hb hs ih
    subst ha
    subst hb
    exact ih
  case symbolicElim =>
    intro Γ _ a b s ty ha hb
    subst ha
    subst hb
    exact id
  case symbolicSubtype =>
    intro Γ _ a b s ty ty' ha hb hs ih
    subst ha
    subst hb
    exact ih
  case ifThenElse =>
    intro Γ _ a b s a₀ a₁ b₀ b₁ ha hb h₀ h₁ ih₀ ih₁ hs
    subst ha
    subst hb
    exact ⟨ih₀ hs.1, ih₁ hs.2⟩
  case covariant | contravariant | invariant =>
    intros
    trivial

theorem SharedSubtype.literal_view {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {lit : Literal.Val} {ty : Literal.Ty}
    (h : SharedSubtype D Δ Γ (.lit (.val lit)) (.lit ty)) :
    ty = .val lit ∨ ty = lit.ty :=
  h.scalarAdmits lit (Or.inl rfl)

end BorrowCheck.BC

end
