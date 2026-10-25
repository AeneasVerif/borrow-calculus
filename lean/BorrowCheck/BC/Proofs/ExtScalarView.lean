/- Scalar views under extended subtyping. -/
module

public import BorrowCheck.BC.Proofs.ScalarView
public import BorrowCheck.BC.ExtSubtyping
public import BorrowCheck.Tactics.RestrictRec

@[expose] public section

namespace BorrowCheck.BC

derive_restricted_rec ExtSubtype.recScalar from ExtSubtype.rec keeping [1]

attribute [elab_as_elim] ExtSubtype.recScalar

/-- `SharedSubtype.scalarAdmits` for extended subtyping. -/
theorem ExtSubtype.scalarAdmits {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {a b : Value}
    (h : ExtSubtype D Δ Γ Α m a b)
    (lit : Literal.Val) : a.ScalarAdmits lit → b.ScalarAdmits lit := by
  induction h using ExtSubtype.recScalar
  case refl ha hb _ =>
    subst ha
    subst hb
    exact id
  case transRule ihab ihbc =>
    exact fun ha => ihbc (ihab ha)
  case literalValue actual ha hb =>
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
  | box | tuple | bot | sharedBot | adt | cons | consAdt | adtStruct
  | mutBorrowExists | sharedResBorrowExists | sharedAdtStructView | sharedConsAdtView =>
    subst_vars
    exact fun _ => trivial
  case fnPtr hτ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hτ'
    exact fun _ => trivial
  case resLoan | sharedResLoan | sharedResLoanExists =>
    subst_vars
    simp_all [Value.ScalarAdmits]
  case resLoanActivate | sharedResLoanActivate | resLoanDeadRight =>
    subst_vars
    simp_all [Value.ScalarAdmits]
  case mutLoan | sharedMutLoanExists =>
    subst_vars
    simp_all [Value.ScalarAdmits]
  case shrLoan =>
    subst_vars
    simp_all [Value.ScalarAdmits]
  case mutLoanDeadLeft | shrLoanDeadLeft =>
    subst_vars
    simp_all [Value.ScalarAdmits]
  case sharedShrLoanLeft =>
    subst_vars
    simp_all [Value.ScalarAdmits]
  case sharedMutLoanRight | mutLoanSame =>
    subst_vars
    simp_all [Value.ScalarAdmits]
  case mutLoanRight =>
    subst_vars
    simp_all [Value.ScalarAdmits]
  case shrLoanSubsumed =>
    subst_vars
    simp_all [Value.ScalarAdmits]
  case shrLoanRight =>
    subst_vars
    simp_all [Value.ScalarAdmits]
  case symbolicElim =>
    subst_vars
    simp_all [Value.ScalarAdmits]
  case symbolicSubtype =>
    subst_vars
    simp_all [Value.ScalarAdmits]
  case ifThenElse =>
    subst_vars
    simp_all [Value.ScalarAdmits]

theorem ExtSubtype.literal_view {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {lit : Literal.Val} {ty : Literal.Ty}
    (h : ExtSubtype D Δ Γ Α m (.lit (.val lit)) (.lit ty)) :
    ty = .val lit ∨ ty = lit.ty :=
  h.scalarAdmits lit (Or.inl rfl)

end BorrowCheck.BC

end
