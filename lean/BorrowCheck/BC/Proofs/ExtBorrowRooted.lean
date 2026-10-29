/-
  BorrowCheck.BC.Proofs.ExtBorrowRooted — inversion of extended subtyping into a reserved or
  mutable borrow: the source of an extended subtyping derivation whose target is a reserved
  borrow (more generally, a borrow under mutable, shared or reserved loans) is itself a borrow,
  possibly under such loans. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtSubtyping

@[expose] public section

namespace BorrowCheck.BC

/-- `τ` is a reserved or mutable borrow, possibly under shared loans, mutable loans or the
    future type of reserved loans. Proof-only. -/
def Value.BorrowRooted : Value → Prop
  | .resBorrow _ _ _ _ => True
  | .mutBorrow _ _ _ => True
  | .shrLoan _ τ => τ.BorrowRooted
  | .mutLoan _ τ => τ.BorrowRooted
  | .resLoan _ _ _ _ f => f.BorrowRooted
  | _ => False

/-- **Inversion of extended subtyping into a borrow-rooted type**: in every context and mode,
    a source of a borrow-rooted target is borrow-rooted. The rules reaching a reserved or mutable
    borrow start from a reserved or mutable borrow; the loan rules keep (or add, on the left)
    a loan wrapper and relate its payload by a premise. -/
theorem ExtSubtype.borrowRooted_back {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ σ : Value} (h : ExtSubtype D Δ Γ Α m τ σ)
    (hσ : σ.BorrowRooted) : τ.BorrowRooted := by
  revert hσ
  induction h using ExtSubtype.recSV (motive_2 := fun _ _ _ _ _ _ => True) with
  | refl hv hw _ =>
      intro hσ
      subst hv hw
      exact hσ
  | literalValue hv hw =>
      intro hσ
      subst hv hw
      rename_i lit
      cases lit with
      | bool b => simp [Literal.Val.toType, Value.BorrowRooted] at hσ
      | int z => simp [Literal.Val.toType, Value.BorrowRooted] at hσ
  | transRule _ _ ih₀₁ ih₁₂ =>
      intro hσ
      exact ih₀₁ (ih₁₂ hσ)
  | mutBorrow hv _ _ _ _ _ _ _ =>
      intro _
      subst hv
      trivial
  | shrBorrow _ hw _ _ _ _ =>
      intro hσ
      subst hw
      exact hσ.elim
  | mutLoan hv hw _ _ _ ih =>
      intro hσ
      subst hv hw
      exact ih hσ
  | resBorrow hv _ _ _ _ _ _ _ _ =>
      intro _
      subst hv
      trivial
  | resBorrowActivate hv _ _ _ _ =>
      intro _
      subst hv
      trivial
  | resBorrowRight hv _ _ =>
      intro _
      subst hv
      trivial
  | resLoan hv hw _ _ _ _ _ _ _ _ ihf =>
      intro hσ
      subst hv hw
      exact ihf hσ
  | resLoanActivate hv hw _ _ _ _ _ _ _ ihf =>
      intro hσ
      subst hv hw
      exact ihf hσ
  | resLoanDeadRight hv hw _ _ _ _ _ _ _ =>
      intro hσ
      subst hv hw
      exact hσ
  | shrLoan hv hw _ _ _ ih =>
      intro hσ
      subst hv hw
      exact ih hσ
  | shrLoanSubsumed hv hw _ _ _ _ _ ih =>
      intro hσ
      subst hv hw
      exact ih hσ
  | box _ hw _ _ =>
      intro hσ
      subst hw
      exact hσ.elim
  | bot _ hw _ _ _ =>
      intro hσ
      subst hw
      exact hσ.elim
  | mutLoanDeadLeft hv hw _ _ _ ih =>
      intro hσ
      subst hv hw
      exact ih hσ
  | shrLoanDeadLeft hv hw _ _ _ ih =>
      intro hσ
      subst hv hw
      exact ih hσ
  | mutLoanRight hv hw _ _ _ _ ih =>
      intro hσ
      subst hv hw
      exact ih hσ
  | mutLoanSame hv hw _ _ ih =>
      intro hσ
      subst hv hw
      exact ih hσ
  | shrLoanRight hv hw _ _ ih =>
      intro hσ
      subst hv hw
      exact ih hσ
  | tuple _ hw _ _ _ _ _ =>
      intro hσ
      subst hw
      exact hσ.elim
  | adt _ hw _ _ _ _ _ _ _ _ =>
      intro hσ
      subst hw
      exact hσ.elim
  | cons _ hw _ _ _ _ _ _ _ =>
      intro hσ
      subst hw
      exact hσ.elim
  | consAdt _ hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro hσ
      subst hw
      exact hσ.elim
  | adtStruct _ hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro hσ
      subst hw
      exact hσ.elim
  | fnPtr _ _ _ _ _ hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro hσ
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hw
      exact hσ.elim
  | symbolicElim _ hw _ =>
      intro hσ
      subst hw
      exact hσ.elim
  | symbolicSubtype _ hw _ _ _ =>
      intro hσ
      subst hw
      exact hσ.elim
  | ifThenElse _ hw _ _ _ _ =>
      intro hσ
      subst hw
      exact hσ.elim
  | sharedShrLoanLeft hv hw _ _ ih =>
      intro hσ
      subst hv hw
      exact ih hσ
  | sharedBot _ hw _ _ =>
      intro hσ
      subst hw
      exact hσ.elim
  | sharedMutLoanRight hv hw _ _ _ ih =>
      intro hσ
      subst hv hw
      exact ih hσ
  | sharedResLoan hv hw _ _ _ _ _ _ _ _ ihf =>
      intro hσ
      subst hv hw
      exact ihf hσ
  | sharedResLoanActivate hv hw _ _ _ _ _ =>
      intro hσ
      subst hv hw
      exact hσ
  | mutBorrowExists hv _ _ _ _ _ _ =>
      intro _
      subst hv
      trivial
  | sharedMutLoanExists hv hw _ _ _ _ ih =>
      intro hσ
      subst hv hw
      exact ih hσ
  | sharedResLoanExists hv hw _ _ _ _ _ _ _ _ ihf =>
      intro hσ
      subst hv hw
      exact ihf hσ
  | sharedResBorrowExists hv _ _ _ _ _ _ _ =>
      intro _
      subst hv
      trivial
  | sharedAdtStructView _ hw _ _ _ _ _ _ _ _ _ _ =>
      intro hσ
      subst hw
      exact hσ.elim
  | sharedConsAdtView _ hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro hσ
      subst hw
      exact hσ.elim
  | covariant _ _ => trivial
  | contravariant _ _ => trivial
  | invariant _ _ _ _ => trivial

/-- A source of a reserved borrow by extended subtyping is a reserved or mutable borrow,
    possibly under loans. -/
theorem ExtSubtype.resBorrow_target_borrowRooted {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ₁ τ_p τ_f : Value}
    {α β : Option LftVar} (h : ExtSubtype D Δ Γ Α m τ₁ (.resBorrow α τ_p β τ_f)) :
    τ₁.BorrowRooted :=
  h.borrowRooted_back trivial

end BorrowCheck.BC

end
