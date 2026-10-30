/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedScalarInversion — inversion of a shared view of a
  literal at a scalar target, through SharedSubtype-Exists-Subsume and SharedSubtype-Lower.

  A literal (without symbol) is only seen at targets whose scalar observation admits it
  (`BC.Value.ScalarAdmits`): the rules on the right (loans, bottom) keep the observation and the
  BC steps absorbed by SharedSubtype-Exists-Subsume propagate it forwards
  (`BC.ExtSubtype.scalarAdmits`). Proof-only.
-/
module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.BC.Proofs.ExtScalarView
public import BorrowCheck.BC.Proofs.ExtAdtSpine

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **A shared view of a literal admits it**: every target of a shared view of the literal
    `lit` (without symbol) admits `lit` as a scalar observation, in every context and mode. -/
theorem SharedSubtypeVT.litNone_scalarAdmits {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : BC.ExtSubtypeMode} {lv : Literal} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ m (.lit none lv) τ) : τ.ScalarAdmits lv.lit := by
  generalize hv₀ : Value.lit none lv = v at h
  induction h with
  | lit hv ht hs =>
      subst hv₀ ht
      cases hv
      exact hs.scalarAdmits _ (Or.inl rfl)
  | existsSubsume _ _ hs ih => exact hs.scalarAdmits _ (ih hv₀)
  | lower _ _ _ ih => exact ih hv₀
  | mutLoanRight ht _ ih | shrLoanRight ht _ ih =>
      subst ht
      exact ih hv₀
  | resLoanDeadRight ht _ _ _ _ ih =>
      subst ht
      exact ih hv₀
  | bot ht _ =>
      subst ht
      trivial
  | resBorrowRight ht _ _ =>
      subst ht
      trivial
  | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv | cyclicMutBorrowExists hv
  | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | mutLoanExists hv | virtualMutLoan hv | virtualMutLoanExists hv
  | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv | resBorrowExists hv
  | cyclicResBorrow hv | cyclicResBorrowExists hv | activatedResBorrow hv
  | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv | cyclicResLoan hv
  | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv
  | box hv | tuple hv | botBot hv | botEnter hv | shrLoanLeft hv
  | adt hv | adtView hv | cons hv | symbolicElim hv | symbolicSubtype hv
  | ifThenElseTrue hv | ifThenElseFalse hv | fnPtr hv | ghost hv =>
      subst hv₀
      cases hv

end BorrowCheck.LLBCA

end
