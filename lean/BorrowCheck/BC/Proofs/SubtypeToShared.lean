/-
  BorrowCheck.BC.Proofs.SubtypeToShared — every subtyping derivation is also a
  shared-subtyping derivation.

  The regular rules are rules of both modes, so a regular derivation is a derivation in
  shared mode at the same `Α` (`Subtype.toSharedMode`); in shared mode the set `Α` is
  irrelevant (`SubtypeM.shared_change_alpha`): the only rules consulting it,
  Subtype-SharedLoan-Subsumed and the forgettability premises of Subtype-Bot and
  Subtype-MutableLoan-Right, are replaced by Subtype-Shared-SharedLoan-Left,
  Subtype-Shared-Bot and Subtype-Shared-MutableLoan-Right.
-/
module

public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

/-- A regular subtyping derivation is a derivation in shared mode, at the same `Α`. -/
theorem Subtype.toSharedMode {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁) : SubtypeM D Δ Γ Α .shared v₀ v₁ := by
  refine Subtype.recSub
    (motive_1 := fun Γ Α v₀ v₁ _ => SubtypeM D Δ Γ Α .shared v₀ v₁)
    (motive_2 := fun Γ p τ τ' _ => SubtypeMV D Δ Γ .shared p τ τ')
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h
  case refl =>
      intro _ _ _ _ h0
      exact .refl h0
  case transRule =>
      intro _ _ _ _ _ _ _ ih0 ih1
      exact .transRule ih0 ih1
  case literalValue =>
      intro _ _ _ _ _ h0 h1
      exact .literalValue h0 h1
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ h0 h1 h2 _ h4 _ ih3 ih5
      exact .mutBorrow h0 h1 h2 ih3 h4 ih5
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ h0 h1 h2 h3
      exact .shrBorrow h0 h1 h2 h3
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ h0 h1 h2 _ ih3
      exact .mutLoan h0 h1 h2 ih3
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ h0 h1 h2 _ ih3
      exact .shrLoan h0 h1 h2 ih3
  case resBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 _ _ h6 ih4 ih5
      exact .resBorrow h0 h1 h2 h3 ih4 ih5 h6
  case resBorrowActivate =>
      intro _ _ _ _ _ _ _ _ h0 h1 h2
      exact .resBorrowActivate h0 h1 h2
  case resBorrowRight =>
      intro _ _ _ _ _ _ _ _ h0 h1
      exact .resBorrowRight h0 h1
  case resLoan =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 _ h5 _ _ ih4 ih6 ih7
      exact .resLoan h0 h1 h2 h3 ih4 h5 ih6 ih7
  case resLoanActivate =>
      intro _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 _
      exact .resLoanActivate h0 h1 h2 h3 h4
  case resLoanDeadRight =>
      intro _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6
      exact .resLoanDeadRight h0 h1 h2 h3 h4 h5 h6
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ h0 h1 h2 h3 _ ih4
      exact .shrLoanSubsumed h0 h1 h2 h3 ih4
  case box =>
      intro _ _ _ _ _ _ h0 h1 _ ih2
      exact .box h0 h1 ih2
  case tuple =>
      intro _ _ _ _ _ _ h0 h1 h2 _ ih3
      exact .tuple h0 h1 h2 ih3
  case bot =>
      intro _ _ _ _ _ _ h0 h1 h2 h3 h4 _
      exact .bot h0 h1 h2 h3 h4
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ h0 h1 h2 _ ih3
      exact .mutLoanDeadLeft h0 h1 h2 ih3
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ h0 h1 h2 _ ih3
      exact .shrLoanDeadLeft h0 h1 h2 ih3
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ h0 h1 _ h3 ih2 _
      exact .mutLoanRight h0 h1 ih2 h3
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ h0 h1 _ ih2
      exact .mutLoanSame h0 h1 ih2
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ h0 h1 _ ih2
      exact .shrLoanRight h0 h1 ih2
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 _ h7 h8 ih6
      exact .adt h0 h1 h2 h3 h4 h5 ih6 h7 h8
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 _ ih6
      exact .cons h0 h1 h2 h3 h4 h5 ih6
  case consAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ ih11
      exact .consAdt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih11
  case adtStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ ih12
      exact .adtStruct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ih12
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
          h14 h15 h16 _ _ ih17 ih18
      exact .fnPtr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ih17 ih18
  case symbolicElim =>
      intro _ _ _ _ _ _ h0 h1
      exact .symbolicElim h0 h1
  case symbolicSubtype =>
      intro _ _ _ _ _ _ _ h0 h1 _ ih2
      exact .symbolicSubtype h0 h1 ih2
  case ifThenElse =>
      intro _ _ _ _ _ _ _ _ _ h0 h1 _ _ ih2 ih3
      exact .ifThenElse h0 h1 ih2 ih3
  case covariant =>
      intro _ _ _ _ ih0
      exact .covariant ih0
  case contravariant =>
      intro _ _ _ _ ih0
      exact .contravariant ih0
  case invariant =>
      intro _ _ _ _ _ ih0 ih1
      exact .invariant ih0 ih1
  case fVar =>
      intro _ _ _ _ _ _ _
      trivial
  case fBox =>
      intro _ _ _ _ _ _ _ _
      trivial
  case fTuple =>
      intro _ _ _ _ _ _ _ _
      trivial
  case fLit =>
      intro _ _ _ _ _ _
      trivial
  case fMutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _ _
      trivial
  case fShrBorrow =>
      intro _ _ _ _ _ _ _
      trivial
  case fMutLoan =>
      intro _ _ _ _ _ _ _ _ _ _
      trivial
  case fShrLoan =>
      intro _ _ _ _ _ _ _ _ _ _
      trivial
  case fResBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _
      trivial
  case fResLoan =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
      trivial
  case fAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      trivial
  case fCons =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      trivial
  case fStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      trivial
  case fBot =>
      intro _ _ _ _ _ _
      trivial
  case fFnPtr =>
      intro _ _ _ _ _ _ _ _ _
      trivial
  case fSymbolic =>
      intro _ _ _ _ _ _ _
      trivial
  case fIfThenElse =>
      intro _ _ _ _ _ _ _ _ _ _ _ _
      trivial

/-- In shared mode the set `Α` of enclosing shared loans is irrelevant. -/
theorem SubtypeM.shared_change_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeM D Δ Γ Α .shared v₀ v₁) (Α' : LftSet) :
    SubtypeM D Δ Γ Α' .shared v₀ v₁ := by
  revert Α'
  apply SharedSubtype.recShared
    (motive_1 := fun Γ _ v₀ v₁ _ => ∀ Α' : LftSet, SubtypeM D Δ Γ Α' .shared v₀ v₁)
    (motive_2 := fun Γ p τ τ' _ => SubtypeMV D Δ Γ .shared p τ τ')
    (t := h)
  case refl =>
      intro _ _ _ _ h0 Α'
      exact .refl h0
  case transRule =>
      intro _ _ _ _ _ _ _ ih0 ih1 Α'
      exact .transRule (ih0 Α') (ih1 Α')
  case literalValue =>
      intro _ _ _ _ _ h0 h1 Α'
      exact .literalValue h0 h1
  case mutBorrow =>
      intro Γ _ _ _ α _ _ _ _ _ h0 h1 h2 _ h4 _ ih3 ih5 Α'
      exact .mutBorrow h0 h1 h2 (ih3 ∅) h4 (ih5 (LftSet.filterLe Γ α Α'))
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ h0 h1 h2 _ ih3 Α'
      exact .shrBorrow h0 h1 h2 (ih3 ∅)
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ h0 h1 h2 _ ih3 Α'
      exact .mutLoan h0 h1 h2 (ih3 Α')
  case shrLoan =>
      intro _ _ _ _ _ β _ _ h0 h1 h2 _ ih3 Α'
      exact .shrLoan h0 h1 h2 (ih3 (insert β Α'))
  case resBorrow =>
      intro Γ _ _ _ _ _ β _ _ _ _ _ h0 h1 h2 h3 _ _ h6 ih4 ih5 Α'
      exact .resBorrow h0 h1 h2 h3 (ih4 (LftSet.filterLe Γ β Α')) (ih5 ∅) h6
  case resBorrowActivate =>
      intro _ _ _ _ _ _ _ _ h0 h1 h2 Α'
      exact .resBorrowActivate h0 h1 h2
  case resBorrowRight =>
      intro _ _ _ _ _ _ _ _ h0 h1 Α'
      exact .resBorrowRight h0 h1
  case resLoan =>
      intro Γ _ _ _ α _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 _ h5 _ _ ih4 ih6 ih7 Α'
      exact .resLoan h0 h1 h2 h3 (ih4 ∅) h5 (ih6 (LftSet.filterLe Γ α Α')) (ih7 Α')
  case resLoanActivate =>
      intro _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 Α'
      exact .resLoanActivate h0 h1 h2 h3 h4
  case resLoanDeadRight =>
      intro _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 Α'
      exact .resLoanDeadRight h0 h1 h2 h3 h4 h5 h6
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ h0 h1 _ _ _ ih4 Α'
      exact .sharedShrLoanLeft rfl h0 h1 (ih4 Α')
  case box =>
      intro _ _ _ _ _ _ h0 h1 _ ih2 Α'
      exact .box h0 h1 (ih2 Α')
  case tuple =>
      intro _ _ _ _ _ _ h0 h1 h2 _ ih3 Α'
      exact .tuple h0 h1 h2 (fun i hi => ih3 i hi Α')
  case bot =>
      intro _ _ _ _ _ _ h0 h1 _ h3 h4 Α'
      exact .sharedBot rfl h0 h1 (Compat.symm h3) h4
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ h0 h1 h2 _ ih3 Α'
      exact .mutLoanDeadLeft h0 h1 h2 (ih3 Α')
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ h0 h1 h2 _ ih3 Α'
      exact .shrLoanDeadLeft h0 h1 h2 (ih3 Α')
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ h0 h1 _ _ ih2 Α'
      exact .sharedMutLoanRight rfl h0 h1 (ih2 Α')
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ h0 h1 _ ih2 Α'
      exact .mutLoanSame h0 h1 (ih2 Α')
  case shrLoanRight =>
      intro _ _ _ _ α _ _ h0 h1 _ ih2 Α'
      exact .shrLoanRight h0 h1 (ih2 (insert α Α'))
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 _ h7 h8 ih6 Α'
      exact .adt h0 h1 h2 h3 h4 h5 ih6 h7 h8
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 _ ih6 Α'
      exact .cons h0 h1 h2 h3 h4 h5 (fun k hk => ih6 k hk Α')
  case consAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ ih11 Α'
      exact .consAdt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (fun k hk => ih11 k hk Α')
  case adtStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ ih12 Α'
      exact .adtStruct h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (fun k hk => ih12 k hk Α')
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
          h14 h15 h16 _ _ ih17 ih18 Α'
      exact .fnPtr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 (fun k hk => ih17 k
          hk ∅) (ih18 ∅)
  case symbolicElim =>
      intro _ _ _ _ _ _ h0 h1 Α'
      exact .symbolicElim h0 h1
  case symbolicSubtype =>
      intro _ _ _ _ _ _ _ h0 h1 _ ih2 Α'
      exact .symbolicSubtype h0 h1 (ih2 Α')
  case ifThenElse =>
      intro _ _ _ _ _ _ _ _ _ h0 h1 _ _ ih2 ih3 Α'
      exact .ifThenElse h0 h1 (ih2 Α') (ih3 Α')
  case sharedShrLoanLeft =>
      intro _ _ _ _ _ _ _ h0 h1 _ ih2 Α'
      exact .sharedShrLoanLeft rfl h0 h1 (ih2 Α')
  case sharedBot =>
      intro _ _ _ _ _ _ h0 h1 h2 h3 Α'
      exact .sharedBot rfl h0 h1 h2 h3
  case sharedMutLoanRight =>
      intro _ _ _ _ _ _ _ h0 h1 _ ih2 Α'
      exact .sharedMutLoanRight rfl h0 h1 (ih2 Α')
  case sharedResLoan =>
      intro Γ _ _ _ α _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 _ _ ih6 ih7 Α'
      exact .sharedResLoan rfl h0 h1 h2 h3 h4 h5 (ih6 (LftSet.filterLe Γ α Α')) (ih7 Α')
  case sharedResLoanActivate =>
      intro _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 Α'
      exact .sharedResLoanActivate rfl h0 h1 h2 h3 h4
  case covariant =>
      intro _ _ _ _ ih0
      exact .covariant (ih0 ∅)
  case contravariant =>
      intro _ _ _ _ ih0
      exact .contravariant (ih0 ∅)
  case invariant =>
      intro _ _ _ _ _ ih0 ih1
      exact .invariant (ih0 ∅) (ih1 ∅)

/-- Every subtyping derivation is also a shared-subtyping derivation. -/
theorem Subtype.toSharedRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁) : SharedSubtype D Δ Γ v₀ v₁ :=
  h.toSharedMode.shared_change_alpha ∅

/-- Every subtyping derivation is also a shared-subtyping derivation. -/
theorem Subtype.toShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁) : SharedSubtype D Δ Γ v₀ v₁ :=
  h.toSharedRec

/-- A variance-indexed subtyping is a shared one. -/
theorem SubtypeV.toSharedRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Value} (h : SubtypeV D Δ Γ p τ τ') : SharedSubtypeV D Δ Γ p τ τ' := by
  cases h with
  | covariant h => exact .covariant (Subtype.toSharedRec h)
  | contravariant h => exact .contravariant (Subtype.toSharedRec h)
  | invariant h h' => exact .invariant (Subtype.toSharedRec h) (Subtype.toSharedRec h')

/-- A variance-indexed subtyping is a shared one. -/
theorem SubtypeV.toShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Value} (h : SubtypeV D Δ Γ p τ τ') : SharedSubtypeV D Δ Γ p τ τ' :=
  h.toSharedRec

end BorrowCheck.BC

end
