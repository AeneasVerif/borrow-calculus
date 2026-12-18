/-
  BorrowCheck.BC.Proofs.SubtypeToShared — every subtyping derivation is also a
  shared-subtyping derivation.

  The regular rules are rules of both modes, so a regular derivation is a derivation in
  shared mode at the same `Α` (`Subtype.toSharedMode`); in shared mode the set `Α` is
  irrelevant (`SubtypeM.shared_change_alpha`): the only rules consulting it,
  Subtype-SharedLoan-Subsumed and the forgettability premises of Subtype-Bot and
  Subtype-MutableLoan-RightForget, are replaced by Subtype-Shared-SharedLoan-Left,
  Subtype-Shared-Bot and Subtype-Shared-MutableLoan-Right.
-/
module

public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

/-- A regular subtyping derivation is a derivation in shared mode, at the same `Α`. -/
theorem Subtype.toSharedMode {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} (h : Subtype D Δ Γ Α v₀ v₁) : SubtypeM D Δ Γ Α .shared v₀ v₁ :=
  h.mode_mono trivial

/-- In shared mode the set `Α` of enclosing shared loans is irrelevant. -/
theorem SubtypeM.shared_change_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Ty} (h : SubtypeM D Δ Γ Α .shared v₀ v₁) (Α' : LftSet) :
    SubtypeM D Δ Γ Α' .shared v₀ v₁ := by
  revert Α'
  apply SharedSubtype.recShared
    (motive_1 := fun Γ _ v₀ v₁ _ => ∀ Α' : LftSet, SubtypeM D Δ Γ Α' .shared v₀ v₁)
    (motive_2 := fun Γ p τ τ' _ => SubtypeMV D Δ Γ .shared p τ τ')
    (t := h)
  case refl =>
      intro _ _ _ _ h0 Α'
      exact .reflOld h0
  case transRule =>
      intro _ _ _ _ _ _ _ ih0 ih1 Α'
      exact SubtypeM.trans (ih0 Α') (ih1 Α')
  case literalValue =>
      intro _ _ _ _ _ h0 h1 Α'
      exact .literalValue h0 h1
  case mutBorrow =>
      intro Γ _ _ _ α _ _ _ _ _ h0 h1 h2 _ _ ih3 ih5 Α'
      exact .mutBorrow h0 h1 h2 (ih3 ∅) (ih5 (LftSet.filterLe Γ α Α'))
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ h0 h1 h2 _ ih3 Α'
      exact .shrBorrow h0 h1 h2 (ih3 ∅)
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ h0 h1 h2 _ ih3 Α'
      exact .mutLoan h0 h1 h2 (ih3 Α')
  case shrLoan =>
      intro _ _ _ _ _ β _ _ h0 h1 h2 _ ih3 Α'
      exact .shrLoanOld h0 h1 h2 (ih3 (insert β Α'))
  case resBorrow =>
      intro Γ _ _ _ _ _ β _ _ _ _ _ h0 h1 h2 h3 _ _ ih4 ih5 Α'
      exact .resBorrow h0 h1 h2 h3 (ih4 (LftSet.filterLe Γ β Α')) (ih5 ∅)
  case resBorrowActivate =>
      intro _ _ _ _ _ _ _ _ h0 h1 h2 Α'
      exact .resBorrowActivate h0 h1 (by decide) h2
  case resBorrowRight =>
      intro _ _ _ _ _ _ _ _ h0 h1 Α'
      exact .resBorrowRight h0 h1
  case resLoan =>
      intro Γ _ _ _ α _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 _ _ _ ih4 ih6 ih7 Α'
      exact .resLoan h0 h1 h2 h3 (ih4 ∅) (ih6 (LftSet.filterLe Γ α Α')) (ih7 Α')
  case resLoanActivate =>
      intro _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 Α'
      exact .resLoanActivate h0 h1 (by decide) h2 h3 h4
  case resLoanDeadRight =>
      intro _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 Α'
      exact .resLoanDeadRight h0 h1 (by decide) h2 h3 h4
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ h0 h1 _ _ _ ih4 Α'
      exact .sharedShrLoanLeftOld rfl h0 h1 (ih4 Α')
  case box =>
      intro _ _ _ _ _ _ h0 h1 _ ih2 Α'
      exact .box h0 h1 (ih2 Α')
  case tuple =>
      intro _ _ _ _ _ _ h0 h1 h2 _ ih3 Α'
      exact .tuple h0 h1 h2 (fun i hi => ih3 i hi Α')
  case bot =>
      intro _ _ _ _ _ _ h0 h1 _ h3 Α'
      exact .sharedBotOld rfl h0 h1 (Compat.symm h3)
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ h0 h1 h2 _ ih3 Α'
      exact .mutLoanDeadLeftOld h0 h1 (by decide) h2 (ih3 Α')
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ h0 h1 h2 _ ih3 Α'
      exact .shrLoanDeadLeftOld h0 h1 (by decide) h2 (ih3 Α')
  case mutLoanRightForget =>
      intro _ _ _ _ _ _ _ h0 h1 _ _ ih2 Α'
      exact .sharedMutLoanRightOld rfl h0 h1 (ih2 Α')
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ h0 h1 _ ih2 Α'
      exact .mutLoanRightOld h0 h1 (ih2 Α')
  case shrLoanRight =>
      intro _ _ _ _ α _ _ h0 h1 _ ih2 Α'
      exact .shrLoanRightOld h0 h1 (ih2 (insert α Α'))
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ h0 h1 h2 _ _ h5 Α'
      exact .sharedMutBorrowDeadRightOld rfl h0 h1 h2 h5
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ h0 h1 h2 _ h4 Α'
      exact .sharedShrBorrowDeadRightOld rfl h0 h1 h2 h4
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 hs _ Α'
      exact .adtOld h0 h1 h2 h3 h4 h5 hs
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 _ ih6 Α'
      exact .cons h0 h1 h2 h3 h4 (fun k hk => ih6 k hk Α')
  case consAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h8 h9 h10 _ ih11 harity hex Α'
      exact .consAdtOld h0 h1 h2 h3 h4 h5 h8 h9 h10 (fun k hk => ih11 k hk Α') harity hex
  case adtStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h10 h11 _ ih12 harity hex Α'
      exact .adtStructOld h0 h1 h2 h3 h4 h5 h6 h10 h11 (fun k hk => ih12 k hk Α') harity hex
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
          h14 h15 Α'
      exact .fnPtrOld h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  case symbolicElim =>
      intro _ _ _ _ _ _ h0 h1 Α'
      exact .symbolicElim h0 h1 (by decide)
  case symbolicSubtype =>
      intro _ _ _ _ _ _ _ h0 h1 _ ih2 Α'
      exact .symbolicSubtype h0 h1 (by decide) (ih2 Α')
  case ifThenElse =>
      intro _ _ _ _ _ _ _ _ _ h0 h1 _ _ ih2 ih3 Α'
      exact .ifThenElse h0 h1 (ih2 Α') (ih3 Α')
  case variants =>
      intro _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h9 h10 _ h11 h12 h13 ih Α'
      exact .variants h0 h1 h2 h3 h4 h5 h6 h7 h9 h10
        (fun n υs υs' h k hk hk' => ih n υs υs' h k hk hk' Α') h11 h12 h13
  case consVariants =>
      intro _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 Α'
      exact .consVariants h0 h1 h2 h3 h4 h5
  case variantsCons =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 _ ih Α'
      exact .variantsCons h0 h1 h2 h3 h4 h5 h6 h7 h8 (fun k hk => ih k hk Α')
  case variantsAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ ih Α'
      exact .variantsAdt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
        (fun n υs hn k hk hk' => ih n υs hn k hk hk' Α')
  case sharedShrLoanLeft =>
      intro _ _ _ _ _ _ _ h0 h1 _ ih2 Α'
      exact .sharedShrLoanLeftOld rfl h0 h1 (ih2 Α')
  case sharedBot =>
      intro _ _ _ _ _ _ h0 h1 h2 Α'
      exact .sharedBotOld rfl h0 h1 h2
  case sharedMutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ h0 h1 h2 h3 Α'
      exact .sharedMutBorrowDeadRightOld rfl h0 h1 h2 h3
  case sharedShrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ h0 h1 h2 h3 Α'
      exact .sharedShrBorrowDeadRightOld rfl h0 h1 h2 h3
  case sharedMutLoanRight =>
      intro _ _ _ _ _ _ _ h0 h1 _ ih2 Α'
      exact .sharedMutLoanRightOld rfl h0 h1 (ih2 Α')
  case sharedResLoan =>
      intro Γ _ _ _ α _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 _ _ ih6 ih7 Α'
      exact .sharedResLoan rfl h0 h1 h2 h3 h4 (ih6 (LftSet.filterLe Γ α Α')) (ih7 Α')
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
    {v₀ v₁ : Ty} (h : Subtype D Δ Γ Α v₀ v₁) : SharedSubtype D Δ Γ v₀ v₁ :=
  h.toSharedMode.shared_change_alpha ∅

/-- Every subtyping derivation is also a shared-subtyping derivation. -/
theorem Subtype.toShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} (h : Subtype D Δ Γ Α v₀ v₁) : SharedSubtype D Δ Γ v₀ v₁ :=
  h.toSharedRec

/-- A variance-indexed subtyping is a shared one. -/
theorem SubtypeV.toSharedRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Ty} (h : SubtypeV D Δ Γ p τ τ') : SharedSubtypeV D Δ Γ p τ τ' := by
  cases h with
  | covariant h => exact .covariant (Subtype.toSharedRec h)
  | contravariant h => exact .contravariant (Subtype.toSharedRec h)
  | invariant h h' => exact .invariant (Subtype.toSharedRec h) (Subtype.toSharedRec h')

/-- A variance-indexed subtyping is a shared one. -/
theorem SubtypeV.toShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Ty} (h : SubtypeV D Δ Γ p τ τ') : SharedSubtypeV D Δ Γ p τ τ' :=
  h.toSharedRec

end BorrowCheck.BC

end
