/-
  BorrowCheck.BC.Proofs.TransFree — a trans-free mirror of BC subtyping, and
  cut elimination for `Subtype-Trans`.

  `BC.Subtype` carries `Subtype-Trans` as a *primitive* rule: a derivation may
  pass through an arbitrary, unbounded intermediate type conjured from thin
  air. That single rule is the sole obstacle to the LLBCα backward transport
  `transportSubtypeBackwardCore`: the pre-`b9fde8b` measure
  `transportWork + bcValueWork τ'` (which measures the *target* type) is
  well-founded for every rule *except* `Subtype-Trans`, whose intermediate type
  is unbounded.

  `SubtypeTF` mirrors `Subtype` constructor for constructor, minus
  `Subtype-Trans`. That includes the subtyping index `Α` — the lifetimes of the
  *target*-side shared loans enclosing the current position — and the rule
  `Subtype-SharedLoan-Subsumed` that reads it. Cut elimination is the pair

    * `SubtypeTF.toSubtype`  : `SubtypeTF … → Subtype …`               (soundness)
    * `Subtype.toTransFree`  : well-formed `Subtype … → SubtypeTF …`   (completeness)

  whose completeness `transRule` case is discharged by

    * `SubtypeTF.trans` : the trans-free judgement is closed under composition.

  Together they say `SubtypeTF` and `Subtype` coincide on well-formed values:
  every derivation normalises to a trans-free one, so the LLBCα transport could
  recurse on the normalised derivation, its thin-air intermediate gone.

  The proof of `SubtypeTF.trans` is modelled line by line on
  `SharedSubtype.trans` (`BC/Proofs/SharedTransitivity.lean`), the in-repo
  precedent: a judgement with `Adt-Struct` and *no* `Trans`, whose transitivity
  is proved. `Forgettable` is not mirrored — it appears only in premises, never
  recursed into here, and `Forgettable.of_subtype` is proved independently at an
  arbitrary `Α` — so, exactly as in `BC/Proofs/SubtypeH.lean`, plain
  `Forgettable` is used as-is, at the ambient index.
-/
module

public import BorrowCheck.BC.Proofs.SubtypeTransport
public import BorrowCheck.BC.Proofs.Transitivity

@[expose] public section

namespace BorrowCheck.BC

mutual

/-- `SubtypeTF D Δ Γ Α v₀ v₁`: subtyping without `Subtype-Trans`. Mirrors
    `Subtype` constructor for constructor except `Subtype-Trans`, index `Α`
    included. -/
inductive SubtypeTF (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → LftSet → Value → Value → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ τ : Value},
      v₀ = τ →
      SubtypeTF D Δ Γ Α v₀ τ
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SubtypeTF D Δ Γ ∅ τ'_p τ_p →
      SubtypeTF D Δ Γ ∅ τ_c τ'_c →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtype D Δ Γ τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      SubtypeTF D Δ Γ (insert β Α) τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Subsumed -/
  | shrLoanSubsumed : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      β ∈ Α →
      LftLe Γ α β →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Box -/
  | box : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        SubtypeTF D Δ Γ Α τs[i] τs'[i]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Bot -/
  | bot : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ τ τ_b : Value},
      v₀ = τ →
      v₁ = .bot τ_b →
      Forgettable D Δ Γ Α false τ →
      Compat D τ_b τ →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ_p τ_c : Value},
      v₁ = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      Forgettable D Δ Γ Α false v₀ →
      Compat D τ_p τ_c →
      Compat D v₀ (.mutBorrow α τ_p τ_c) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ : Value},
      v₁ = .shrBorrow α τ →
      LftDead Γ α →
      Forgettable D Δ Γ Α false v₀ →
      Compat D v₀ (.shrBorrow α τ) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeTF D Δ (Γ.kill α) Α τ τ' →
      Forgettable D Δ Γ Α true τ →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-MutableLoan-Same -/
  | mutLoanSame : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeTF D Δ Γ Α τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      SubtypeTF D Δ Γ (insert α Α) τ τ' →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Adt -/
  | adt : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T αs τs →
      v₁ = .adt T αs' τs' →
      D.HasTypeDecl T T_d →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length),
        LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Cons -/
  | cons : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {n : Nat}
      {αs αs' : List (Option Lifetime)} {τs τs' υs υs' : List Value},
      v₀ = .cons T n αs τs υs →
      v₁ = .cons T n αs' τs' υs' →
      SubtypeTF D Δ Γ Α (.adt T αs τs) (.adt T αs' τs') →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SubtypeTF D Δ Γ Α υs[k] υs'[k]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Cons-Adt -/
  | consAdt : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl} {n : Nat}
      {αs αs' : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .cons T n αs τs υs →
      v₁ = .adt T αs' τs' →
      D.HasTypeDecl T T_d →
      SubtypeTF D Δ Γ Α (.adt T αs τs) (.adt T αs' τs') →
      n < T_d.constructors.length →
      T_d.fieldTypes n αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), SubtypeTF D Δ Γ Α υs[k] τf[k]) →
      SubtypeTF D Δ Γ Α v₀ v₁
  /-- Subtype-Adt-Struct -/
  | adtStruct : ∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
      {T : String} {T_d : TypeDecl}
      {αs αs' : List (Option Lifetime)} {τs τs' υs τf : List Value},
      v₀ = .adt T αs τs →
      v₁ = .cons T 0 αs' τs' υs →
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      SubtypeTF D Δ Γ Α (.adt T αs τs) (.adt T αs' τs') →
      T_d.fieldTypes 0 αs τs = τf →
      (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), SubtypeTF D Δ Γ Α τf[k] υs[k]) →
      SubtypeTF D Δ Γ Α v₀ v₁

/-- Trans-free mirror of `SubtypeV`. Like `SubtypeV` it carries no index; its
    three constructors call `SubtypeTF` at `∅`. -/
inductive SubtypeVTF (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx → Variance → Value → Value → Prop where
  /-- SubtypeV-Covariant -/
  | covariant : ∀ {Γ : LftCtx} {τ τ' : Value},
      SubtypeTF D Δ Γ ∅ τ τ' →
      SubtypeVTF D Δ Γ .covariant τ τ'
  /-- SubtypeV-Contravariant -/
  | contravariant : ∀ {Γ : LftCtx} {τ τ' : Value},
      SubtypeTF D Δ Γ ∅ τ' τ →
      SubtypeVTF D Δ Γ .contravariant τ τ'
  /-- SubtypeV-Invariant -/
  | invariant : ∀ {Γ : LftCtx} {τ τ' : Value},
      SubtypeTF D Δ Γ ∅ τ τ' →
      SubtypeTF D Δ Γ ∅ τ' τ →
      SubtypeVTF D Δ Γ .invariant τ τ'

end

/-! ### Soundness — a trans-free derivation is a derivation -/

/-- `SubtypeTF … → Subtype …`. Every trans-free constructor has a `Subtype`
    twin, so this is a constructor-for-constructor image. -/
theorem SubtypeTF.toSubtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (h : SubtypeTF D Δ Γ Α v₀ v₁) : Subtype D Δ Γ Α v₀ v₁ := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ Α v₀ v₁ _ => Subtype D Δ Γ Α v₀ v₁)
    (motive_2 := fun Γ q τ τ' _ => SubtypeV D Δ Γ q τ τ')
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant h
  case refl => intro _ _ _ _ he; exact .refl he
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ _ ihp ihc
      exact .mutBorrow he₀ he₁ hlft ihp ihc
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft hss
      exact .shrBorrow he₀ he₁ hlft hss
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih
      exact .mutLoan he₀ he₁ hlft ih
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih
      exact .shrLoan he₀ he₁ hlft ih
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hlft _ ih
      exact .shrLoanSubsumed he₀ he₁ hmem hlft ih
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih
      exact .box he₀ he₁ ih
  case tuple =>
      intro _ _ _ _ _ _ he₀ he₁ hlen _ ih
      exact .tuple he₀ he₁ hlen ih
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hf hc
      exact .bot he₀ he₁ hf hc
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ he hdead hf hpc hc
      exact .mutBorrowDeadRight he hdead hf hpc hc
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ he hdead hf hc
      exact .shrBorrowDeadRight he hdead hf hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih
      exact .mutLoanDeadLeft he₀ he₁ hdead ih
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih
      exact .shrLoanDeadLeft he₀ he₁ hdead ih
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ hf ih
      exact .mutLoanRight he₀ he₁ ih hf
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih
      exact .mutLoanSame he₀ he₁ ih
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih
      exact .shrLoanRight he₀ he₁ ih
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ _ ihτ
      exact .adt he₀ he₁ hd hlenα hα hlenτ ihτ
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hlenυ _ ihadt ihυ
      exact .cons he₀ he₁ ihadt hlenυ ihυ
  case consAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd _ hn hτf hlenυ _ ihadt ihυ
      exact .consAdt he₀ he₁ hd ihadt hn hτf hlenυ ihυ
  case adtStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hone _ hτf hlenυ _ ihadt ihυ
      exact .adtStruct he₀ he₁ hd hone ihadt hτf hlenυ ihυ
  case covariant => intro _ _ _ _ ih; exact .covariant ih
  case contravariant => intro _ _ _ _ ih; exact .contravariant ih
  case invariant => intro _ _ _ _ _ ih ih'; exact .invariant ih ih'

/-- The `SubtypeVTF` companion of `SubtypeTF.toSubtype`. -/
theorem SubtypeVTF.toSubtypeV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {τ τ' : Value} (h : SubtypeVTF D Δ Γ q τ τ') :
    SubtypeV D Δ Γ q τ τ' := by
  cases h with
  | covariant h => exact .covariant h.toSubtype
  | contravariant h => exact .contravariant h.toSubtype
  | invariant h h' => exact .invariant h.toSubtype h'.toSubtype

/-! ### Weakening — index-free mirror of `Subtype.mono` -/

/-- Trans-free subtyping is preserved by context weakening. -/
theorem SubtypeTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (hΓΓ' : Ctx.Le Γ Γ') (h : SubtypeTF D Δ Γ Α v₀ v₁) :
    SubtypeTF D Δ Γ' Α v₀ v₁ := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ Α v₀ v₁ _ => ∀ Γ', Ctx.Le Γ Γ' → SubtypeTF D Δ Γ' Α v₀ v₁)
    (motive_2 := fun Γ q τ τ' _ => ∀ Γ', Ctx.Le Γ Γ' → SubtypeVTF D Δ Γ' q τ τ')
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant h Γ' hΓΓ'
  case refl => intro _ _ _ _ he₀ _ _; exact .refl he₀
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle _ _ ihp ihc _ hΓ
      exact .mutBorrow he₀ he₁ (hΓ.lftLe hle) (ihp _ hΓ) (ihc _ hΓ)
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle hss _ hΓ
      exact .shrBorrow he₀ he₁ (hΓ.lftLe hle) (hss.mono hΓ)
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih _ hΓ
      exact .mutLoan he₀ he₁ (hΓ.lftLe hle) (ih _ hΓ)
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih _ hΓ
      exact .shrLoan he₀ he₁ (hΓ.lftLe hle) (ih _ hΓ)
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih _ hΓ
      exact .shrLoanSubsumed he₀ he₁ hmem (hΓ.lftLe hle) (ih _ hΓ)
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ
      exact .box he₀ he₁ (ih _ hΓ)
  case tuple =>
      intro _ _ _ _ _ _ he₀ he₁ hlen _ ih _ hΓ
      exact .tuple he₀ he₁ hlen (fun i hi => ih i hi _ hΓ)
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hf hc _ hΓ
      exact .bot he₀ he₁ (hf.mono hΓ) hc
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ he hdead hf hpc hc _ hΓ
      exact .mutBorrowDeadRight he (hΓ.lftDead hdead) (hf.mono hΓ) hpc hc
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ he hdead hf hc _ hΓ
      exact .shrBorrowDeadRight he (hΓ.lftDead hdead) (hf.mono hΓ) hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ
      exact .mutLoanDeadLeft he₀ he₁ (hΓ.lftDead hdead) (ih _ hΓ)
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ
      exact .shrLoanDeadLeft he₀ he₁ (hΓ.lftDead hdead) (ih _ hΓ)
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ hf ih _ hΓ
      exact .mutLoanRight he₀ he₁ (ih _ (hΓ.kill _)) (hf.mono hΓ)
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ
      exact .mutLoanSame he₀ he₁ (ih _ hΓ)
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ
      exact .shrLoanRight he₀ he₁ (ih _ hΓ)
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ _ ih _ hΓ
      exact .adt he₀ he₁ hd hlenα (fun i hi => LftComp.mono hΓ (hα i hi))
        hlenτ (fun j hj => ih j hj _ hΓ)
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hlenυ _ ihadt ihυ _ hΓ
      exact .cons he₀ he₁ (ihadt _ hΓ) hlenυ (fun k hk => ihυ k hk _ hΓ)
  case consAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd _ hn hτf hlenυ _ ihadt ihυ _ hΓ
      exact .consAdt he₀ he₁ hd (ihadt _ hΓ) hn hτf hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case adtStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hone _ hτf hlenυ _ ihadt ihυ _ hΓ
      exact .adtStruct he₀ he₁ hd hone (ihadt _ hΓ) hτf hlenυ
        (fun k hk => ihυ k hk _ hΓ)
  case covariant => intro _ _ _ _ ih _ hΓ; exact .covariant (ih _ hΓ)
  case contravariant => intro _ _ _ _ ih _ hΓ; exact .contravariant (ih _ hΓ)
  case invariant =>
      intro _ _ _ _ _ ih ih' _ hΓ; exact .invariant (ih _ hΓ) (ih' _ hΓ)

/-- The `SubtypeVTF` companion of `SubtypeTF.mono`. -/
private theorem SubtypeVTF.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {τ τ' : Value} (hΓΓ' : Ctx.Le Γ Γ')
    (h : SubtypeVTF D Δ Γ q τ τ') : SubtypeVTF D Δ Γ' q τ τ' := by
  cases h with
  | covariant h => exact .covariant (h.mono hΓΓ')
  | contravariant h => exact .contravariant (h.mono hΓΓ')
  | invariant h h' => exact .invariant (h.mono hΓΓ') (h'.mono hΓΓ')

/-! ### Retargeting the enclosing shared-loan index

`Subtype` splits index retargeting into two lemmas: `Subtype.change_alpha`
keeps a lifetime or drops a *dead* one, `Subtype.relax_alpha` replaces a
lifetime by a *longer* one. `SubtypeTF.trans` needs both halves at once — the
`Subtype-SharedLoan`/`Subtype-SharedLoan` composition relaxes `insert β Α` to
`insert γ Α'` along `Γ ⊢ β ≤ γ`, while the
`Subtype-SharedLoan`/`Subtype-SharedLoan-Dead-Left` composition drops `β` from
`insert β Α` because it is dead — so the trans-free mirror takes their union as
its primitive. -/

/-- `AlphaRetarget Γ Α Α'`: every enclosing target-side shared loan recorded in
    `Α` is either dead in `Γ` or subsumed by one recorded in `Α'`. This is
    exactly the side condition of `Forgettable.change_alpha` at
    `inside = false`, which is what the four `Forgettable` premises of
    `SubtypeTF` need. -/
abbrev AlphaRetarget (Γ : LftCtx) (Α Α' : LftSet) : Prop :=
  ∀ β ∈ Α, LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ

/-- Every lifetime subsumes itself. -/
theorem AlphaRetarget.same {Γ : LftCtx} {Α : LftSet} : AlphaRetarget Γ Α Α :=
  fun β hβ => Or.inr ⟨β, hβ, LftLe.refl rfl⟩

/-- A larger target index retargets from a smaller source index. -/
theorem AlphaRetarget.of_subset {Γ : LftCtx} {Α Α' : LftSet} (hsub : Α ⊆ Α') :
    AlphaRetarget Γ Α Α' :=
  fun β hβ => Or.inr ⟨β, hsub hβ, LftLe.refl rfl⟩

/-- The empty index retargets to anything. -/
theorem AlphaRetarget.empty {Γ : LftCtx} {Α : LftSet} : AlphaRetarget Γ ∅ Α :=
  AlphaRetarget.of_subset (Finset.empty_subset Α)

/-- The side condition survives context weakening: both `LftDead` and `LftLe`
    do. -/
theorem AlphaRetarget.mono {Γ Γ' : LftCtx} {Α Α' : LftSet} (hΓ : Ctx.Le Γ Γ')
    (h : AlphaRetarget Γ Α Α') : AlphaRetarget Γ' Α Α' := by
  intro β hβ
  rcases h β hβ with hdead | ⟨γ, hmem, hle⟩
  · exact Or.inl (hΓ.lftDead hdead)
  · exact Or.inr ⟨γ, hmem, hΓ.lftLe hle⟩

/-- The side condition survives killing a lifetime — what
    `Subtype-MutableLoan-Right` needs, since its premise sits under `Γ[α? ↦ †]`. -/
theorem AlphaRetarget.kill {Γ : LftCtx} {Α Α' : LftSet} (h : AlphaRetarget Γ Α Α')
    (α : Option Lifetime) : AlphaRetarget (Γ.kill α) Α Α' :=
  h.mono (Ctx.Le.kill_self Γ α)

/-- Retargeting under a shared loan: the innermost element moves up the
    lifetime order, the rest retarget as before. -/
theorem AlphaRetarget.insert_le {Γ : LftCtx} {Α Α' : LftSet} {β β' : Option Lifetime}
    (h : AlphaRetarget Γ Α Α') (hle : LftLe Γ β β') :
    AlphaRetarget Γ (insert β Α) (insert β' Α') := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with rfl | hγ
  · exact Or.inr ⟨β', Finset.mem_insert_self _ _, hle⟩
  · rcases h γ hγ with hdead | ⟨δ, hmem, hle'⟩
    · exact Or.inl hdead
    · exact Or.inr ⟨δ, Finset.mem_insert_of_mem hmem, hle'⟩

/-- Retargeting away the innermost element, which is discharged on its own. -/
theorem AlphaRetarget.insert_head {Γ : LftCtx} {Α Α' : LftSet} {β : Option Lifetime}
    (h : AlphaRetarget Γ Α Α')
    (hβ : LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ) :
    AlphaRetarget Γ (insert β Α) Α' := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with rfl | hγ
  · exact hβ
  · exact h γ hγ

/-- Retargeting away a *dead* innermost element. -/
theorem AlphaRetarget.insert_dead {Γ : LftCtx} {Α Α' : LftSet} {β : Option Lifetime}
    (h : AlphaRetarget Γ Α Α') (hdead : LftDead Γ β) :
    AlphaRetarget Γ (insert β Α) Α' :=
  h.insert_head (Or.inl hdead)

/-- Adding an element to the target index only helps. -/
theorem AlphaRetarget.insert_right {Γ : LftCtx} {Α Α' : LftSet}
    (h : AlphaRetarget Γ Α Α') (γ : Option Lifetime) :
    AlphaRetarget Γ Α (insert γ Α') := by
  intro δ hδ
  rcases h δ hδ with hdead | ⟨ε, hmem, hle⟩
  · exact Or.inl hdead
  · exact Or.inr ⟨ε, Finset.mem_insert_of_mem hmem, hle⟩

/-- The side condition of `Forgettable.change_alpha` is weaker. -/
theorem AlphaRetarget.forgettable {Γ : LftCtx} {Α Α' : LftSet} {inside : Bool}
    (h : AlphaRetarget Γ Α Α') :
    ∀ β ∈ Α, inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ :=
  fun β hβ => Or.inr (h β hβ)

/-- **Retargeting the enclosing shared-loan index of a trans-free derivation.**
    The union of `Subtype.change_alpha` and `Subtype.relax_alpha`. -/
theorem SubtypeTF.retarget_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Value}
    (h : SubtypeTF D Δ Γ Α v₀ v₁) (hΑ : AlphaRetarget Γ Α Α') :
    SubtypeTF D Δ Γ Α' v₀ v₁ := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ Α v₀ v₁ _ =>
      ∀ Α' : LftSet, AlphaRetarget Γ Α Α' → SubtypeTF D Δ Γ Α' v₀ v₁)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant h Α' hΑ
  case refl => intro _ _ _ _ he₀ _ _; exact .refl he₀
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle hp hc _ _ _ _
      exact .mutBorrow he₀ he₁ hle hp hc
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle hss _ _
      exact .shrBorrow he₀ he₁ hle hss
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih Α'' hΑ''
      exact .mutLoan he₀ he₁ hle (ih Α'' hΑ'')
  case shrLoan =>
      intro _ _ _ _ _ β _ _ he₀ he₁ hle _ ih Α'' hΑ''
      exact .shrLoan he₀ he₁ hle (ih (insert β Α'') (hΑ''.insert_le (LftLe.refl rfl)))
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih Α'' hΑ''
      rcases hΑ'' _ hmem with hdead | ⟨β', hmem', hle'⟩
      · exact .shrLoanDeadLeft he₀ he₁ (LftDead.leDead hdead hle) (ih Α'' hΑ'')
      · exact .shrLoanSubsumed he₀ he₁ hmem' (LftLe.trans hle hle') (ih Α'' hΑ'')
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih Α'' hΑ''
      exact .box he₀ he₁ (ih Α'' hΑ'')
  case tuple =>
      intro _ _ _ _ _ _ he₀ he₁ hlen _ ih Α'' hΑ''
      exact .tuple he₀ he₁ hlen (fun i hi => ih i hi Α'' hΑ'')
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hf hc _ hΑ''
      exact .bot he₀ he₁ (hf.change_alpha hΑ''.forgettable) hc
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ he hdead hf hpc hc _ hΑ''
      exact .mutBorrowDeadRight he hdead (hf.change_alpha hΑ''.forgettable) hpc hc
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ he hdead hf hc _ hΑ''
      exact .shrBorrowDeadRight he hdead (hf.change_alpha hΑ''.forgettable) hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih Α'' hΑ''
      exact .mutLoanDeadLeft he₀ he₁ hdead (ih Α'' hΑ'')
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih Α'' hΑ''
      exact .shrLoanDeadLeft he₀ he₁ hdead (ih Α'' hΑ'')
  case mutLoanRight =>
      intro _ _ _ _ α _ _ he₀ he₁ _ hf ih Α'' hΑ''
      exact .mutLoanRight he₀ he₁ (ih Α'' (hΑ''.kill α)) hf.change_alpha_inside
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih Α'' hΑ''
      exact .mutLoanSame he₀ he₁ (ih Α'' hΑ'')
  case shrLoanRight =>
      intro _ _ _ _ α _ _ he₀ he₁ _ ih Α'' hΑ''
      exact .shrLoanRight he₀ he₁ (ih (insert α Α'') (hΑ''.insert_le (LftLe.refl rfl)))
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ hτ _ _ _
      exact .adt he₀ he₁ hd hlenα hα hlenτ hτ
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hlenυ _ ihadt ihυ Α'' hΑ''
      exact .cons he₀ he₁ (ihadt Α'' hΑ'') hlenυ (fun k hk => ihυ k hk Α'' hΑ'')
  case consAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd _ hn hτf hlenυ _ ihadt ihυ Α'' hΑ''
      exact .consAdt he₀ he₁ hd (ihadt Α'' hΑ'') hn hτf hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'')
  case adtStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hone _ hτf hlenυ _ ihadt ihυ Α'' hΑ''
      exact .adtStruct he₀ he₁ hd hone (ihadt Α'' hΑ'') hτf hlenυ
        (fun k hk => ihυ k hk Α'' hΑ'')
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

/-- **Weakening in `Α`.** -/
theorem SubtypeTF.mono_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Value}
    (h : SubtypeTF D Δ Γ Α v₀ v₁) (hsub : Α ⊆ Α') :
    SubtypeTF D Δ Γ Α' v₀ v₁ :=
  h.retarget_alpha (AlphaRetarget.of_subset hsub)

/-- A derivation with no enclosing shared loan is a derivation at any `Α`. -/
theorem SubtypeTF.of_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeTF D Δ Γ ∅ v₀ v₁) :
    SubtypeTF D Δ Γ Α v₀ v₁ :=
  h.mono_alpha (Finset.empty_subset Α)

/-- Moving the innermost element of the index up the lifetime order. -/
theorem SubtypeTF.relax_insert {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {β β' : Option Lifetime} {v₀ v₁ : Value}
    (h : SubtypeTF D Δ Γ (insert β Α) v₀ v₁) (hle : LftLe Γ β β') :
    SubtypeTF D Δ Γ (insert β' Α) v₀ v₁ :=
  h.retarget_alpha (AlphaRetarget.same.insert_le hle)

/-! ### Compatibility and well-formedness, routed through soundness -/

/-- Trans-free subtyping implies compatibility (source well formed). -/
private theorem SubtypeTF.toCompat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeTF D Δ Γ Α v₀ v₁)
    (h₀ : v₀.WellFormed D Δ) : Compat D v₀ v₁ :=
  h.toSubtype.toCompat hD h₀

/-- `SubtypeTF.toCompat` read from the target. -/
private theorem SubtypeTF.toCompat_target {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeTF D Δ Γ Α v₀ v₁)
    (h₁ : v₁.WellFormed D Δ) : Compat D v₀ v₁ :=
  h.toSubtype.toCompat_target hD h₁

/-- Trans-free subtyping preserves well-formedness. -/
private theorem SubtypeTF.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeTF D Δ Γ Α v₀ v₁) :
    v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ :=
  h.toSubtype.wellFormed_iff hD

/-! ### The composition package carried at variance-indexed premises

Mirror of `SharedSubtypeV.Comp`: at a variance-indexed premise `a ≤_q b` the
four one-sided compositions are recorded separately, each guarded by the
polarity that makes it available. This is the shape the `Subtype-Adt` case
composes. -/

/-- The composition package for a variance-indexed trans-free premise. The
    premise itself sits at the empty index — that is where `SubtypeV`'s three
    constructors put theirs — but the *partner* is arbitrary: composing against
    a derivation at `∅` imposes no constraint on the ambient index, since
    `AlphaRetarget Γ ∅ Α` holds for every `Α`. `SubstHdrTF` needs that
    generality. -/
def SubtypeVTF.Comp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {z : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α b z → SubtypeTF D Δ Γ' Α a z) ∧
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α w a → SubtypeTF D Δ Γ' Α w b) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {z : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α a z → SubtypeTF D Δ Γ' Α b z) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α w b → SubtypeTF D Δ Γ' Α w a)

/-- Compose the package on the left of a variance-indexed partner. -/
private theorem SubtypeVTF.Comp.compL {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {a b c : Value}
    (h : SubtypeVTF.Comp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ')
    (g : SubtypeVTF D Δ Γ' q b c) : SubtypeVTF D Δ Γ' q a c := by
  cases g with
  | covariant g => exact .covariant (h.1 Variance.le_refl hΓ g)
  | contravariant g => exact .contravariant (h.2.2.2 Variance.le_refl hΓ g)
  | invariant g g' =>
      exact .invariant (h.1 Variance.le_invariant hΓ g)
        (h.2.2.2 Variance.le_invariant hΓ g')

/-- Compose the package on the right of a variance-indexed partner. -/
private theorem SubtypeVTF.Comp.compR {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {q : Variance} {a b c : Value}
    (h : SubtypeVTF.Comp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ')
    (g : SubtypeVTF D Δ Γ' q c a) : SubtypeVTF D Δ Γ' q c b := by
  cases g with
  | covariant g => exact .covariant (h.2.1 Variance.le_refl hΓ g)
  | contravariant g => exact .contravariant (h.2.2.1 Variance.le_refl hΓ g)
  | invariant g g' =>
      exact .invariant (h.2.1 Variance.le_invariant hΓ g)
        (h.2.2.1 Variance.le_invariant hΓ g')

/-! ### Variance-indexed smart constructors for `SubtypeVTF`

Trans-free mirrors of the `SubtypeV.*` congruence combinators in
`BC/Proofs/Variance.lean`. These are the building blocks of the trans-free
declared-field-type transport `WfVariance.substDeclTF` below. -/

private theorem SubtypeVTF.of_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p q : Variance} {τ τ' : Value}
    (hpq : p ≤ q) (h : SubtypeVTF D Δ Γ q τ τ') : SubtypeVTF D Δ Γ p τ τ' := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases h with
    | invariant h₀ h₁ =>
        cases p
        · exact .covariant h₀
        · exact .contravariant h₁
        · exact .invariant h₀ h₁
  · exact h

private theorem SubtypeVTF.of_reverse {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SubtypeVTF D Δ Γ p.reverse τ τ') : SubtypeVTF D Δ Γ p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

private theorem SubtypeVTF.out_cov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeVTF D Δ Γ .covariant τ τ') : SubtypeTF D Δ Γ ∅ τ τ' := by
  cases h with | covariant h₀ => exact h₀

private theorem SubtypeVTF.out_contra {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeVTF D Δ Γ .contravariant τ τ') : SubtypeTF D Δ Γ ∅ τ' τ := by
  cases h with | contravariant h₀ => exact h₀

private theorem SubtypeVTF.out_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : SubtypeVTF D Δ Γ .invariant τ τ') :
    SubtypeTF D Δ Γ ∅ τ τ' ∧ SubtypeTF D Δ Γ ∅ τ' τ := by
  cases h with | invariant h₀ h₁ => exact ⟨h₀, h₁⟩

private theorem SubtypeVTF.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value}
    (h : SubtypeTF D Δ Γ ∅ τ τ') (h' : SubtypeTF D Δ Γ ∅ τ' τ) :
    SubtypeVTF D Δ Γ p τ τ' := by
  cases p
  · exact .covariant h
  · exact .contravariant h'
  · exact .invariant h h'

private theorem SubtypeVTF.refl_self {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ : Value} : SubtypeVTF D Δ Γ p τ τ :=
  SubtypeVTF.of_both (.refl rfl) (.refl rfl)

private theorem SubtypeVTF.botV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (hc : Compat D a b) :
    SubtypeVTF D Δ Γ p (.bot a) (.bot b) :=
  SubtypeVTF.of_both
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl hc)))
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl (Compat.symm hc))))

private theorem SubtypeVTF.boxV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Value} (h : SubtypeVTF D Δ Γ p τ τ') :
    SubtypeVTF D Δ Γ p (.box τ) (.box τ') := by
  cases p
  · exact .covariant (.box rfl rfl h.out_cov)
  · exact .contravariant (.box rfl rfl h.out_contra)
  · exact .invariant (.box rfl rfl h.out_inv.1) (.box rfl rfl h.out_inv.2)

private theorem SubtypeVTF.tupleV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), SubtypeVTF D Δ Γ p τs[i] τs'[i]) :
    SubtypeVTF D Δ Γ p (.tuple τs) (.tuple τs') := by
  cases p
  · exact .covariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_cov)
  · exact .contravariant
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_contra)
  · exact .invariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_inv.1)
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_inv.2)

private theorem SubtypeVTF.mutBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hlft : LftComp Γ p α β)
    (hp : SubtypeVTF D Δ Γ p.reverse τ_p τ'_p)
    (hc : SubtypeVTF D Δ Γ p τ_c τ'_c) :
    SubtypeVTF D Δ Γ p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.out_contra hc.out_cov)
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.out_cov hc.out_contra)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.out_inv.2 hc.out_inv.1)
      (.mutBorrow rfl rfl hlft.1 hp.out_inv.1 hc.out_inv.2)

private theorem SubtypeVTF.shrBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p α β) (h : SharedSubtypeV D Δ Γ p τ τ') :
    SubtypeVTF D Δ Γ p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p
  · exact .covariant (.shrBorrow rfl rfl hlft h.out_cov)
  · exact .contravariant (.shrBorrow rfl rfl hlft h.out_contra)
  · exact .invariant (.shrBorrow rfl rfl hlft.2 h.out_inv.1)
      (.shrBorrow rfl rfl hlft.1 h.out_inv.2)

private theorem SubtypeVTF.mutLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeVTF D Δ Γ p τ τ') :
    SubtypeVTF D Δ Γ p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p
  · exact .covariant (.mutLoan rfl rfl hlft h.out_cov)
  · exact .contravariant (.mutLoan rfl rfl hlft h.out_contra)
  · exact .invariant (.mutLoan rfl rfl hlft.1 h.out_inv.1)
      (.mutLoan rfl rfl hlft.2 h.out_inv.2)

private theorem SubtypeVTF.shrLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeVTF D Δ Γ p τ τ') :
    SubtypeVTF D Δ Γ p (.shrLoan α τ) (.shrLoan β τ') := by
  /- `Subtype-SharedLoan` recurses under the *target*'s shared loan, so its
     premise sits at `insert β ∅`; `SubtypeTF.of_empty_alpha` puts it there. -/
  cases p
  · exact .covariant (.shrLoan rfl rfl hlft h.out_cov.of_empty_alpha)
  · exact .contravariant (.shrLoan rfl rfl hlft h.out_contra.of_empty_alpha)
  · exact .invariant (.shrLoan rfl rfl hlft.1 h.out_inv.1.of_empty_alpha)
      (.shrLoan rfl rfl hlft.2 h.out_inv.2.of_empty_alpha)

private theorem SubtypeVTF.adt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {U_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (p.compose (U_d.lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVTF D Δ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j]) :
    SubtypeVTF D Δ Γ p (.adt U αs τs) (.adt U αs' τs') := by
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hα hlenτ hτ)
  · refine .contravariant (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_)
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact SubtypeVTF.of_reverse (hτ j (by omega))
  · refine .invariant (.adt rfl rfl hd hlenα ?_ hlenτ ?_)
      (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_)
    · exact fun i hi => LftComp.of_le Variance.le_invariant (hα i hi)
    · exact fun j hj => SubtypeVTF.of_le Variance.le_invariant (hτ j hj)
    · exact fun i hi =>
        LftComp.of_reverse (p := U_d.lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
    · exact fun j hj =>
        SubtypeVTF.of_reverse (p := U_d.tyVarVariance j)
          (SubtypeVTF.of_le Variance.le_invariant (hτ j (by omega)))

private theorem SubtypeVTF.consV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {n : Nat} {αs αs' : List (Option Lifetime)}
    {τs τs' υs υs' : List Value}
    (hadt : SubtypeVTF D Δ Γ p (.adt U αs τs) (.adt U αs' τs'))
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SubtypeVTF D Δ Γ p υs[k] υs'[k]) :
    SubtypeVTF D Δ Γ p (.cons U n αs τs υs) (.cons U n αs' τs' υs') := by
  cases p
  · exact .covariant
      (.cons rfl rfl hadt.out_cov hlen fun k hk => (h k hk).out_cov)
  · exact .contravariant
      (.cons rfl rfl hadt.out_contra hlen.symm fun k hk => (h k (by omega)).out_contra)
  · exact .invariant
      (.cons rfl rfl hadt.out_inv.1 hlen fun k hk => (h k hk).out_inv.1)
      (.cons rfl rfl hadt.out_inv.2 hlen.symm fun k hk => (h k (by omega)).out_inv.2)

/-- Equal shapes of two argument lists related pointwise by `SubtypeVTF`. -/
private theorem SubtypeVTF.map_shape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ps : Nat → Variance} {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVTF D Δ Γ (ps j) τs[j] (τs'[j]'(by omega))) :
    τs.map Value.shape = τs'.map Value.shape := by
  refine List.ext_getElem (by simp [hlen]) (fun i h₀ h₁ => ?_)
  simp only [List.length_map] at h₀ h₁
  simp only [List.getElem_map]
  exact (hτ i h₀).toSubtypeV.toShape

/-! ### The trans-free declared-field-type transport

`WfVariance.substDeclTF` is the trans-free twin of `WfVariance.substDecl`
(`BC/Proofs/Variance.lean`). It is a **pure congruence over the declared type
`f`**: structural recursion on the `WfVariance` derivation, emitting a
`SubtypeVTF` congruence rule at every node and returning the header
type-argument premise at a `.var` leaf. It never uses `Subtype-Trans` — no
composition happens here — so it does not depend on `SubtypeTF.trans`. -/
private theorem WfVariance.substDeclTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) :
    ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      τs.map Value.shape = τs'.map Value.shape →
      (∀ l (hl : l < T_d.lifetimes.length),
        LftComp Γ (T_d.lifetimes[l]).variance
          (T_d.lftArg αs (T_d.lifetimes[l]).name)
          (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
      (∀ j (hj : j < T_d.typeVars.length),
        SubtypeVTF D Δ Γ (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))) →
      (∀ j (hj : j < T_d.typeVars.length),
        SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
          ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))) →
      shared = false →
      SubstWfOk D T_d Δ τs τs' →
      τ.WellFormed D T_d.boundTyVarCtx →
      τ.ArityOk D →
      SubtypeVTF D Δ Γ p (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs') := by
  induction h with
  | lit heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ hok hwfτ haτ
      simp only [Value.substDecl]
      exact SubtypeVTF.refl_self
  | bot heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ hok hwfτ haτ
      rw [Value.WellFormed.bot_iff] at hwfτ
      simp only [Value.substDecl]
      exact SubtypeVTF.botV (Value.compat_substDecl hok hwfτ haτ)
  | @var _ _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      intro _ _ _ _ _ _ hτ _ _ hok hwfτ haτ
      simp only [Value.substDecl]
      exact SubtypeVTF.of_le hle (hτ i hi)
  | @tuple _ _ _ _ vs heq _ ih =>
      subst heq
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ
      rw [Value.WellFormed.tuple_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.substDecl]
      refine SubtypeVTF.tupleV (by simp) ?_
      intro i hi
      have hi' : i < vs.length := by simpa using hi
      simp only [List.getElem_map]
      exact ih i hi' hs hα hτ hτsh hsh hok (hwfτ vs[i] (List.getElem_mem hi'))
        (haτ.get i hi')
  | @box _ _ _ _ v₀ heq _ ih =>
      subst heq
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ
      simp only [Value.substDecl]
      rw [Value.WellFormed.box_iff] at hwfτ
      exact SubtypeVTF.boxV (ih hs hα hτ hτsh hsh hok hwfτ haτ)
  | @mutBorrow _ _ _ _ α τ_p τ_c i hi heq hname hle _ _ ihp ihc =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.mutBorrow_iff] at hwfτ
      exact SubtypeVTF.mutBorrowV (LftComp.of_le hle (hα i hi))
        (ihp hsh hs hα hτ hτsh hsh hok hwfτ.2.1 haτ.1)
        (ihc hs hα hτ hτsh hsh hok hwfτ.2.2 haτ.2)
  | @shrBorrow _ _ _ _ α τ₀ i hi heq hname hle hwf _ =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hτsh _ hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.shrBorrow_iff] at hwfτ
      exact SubtypeVTF.shrBorrowV (LftComp.of_le hle (hα i hi))
        (hwf.substDeclShared hs hα hτsh hok hwfτ haτ)
  | @mutLoan _ _ _ _ α τ₀ i hi heq hname hle _ ih =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.mutLoan_iff] at hwfτ
      exact SubtypeVTF.mutLoanV (LftComp.of_le hle (hα i hi))
        (ih hs hα hτ hτsh hsh hok hwfτ haτ)
  | @shrLoanRegular _ _ _ α τ₀ i hi heq hname hle _ ih =>
      subst heq; subst hname
      intro _ _ _ _ hs hα hτ hτsh _ hok hwfτ haτ
      simp only [Value.substDecl, Option.bind_some]
      rw [Value.WellFormed.shrLoan_iff] at hwfτ
      exact SubtypeVTF.shrLoanV (LftComp.of_le hle (hα i hi))
        (ih hs hα hτ hτsh rfl hok hwfτ haτ)
  | @shrLoanShared _ _ _ α τ₀ heq _ _ =>
      intro _ _ _ _ _ _ _ _ hsh hok hwfτ haτ
      exact absurd hsh (by simp)
  | @adt shared p T_d _ U U_d as ts heq hd _ hlftarg _ _ ihf =>
      subst heq
      intro αs αs' τs τs' hs hα hτ hτsh hsh hok hwfτ haτ
      rw [Value.WellFormed.adt_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      obtain ⟨_, _, _, haτ⟩ := haτ
      simp only [Value.substDecl]
      refine SubtypeVTF.adt hd (by simp) ?_ (by simp) ?_
      · intro i hi
        simp only [List.length_map] at hi
        obtain ⟨l, hl, hasi, hlei⟩ := hlftarg i hi
        simp only [List.getElem_map, hasi, Option.bind_some]
        exact LftComp.of_le hlei (hα l hl)
      · intro j hj
        have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        exact ihf j hj' hs hα hτ hτsh hsh hok (hwfτ.2 ts[j] (List.getElem_mem hj'))
          (haτ.get j hj')
  | @cons _ _ _ _ _ _ _ _ _ heq _ _ ihadt ihf =>
      subst heq
      intro _ _ _ _ hs hα hτ hτsh hsh hok hwfτ haτ
      rw [Value.WellFormed.cons_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      obtain ⟨U_d, hd, hlend, haτs, haυs⟩ := haτ
      simp only [Value.substDecl] at ihadt ⊢
      refine SubtypeVTF.consV
        (ihadt hs hα hτ hτsh hsh hok hwfτ.1 ⟨U_d, hd, hlend, haτs⟩) (by simp) ?_
      intro k hk
      simp only [List.getElem_map]
      exact ihf k (by simpa using hk) hs hα hτ hτsh hsh hok
        (hwfτ.2.2 _ (List.getElem_mem (by simpa using hk)))
        (haυs.get k (by simpa using hk))

/-- `Subtype-Bot` composes onto the right of any base derivation: its
    `Forgettable` premise on the (intermediate) source transports backward along
    the base via `Forgettable.of_subtype`, and its `Compat` premise composes. -/
private theorem SubtypeTF.bot_comp {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {x y τ_b : Value} (hD : D.WellFormed) (hwf : x.WellFormed D Δ)
    (hbase : SubtypeTF D Δ Γ Α x y) (hf : Forgettable D Δ Γ Α false y)
    (hc : Compat D τ_b y) : SubtypeTF D Δ Γ Α x (.bot τ_b) :=
  .bot rfl rfl (Forgettable.of_subtype hD hwf hbase.toSubtype hf)
    (Compat.trans hc (hbase.toCompat hD hwf).symm)

/-- `Subtype-MutableBorrow-Dead-Right` composes onto the right of any base. -/
private theorem SubtypeTF.mutBorrowDeadRight_comp {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {x y : Value} {α : Option Lifetime} {τ_p τ_c : Value}
    (hD : D.WellFormed) (hwf : x.WellFormed D Δ) (hbase : SubtypeTF D Δ Γ Α x y)
    (hdead : LftDead Γ α) (hf : Forgettable D Δ Γ Α false y)
    (hpc : Compat D τ_p τ_c) (hc : Compat D y (.mutBorrow α τ_p τ_c)) :
    SubtypeTF D Δ Γ Α x (.mutBorrow α τ_p τ_c) :=
  .mutBorrowDeadRight rfl hdead (Forgettable.of_subtype hD hwf hbase.toSubtype hf)
    hpc (Compat.trans (hbase.toCompat hD hwf) hc)

/-- `Subtype-SharedBorrow-Dead-Right` composes onto the right of any base. -/
private theorem SubtypeTF.shrBorrowDeadRight_comp {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {x y : Value} {α : Option Lifetime} {τ : Value}
    (hD : D.WellFormed) (hwf : x.WellFormed D Δ) (hbase : SubtypeTF D Δ Γ Α x y)
    (hdead : LftDead Γ α) (hf : Forgettable D Δ Γ Α false y)
    (hc : Compat D y (.shrBorrow α τ)) :
    SubtypeTF D Δ Γ Α x (.shrBorrow α τ) :=
  .shrBorrowDeadRight rfl hdead (Forgettable.of_subtype hD hwf hbase.toSubtype hf)
    (Compat.trans (hbase.toCompat hD hwf) hc)

/-- Trans-free positional-to-binder bridge, mirror of `TypeDecl.tyArg_bridge`. -/
private theorem TypeDecl.tyArg_bridgeTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ j (hj : j < T_d.typeVars.length),
      SubtypeVTF D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
          (.var (T_d.typeVars[j]).name)) := by
  intro j hj
  rw [TypeDecl.tyArg_getElem hnd hj, TypeDecl.tyArg_getElem hnd hj,
    ← TypeDecl.tyVarVariance_getElem hj]
  by_cases hlt : j < τs.length
  · rw [List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show j < τs'.length by omega)]
    exact hτ j hlt
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (show τs'.length ≤ j by omega)]
    exact SubtypeVTF.refl_self

/-- **The trans-free declared-field-type transport, positional form.**  Mirror of
    `TypeDecl.fieldTypes_subtype`, built from `WfVariance.substDeclTF`, so it
    stays entirely trans-free. This is what the `Cons-Adt`/`Adt-Struct`
    first-rule cases of `SubtypeTF.trans` compose with their own field IHs. -/
private theorem TypeDecl.fieldTypes_subtypeTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hcons : T_d.Consistent) (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      SubtypeTF D Δ Γ ∅ (T_d.fieldTypes n αs τs)[k]
        ((T_d.fieldTypes n αs' τs')[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hshape : τs.map Value.shape = τs'.map Value.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toSubtypeV.toShape
  intro k hk
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨[]⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hwf : WfVariance D false .covariant T_d ((T_d.ctor n).fields[k]'hk) :=
    hvar _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk)
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.boundTyVarCtx :=
    hctors _ (TypeDecl.ctor_mem hn) k hk
  exact (hwf.substDeclTF hshape
    (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα)
    (TypeDecl.tyArg_bridgeTF hcons.2.2.2.2.1 hlenτ hτ)
    (TypeDecl.tyArg_bridgeShared hcons.2.2.2.2.1 hlenτ (fun j hj =>
      (hτ j hj).toSubtypeV.toShared hok.decls (hok.args _ (List.getElem_mem hj))))
    rfl hok hwff
    (Value.WellFormed.arityOk hwff)).out_cov

/-! ### The fused trans-free substitution transport

`SubtypeTF.substDeclTrans` composes an ADT header's variance transport onto one
side of an arbitrary partner derivation, by structural recursion on the
*partner*. It is the trans-free twin of `Subtype.substDeclTrans`
(`BC/Proofs/SubtypeTransport.lean`), but — mirroring `SharedSubtype.substDeclTrans`
(`BC/Proofs/VarianceTransport.lean`) — carries only the four directional clauses,
never the two-instantiation second component. It **never** calls
`SubtypeTF.trans`, so the `Subtype-Adt` cross-instantiation sub-branches close
without circularity.

`SubstHdrTF` is the header bundle it recurses under: the shared `SubstHdr` (reused
for the `Subtype-SharedBorrow` inner, and for `Compat`/shape/well-formedness
facts) together with the four directional `SubtypeTF` type-argument transports. -/

/-- The declared type-argument slot at binder position `j`, trans-free copy of
    `tyD`/`tyDT`. -/
def tyDTF (T_d : TypeDecl) (τs : List Value) (j : Nat)
    (hj : j < T_d.typeVars.length) : Value :=
  (T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)

/-- Header data relating the two instantiations `(αs, τs)` and `(αs', τs')` of
    `T_d`, trans-free version: the shared `SubstHdr` plus the four directional
    `SubtypeTF` type-argument transports. -/
structure SubstHdrTF (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) : Prop where
  shared : SubstHdr D Δ Γ T_d αs αs' τs τs'
  post : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α w (tyDTF T_d τs j hj) →
      SubtypeTF D Δ Γ' Α w (tyDTF T_d τs' j hj)
  postRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α w (tyDTF T_d τs' j hj) →
      SubtypeTF D Δ Γ' Α w (tyDTF T_d τs j hj)
  pre : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α (tyDTF T_d τs' j hj) w →
      SubtypeTF D Δ Γ' Α (tyDTF T_d τs j hj) w
  preRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeTF D Δ Γ' Α (tyDTF T_d τs j hj) w →
      SubtypeTF D Δ Γ' Α (tyDTF T_d τs' j hj) w

/-- The header's lifetime comparison at binder position `i`. -/
private theorem SubstHdrTF.lftAt {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ' q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  hdr.shared.lftAt hΓ hi hq

/-- The two instantiations of any well-formed declared type are compatible. -/
private theorem SubstHdrTF.compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    Compat D (g.substDecl T_d αs τs) (g.substDecl T_d αs' τs') :=
  hdr.shared.compat hg

/-- Either instantiation of a well-formed declared type is well formed. -/
private theorem SubstHdrTF.wfInst {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    (g.substDecl T_d αs τs).WellFormed D Δ :=
  hdr.shared.wfInst hg

/-- The second instantiation of a well-formed declared type is well formed. -/
private theorem SubstHdrTF.wfInst' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    (g.substDecl T_d αs' τs').WellFormed D Δ :=
  hdr.shared.wfInst' hg

/-- The raw variance-indexed type-argument transport at binder position `j`. -/
private theorem SubstHdrTF.tyV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') :
    ∀ j (hj : j < T_d.typeVars.length),
      SubtypeVTF D Δ Γ (T_d.typeVars[j]).variance
        (tyDTF T_d τs j hj) (tyDTF T_d τs' j hj) := by
  intro j hj
  cases hv : (T_d.typeVars[j]).variance with
  | covariant =>
      exact .covariant
        (hdr.post j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
  | contravariant =>
      exact .contravariant
        (hdr.preRev j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
  | invariant =>
      exact .invariant
        (hdr.post j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))
        (hdr.postRev j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))

/-- The header's own variance transport: the two instantiations of a
    well-varianced declared type are related at the polarity `p`. This is
    `WfVariance.substDeclTF` fed the header premises. -/
private theorem SubstHdrTF.transport {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {f : Value} (hf : WfDeclTy D false p T_d f) :
    SubtypeVTF D Δ Γ' p (f.substDecl T_d αs τs) (f.substDecl T_d αs' τs') :=
  hf.variance.substDeclTF hdr.shared.shape
    (fun l hl => (hdr.shared.lft l hl).mono hΓ)
    (fun j hj => (hdr.tyV j hj).mono hΓ)
    (fun j hj => (hdr.shared.tyV j hj).mono hΓ)
    rfl hdr.shared.wf hf.wf hf.arity

/-- The `f = .var a` case of the transport: no recursion, the composed header
    hypotheses are exactly the four statements. -/
private theorem SubstHdrTF.varTrans {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {a : String} (hf : WfDeclTy D false p T_d (.var a))
    {Α : LftSet} {v w : Value} (d : SubtypeTF D Δ Γ' Α v w) :
    (.covariant ≤ p → w = (Value.var a).substDecl T_d αs τs →
       SubtypeTF D Δ Γ' Α v ((Value.var a).substDecl T_d αs' τs')) ∧
    (.contravariant ≤ p → w = (Value.var a).substDecl T_d αs' τs' →
       SubtypeTF D Δ Γ' Α v ((Value.var a).substDecl T_d αs τs)) ∧
    (.covariant ≤ p → v = (Value.var a).substDecl T_d αs' τs' →
       SubtypeTF D Δ Γ' Α ((Value.var a).substDecl T_d αs τs) w) ∧
    (.contravariant ≤ p → v = (Value.var a).substDecl T_d αs τs →
       SubtypeTF D Δ Γ' Α ((Value.var a).substDecl T_d αs' τs') w) := by
  cases hf.variance with
  | @var _ _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option Lifetime)) (ρs : List Value),
          (Value.var a).substDecl T_d βs ρs = tyDTF T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDTF, hname]
      simp only [hsub]
      exact ⟨fun hp he => hdr.post i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.postRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.pre i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.preRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d)⟩
  | _ => simp only [reduceCtorEq] at *

/-- **Building the trans-free header from positional premises**, mirror of
    `SubstHdr.ofPositional`: the four directional transports are supplied at the
    argument positions and lifted to binder positions; out-of-range positions
    receive `.var` on both sides where all four transports are the identity. -/
private theorem SubstHdrTF.ofPositional {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    (hndt : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (shared : SubstHdr D Δ Γ T_d αs αs' τs τs')
    (hlenτ : τs.length = τs'.length)
    (hpost : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        SubtypeTF D Δ Γ' Α w τs[j] → SubtypeTF D Δ Γ' Α w (τs'[j]'(by omega)))
    (hpostRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        SubtypeTF D Δ Γ' Α w (τs'[j]'(by omega)) → SubtypeTF D Δ Γ' Α w τs[j])
    (hpre : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        SubtypeTF D Δ Γ' Α (τs'[j]'(by omega)) w → SubtypeTF D Δ Γ' Α τs[j] w)
    (hpreRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        SubtypeTF D Δ Γ' Α τs[j] w → SubtypeTF D Δ Γ' Α (τs'[j]'(by omega)) w) :
    SubstHdrTF D Δ Γ T_d αs αs' τs τs' := by
  have hin : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      tyDTF T_d τs j hj = τs[j] ∧ tyDTF T_d τs' j hj = τs'[j]'(by omega) := by
    intro j hj hlt
    constructor
    · simp only [tyDTF, TypeDecl.tyArg_getElem hndt hj, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    · simp only [tyDTF, TypeDecl.tyArg_getElem hndt hj,
        List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some]
  have hout : ∀ j (hj : j < T_d.typeVars.length), ¬ j < τs.length →
      tyDTF T_d τs j hj = tyDTF T_d τs' j hj := by
    intro j hj hlt
    have h₁ : τs[j]? = none := List.getElem?_eq_none (by omega)
    have h₂ : τs'[j]? = none := List.getElem?_eq_none (by omega)
    simp only [tyDTF, TypeDecl.tyArg_getElem hndt hj, h₁, h₂]
  have hvar : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      (T_d.typeVars[j]).variance = T_d.tyVarVariance j :=
    fun j hj _ => (TypeDecl.tyVarVariance_getElem hj).symm
  refine ⟨shared, ?_, ?_, ?_, ?_⟩
  · intro j hj hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hpost j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [← hout j hj hlt]; exact h
  · intro j hj hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hpostRev j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hpre j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hpreRev j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [← hout j hj hlt]; exact h

/-- **The fused trans-free substitution transport.**  Composes an ADT header's
    variance transport onto one side of an arbitrary partner derivation, by
    structural recursion on the *partner*. Trans-free twin of
    `Subtype.substDeclTrans`, carrying only the four directional clauses (as
    `SharedSubtype.substDeclTrans` does), never `SubtypeTF.trans`. The
    `Subtype-Bot`/`-*-Dead-Right`/`-MutableLoan-Right` cases transport their
    `Forgettable` premise with `Forgettable.of_subtype`; `Subtype-SharedBorrow`
    reuses `SharedSubtype.substDeclTrans` on its shared inner. -/
private theorem SubtypeTF.substDeclTrans {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrTF D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {Α : LftSet} {v₀ w₀ : Value} (d : SubtypeTF D Δ Γ₀ Α v₀ w₀) :
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
      (.covariant ≤ p → w₀ = f.substDecl T_d αs τs →
         SubtypeTF D Δ Γ₀ Α v₀ (f.substDecl T_d αs' τs')) ∧
      (.contravariant ≤ p → w₀ = f.substDecl T_d αs' τs' →
         SubtypeTF D Δ Γ₀ Α v₀ (f.substDecl T_d αs τs)) ∧
      (.covariant ≤ p → v₀ = f.substDecl T_d αs' τs' →
         SubtypeTF D Δ Γ₀ Α (f.substDecl T_d αs τs) w₀) ∧
      (.contravariant ≤ p → v₀ = f.substDecl T_d αs τs →
         SubtypeTF D Δ Γ₀ Α (f.substDecl T_d αs' τs') w₀) := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ' Α v w _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
        (.covariant ≤ p → w = f.substDecl T_d αs τs →
           SubtypeTF D Δ Γ' Α v (f.substDecl T_d αs' τs')) ∧
        (.contravariant ≤ p → w = f.substDecl T_d αs' τs' →
           SubtypeTF D Δ Γ' Α v (f.substDecl T_d αs τs)) ∧
        (.covariant ≤ p → v = f.substDecl T_d αs' τs' →
           SubtypeTF D Δ Γ' Α (f.substDecl T_d αs τs) w) ∧
        (.contravariant ≤ p → v = f.substDecl T_d αs τs →
           SubtypeTF D Δ Γ' Α (f.substDecl T_d αs' τs') w))
    (motive_2 := fun Γ' q a b _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
        (q ≤ p → b = f.substDecl T_d αs τs →
           SubtypeVTF D Δ Γ' q a (f.substDecl T_d αs' τs')) ∧
        (q.reverse ≤ p → b = f.substDecl T_d αs' τs' →
           SubtypeVTF D Δ Γ' q a (f.substDecl T_d αs τs)) ∧
        (q ≤ p → a = f.substDecl T_d αs' τs' →
           SubtypeVTF D Δ Γ' q (f.substDecl T_d αs τs) b) ∧
        (q.reverse ≤ p → a = f.substDecl T_d αs τs →
           SubtypeVTF D Δ Γ' q (f.substDecl T_d αs' τs') b))
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant d
  case refl =>
      intro Γ' Α₀ v w he₀ hΓ p f hf
      subst he₀
      exact ⟨fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov.of_empty_alpha,
        fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra.of_empty_alpha,
        fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov.of_empty_alpha,
        fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra.of_empty_alpha⟩
  case mutBorrow =>
      intro Γ' Α₀ v w α β τp τ'p τc τ'c he0 he1 hle hprom hcur ihp ihc hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutBorrow he0 he1 hle hprom hcur
      subst he0; subst he1
      cases f with
      | mutBorrow γ gp gc =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutBorrow_inv
          have hgp := hf.mutBorrow_inv_promise
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hcov hp) (hβ ▸ hle))
              ((ihp hΓ hgp).2.2.2 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).1 hp hgce)
          · injection he with hβ hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).2.1 hp hgce)
          · injection he with hα hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).2.2.1 hp hgce)
          · injection he with hα hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).2.2.2 hp hgce)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case shrBorrow =>
      intro Γ' Α₀ v w α β τ τ' he0 he1 hle hss hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrBorrow he0 he1 hle hss
      subst he0; subst he1
      cases f with
      | shrBorrow γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrBorrow_inv
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hst := SharedSubtype.substDeclTrans hD hdr.shared hss hΓ hg
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hge
            exact .shrBorrow rfl rfl (LftLe.trans (hcov hp) (hβ ▸ hle)) (hst.1 hp hge)
          · injection he with hβ hge
            exact .shrBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle)) (hst.2.1 hp hge)
          · injection he with hα hge
            exact .shrBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp)) (hst.2.2.1 hp hge)
          · injection he with hα hge
            exact .shrBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp)) (hst.2.2.2 hp hge)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case mutLoan =>
      intro Γ' Α₀ v w α β τ τ' he0 he1 hle hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutLoan he0 he1 hle hs
      subst he0; subst he1
      cases f with
      | mutLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
          have hfwd : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          have hbwd : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hge
            exact .mutLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hfwd hp)) ((ih hΓ hg).1 hp hge)
          · injection he with hβ hge
            exact .mutLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hbwd hp)) ((ih hΓ hg).2.1 hp hge)
          · injection he with hα hge
            exact .mutLoan rfl rfl (LftLe.trans (hfwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.1 hp hge)
          · injection he with hα hge
            exact .mutLoan rfl rfl (LftLe.trans (hbwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.2 hp hge)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case shrLoan =>
      intro Γ' Α₀ v w α β τ τ' he0 he1 hle hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrLoan he0 he1 hle hs
      subst he0; subst he1
      cases f with
      | shrLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
          have hfwd : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          have hbwd : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hge
            exact .shrLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hfwd hp))
              (((ih hΓ hg).1 hp hge).relax_insert (LftLe.trans (LftLe.refl hβ) (hfwd hp)))
          · injection he with hβ hge
            exact .shrLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hbwd hp))
              (((ih hΓ hg).2.1 hp hge).relax_insert (LftLe.trans (LftLe.refl hβ) (hbwd hp)))
          · injection he with hα hge
            exact .shrLoan rfl rfl (LftLe.trans (hfwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.1 hp hge)
          · injection he with hα hge
            exact .shrLoan rfl rfl (LftLe.trans (hbwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.2 hp hge)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case shrLoanSubsumed =>
      /- The target is the inner type itself, so — exactly as in
         `Subtype-SharedLoan-Dead-Left` — the source keeps its shared loan and
         `Subtype-SharedLoan-Subsumed` is re-applied at the transported source
         lifetime, which is still below the same witness `β? ∈ Α`. -/
      intro Γ' Α₀ v w α β τ τ' he0 he1 hmem hle hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrLoanSubsumed he0 he1 hmem hle hs
      subst he0; subst he1
      refine ⟨fun hp he => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).1 hp he),
        fun hp he => .shrLoanSubsumed rfl rfl hmem hle ((ih hΓ hf).2.1 hp he), ?_, ?_⟩
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))
                (hα ▸ hle))
              ((ih hΓ hg).2.2.1 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .shrLoanSubsumed rfl rfl hmem
              (LftLe.trans
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))
                (hα ▸ hle))
              ((ih hΓ hg).2.2.2 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case box =>
      intro Γ' Α₀ v w τ τ' he0 he1 hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .box he0 he1 hs
      subst he0; subst he1
      cases f with
      | box g =>
          have hg := hf.box_inv
          simp only [Value.substDecl]
          exact ⟨fun hp he => .box rfl rfl ((ih hΓ hg).1 hp (by injection he)),
            fun hp he => .box rfl rfl ((ih hΓ hg).2.1 hp (by injection he)),
            fun hp he => .box rfl rfl ((ih hΓ hg).2.2.1 hp (by injection he)),
            fun hp he => .box rfl rfl ((ih hΓ hg).2.2.2 hp (by injection he))⟩
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case tuple =>
      intro Γ' Α₀ v w as bs he0 he1 hlen hss ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .tuple he0 he1 hlen hss
      subst he0; subst he1
      cases f with
      | tuple gs =>
          have hg := hf.tuple_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).1 hp (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).2.1 hp (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.2 hp
              (by simp only [List.getElem_map])
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case bot =>
      intro Γ' Α₀ v w τ τb he0 he1 hforget hcompat hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .bot he0 he1 hforget hcompat
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he => .bot rfl rfl
          (Forgettable.of_subtype hD (hdr.wfInst hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans (he ▸ hcompat) ((hdr.compat hf.wf).symm)),
        fun hp he => .bot rfl rfl
          (Forgettable.of_subtype hD (hdr.wfInst' hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans (he ▸ hcompat) (hdr.compat hf.wf))⟩
      · intro hp he
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans ((hdr.compat (Value.WellFormed.bot_iff.mp hf.wf)).symm) (hg ▸ hcompat))
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans (hdr.compat (Value.WellFormed.bot_iff.mp hf.wf)) (hg ▸ hcompat))
        | _ => simp [Value.substDecl] at he
  case mutBorrowDeadRight =>
      intro Γ' Α₀ v w α τp τc he1 hd hforget hpc hc hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutBorrowDeadRight he1 hd hforget hpc hc
      subst he1
      refine ⟨?_, ?_,
        fun hp he => .mutBorrowDeadRight rfl hd
          (Forgettable.of_subtype hD (hdr.wfInst hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget)) hpc
          (Compat.trans (hdr.compat hf.wf) (he ▸ hc)),
        fun hp he => .mutBorrowDeadRight rfl hd
          (Forgettable.of_subtype hD (hdr.wfInst' hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget)) hpc
          (Compat.trans ((hdr.compat hf.wf).symm) (he ▸ hc))⟩
      · intro hp he
        cases f with
        | mutBorrow γ gp gc =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.mutBorrow_inv
            have hcv := Compat.trans (he ▸ hc) (hdr.compat hf.wf)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα hgp hgc
            subst hgp; subst hgc
            exact .mutBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget
              (Compat.trans ((hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf.wf).2.1).symm)
                (Compat.trans hpc (hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf.wf).2.2))) hcv
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutBorrow γ gp gc =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.mutBorrow_inv
            have hcv := Compat.trans (he ▸ hc) ((hdr.compat hf.wf).symm)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα hgp hgc
            subst hgp; subst hgc
            exact .mutBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget
              (Compat.trans (hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf.wf).2.1)
                (Compat.trans hpc ((hdr.compat (Value.WellFormed.mutBorrow_iff.mp hf.wf).2.2).symm))) hcv
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case shrBorrowDeadRight =>
      intro Γ' Α₀ v w α τ he1 hd hforget hc hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrBorrowDeadRight he1 hd hforget hc
      subst he1
      refine ⟨?_, ?_,
        fun hp he => .shrBorrowDeadRight rfl hd
          (Forgettable.of_subtype hD (hdr.wfInst hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans (hdr.compat hf.wf) (he ▸ hc)),
        fun hp he => .shrBorrowDeadRight rfl hd
          (Forgettable.of_subtype hD (hdr.wfInst' hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget))
          (Compat.trans ((hdr.compat hf.wf).symm) (he ▸ hc))⟩
      · intro hp he
        cases f with
        | shrBorrow γ g =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.shrBorrow_inv
            have hcv := Compat.trans (he ▸ hc) (hdr.compat hf.wf)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα _
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget hcv
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrBorrow γ g =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.shrBorrow_inv
            have hcv := Compat.trans (he ▸ hc) ((hdr.compat hf.wf).symm)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα _
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget hcv
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case mutLoanDeadLeft =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hd hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨fun hp he => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he),
        fun hp he => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he), ?_, ?_⟩
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case shrLoanDeadLeft =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hd hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨fun hp he => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he),
        fun hp he => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he), ?_, ?_⟩
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case mutLoanRight =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs hforget ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutLoanRight he0 he1 hs hforget
      subst he0; subst he1
      have hkill : Ctx.Le Γ (Γ'.kill α) := Ctx.Le.trans hΓ (Ctx.Le.kill_self Γ' α)
      refine ⟨?_, ?_,
        fun hp he => .mutLoanRight rfl rfl ((ih hkill hf).2.2.1 hp he)
          (Forgettable.of_subtype hD (hdr.wfInst hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_cov.toSubtype.of_empty_alpha (he ▸ hforget)),
        fun hp he => .mutLoanRight rfl rfl ((ih hkill hf).2.2.2 hp he)
          (Forgettable.of_subtype hD (hdr.wfInst' hf.wf)
            ((hdr.transport hΓ hf).of_le hp).out_contra.toSubtype.of_empty_alpha (he ▸ hforget))⟩
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ'
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).1 hp hτ').mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
              hforget
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ'
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).2.1 hp hτ').mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
              hforget
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case mutLoanSame =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .mutLoanSame he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he => .mutLoanSame rfl rfl ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .mutLoanSame rfl rfl ((ih hΓ hf).2.2.2 hp he)⟩
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with _ hτ'
            exact .mutLoanSame rfl rfl ((ih hΓ hg).1 hp hτ')
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with _ hτ'
            exact .mutLoanSame rfl rfl ((ih hΓ hg).2.1 hp hτ')
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case shrLoanRight =>
      intro Γ' Α₀ v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .shrLoanRight he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.2 hp he)⟩
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα' hτ'
            exact .shrLoanRight rfl rfl
              (((ih hΓ hg).1 hp hτ').relax_insert (LftLe.trans (LftLe.refl hα')
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα' hτ'
            exact .shrLoanRight rfl rfl
              (((ih hΓ hg).2.1 hp hτ').relax_insert (LftLe.trans (LftLe.refl hα')
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case adt =>
      intro Γ' Α₀ v w U U_d bs bs' σs σs' he0 he1 hd hlenb hlft hlenσ hsv ihv hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .adt he0 he1 hd hlenb hlft hlenσ hsv
      subst he0; subst he1
      cases f with
      | adt U' cs gs =>
          obtain ⟨⟨U'_d, hdU', _, _⟩, _⟩ := Value.WellFormed.adt_iff.mp hf.wf
          obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv hdU'
          have hlfwd : Variance.covariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' (U'_d.lftVariance i)
                (cs[i].bind (T_d.lftArg αs)) (cs[i].bind (T_d.lftArg αs')) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
            rw [hcli]
            exact hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp) hle)
          have hlbwd : Variance.contravariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' (U'_d.lftVariance i)
                (cs[i].bind (T_d.lftArg αs')) (cs[i].bind (T_d.lftArg αs)) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
            rw [hcli]
            exact LftComp.of_reverse
              (hdr.lftAt hΓ hl (Variance.le_trans (Variance.reverse_le_compose hp) hle))
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlfwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).1 (Variance.le_compose hp)
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlbwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).2.1 (Variance.reverse_le_compose hp)
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlfwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihv j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).2.2.1
                (Variance.le_compose hp) (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            obtain rfl := hdU'.unique hd
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl hd (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlbwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihv j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).2.2.2
                (Variance.reverse_le_compose hp) (by simp only [List.getElem_map])
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case cons =>
      intro Γ' Α₀ v w U n bs bs' σs σs' us us' he0 he1 hadtp hlenu hus ihadt ihus hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .cons he0 he1 hadtp hlenu hus
      subst he0; subst he1
      cases f with
      | cons U' n' cs gs ws =>
          obtain ⟨hfa, hfw⟩ := hf.cons_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).2.1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.2.2 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
              (by simp only [List.getElem_map])
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case consAdt =>
      intro Γ' Α₀ v w U U_d n bs bs' σs σs' us tf he0 he1 hd hadtp hn htf hlenu hus
        ihadt ihus hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .consAdt he0 he1 hd hadtp hn htf hlenu hus
      subst he0; subst he1
      refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : us.length = (U_d.fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            refine .consAdt rfl rfl hd hadt' hn
              (TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            refine (ihus k hk hΓ (WfDeclTy.fieldType_false hD hd hf (by omega))).1 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : us.length = (U_d.fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            refine .consAdt rfl rfl hd hadt' hn
              (TypeDecl.fieldTypes_substDecl hD hd (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            refine (ihus k hk hΓ (WfDeclTy.fieldType_false hD hd hf (by omega))).2.1 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .consAdt rfl rfl hd hadt' hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.2.2 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .consAdt rfl rfl hd hadt' hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case adtStruct =>
      intro Γ' Α₀ v w U U_d bs bs' σs σs' us tf he0 he1 hd hcl hhdr htf hlenu hus
        ihadt ihus hΓ p f hf
      have d : SubtypeTF D Δ Γ' Α₀ v w := .adtStruct he0 he1 hd hcl hhdr htf hlenu hus
      subst he0; subst he1
      refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .adtStruct rfl rfl hd hcl hadt' htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).1 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .adtStruct rfl rfl hd hcl hadt' htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).2.1 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).2.2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : (U_d.fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hd hcl hadt'
              (TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
              (WfDeclTy.fieldType_false hD hd hf hk)).2.2.1 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : (U_d.typeVars.length ≤ gs.length) :=
              Nat.le_of_eq (hf.adt_inv hd).2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).2.2.2 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : (U_d.fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hd hcl hadt'
              (TypeDecl.fieldTypes_substDecl hD hd (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
              (WfDeclTy.fieldType_false hD hd hf hk)).2.2.2 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case covariant =>
      intro Γ' a b _ ih hΓ p f hf
      exact ⟨fun hp he => .covariant ((ih hΓ hf).1 hp he),
        fun hp he => .covariant ((ih hΓ hf).2.1 hp he),
        fun hp he => .covariant ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .covariant ((ih hΓ hf).2.2.2 hp he)⟩
  case contravariant =>
      intro Γ' a b _ ih hΓ p f hf
      exact ⟨fun hp he => .contravariant ((ih hΓ hf).2.2.2 hp he),
        fun hp he => .contravariant ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .contravariant ((ih hΓ hf).2.1 hp he),
        fun hp he => .contravariant ((ih hΓ hf).1 hp he)⟩
  case invariant =>
      intro Γ' a b _ _ ih₀ ih₁ hΓ p f hf
      have hco : ∀ {q r : Variance}, (Variance.invariant : Variance) ≤ q → r ≤ q := by
        intro q r hq
        rw [Variance.eq_invariant_of_le hq]
        exact Variance.le_invariant
      exact ⟨fun hp he => .invariant ((ih₀ hΓ hf).1 (hco hp) he) ((ih₁ hΓ hf).2.2.2 (hco hp) he),
        fun hp he => .invariant ((ih₀ hΓ hf).2.1 (hco hp) he) ((ih₁ hΓ hf).2.2.1 (hco hp) he),
        fun hp he => .invariant ((ih₀ hΓ hf).2.2.1 (hco hp) he) ((ih₁ hΓ hf).2.1 (hco hp) he),
        fun hp he => .invariant ((ih₀ hΓ hf).2.2.2 (hco hp) he) ((ih₁ hΓ hf).1 (hco hp) he)⟩

/-- **Building a shared composition package from source well-formedness.**  The
    `SubtypeTF.trans` recursion supplies trans-free (`SubtypeVTF.Comp`) packages,
    but the shared header of `SubtypeTF.substDeclTrans`'s `Subtype-SharedBorrow`
    case needs *shared* ones; those are recovered here from `SharedSubtype.trans`
    (well-formedness of an arbitrary composed endpoint follows from
    `SharedSubtype.wellFormed_iff`). -/
private theorem SharedSubtypeV.Comp.of_wf {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {q : Variance} {a b : Value}
    (hwa : a.WellFormed D Δ) (h : SharedSubtypeV D Δ Γ q a b) :
    SharedSubtypeV.Comp D Δ Γ q a b := by
  have hwb : b.WellFormed D Δ := (h.wellFormed_iff hD).mp hwa
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq Γ' z hΓ hbz
    exact SharedSubtype.trans hD hwa (((h.of_le hq).out_cov).mono hΓ) hbz
  · intro hq Γ' w hΓ hwa'
    exact SharedSubtype.trans hD ((SharedSubtype.wellFormed_iff hD hwa').mpr hwa)
      hwa' (((h.of_le hq).out_cov).mono hΓ)
  · intro hq Γ' z hΓ haz
    exact SharedSubtype.trans hD hwb (((h.of_le hq).out_contra).mono hΓ) haz
  · intro hq Γ' w hΓ hwb'
    exact SharedSubtype.trans hD ((SharedSubtype.wellFormed_iff hD hwb').mpr hwb)
      hwb' (((h.of_le hq).out_contra).mono hΓ)

/-- Unfolding an ADT header to a constructor value strictly increases the value
    size — the same fact `SharedSubtype.trans` uses so the ADT unfold/fold
    partner analyses can re-enter the fuel induction at the header comparison. -/
private theorem sizeOf_adt_lt_cons_tf {T : String} {m n : Nat}
    {αs : List (Option Lifetime)} {τs υs : List Value}
    (h : sizeOf (Value.cons T m αs τs υs) < n + 1) :
    sizeOf (Value.adt T αs τs) < n := by
  have hpos : 0 < sizeOf υs := by
    cases υs with
    | nil => simp
    | cons a as => simp only [List.cons.sizeOf_spec]; omega
  simp only [Value.cons.sizeOf_spec, Value.adt.sizeOf_spec] at h ⊢
  omega

/-- **Cut elimination: the trans-free judgement is closed under composition.**

Modelled on `SharedSubtype.trans`. Structural recursion on the *first*
derivation via `SubtypeTF.rec`, two motives (compose-left `.1`, compose-right
`.2`), each generalised over a weakening `Ctx.Le Γ₀ Γ'` and carrying a
value-size fuel for the partner. -/
private theorem SubtypeTF.trans {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ v₂ : Value} (hD : D.WellFormed) (hw₀ : v₀.WellFormed D Δ)
    (h₀ : SubtypeTF D Δ Γ Α v₀ v₁) (h₁ : SubtypeTF D Δ Γ Α v₁ v₂) :
    SubtypeTF D Δ Γ Α v₀ v₂ := by
  have key : ∀ {Γ₀ : LftCtx} {Α₀ : LftSet} {x y : Value}, SubtypeTF D Δ Γ₀ Α₀ x y →
      x.WellFormed D Δ →
      (∀ (n : Nat) {Γ' : LftCtx} {Α' : LftSet} {z : Value}, Ctx.Le Γ₀ Γ' →
         AlphaRetarget Γ' Α₀ Α' → sizeOf z < n →
         SubtypeTF D Δ Γ' Α' y z → SubtypeTF D Δ Γ' Α' x z) ∧
      (∀ (n : Nat) {Γ' : LftCtx} {Α' : LftSet} {w : Value}, Ctx.Le Γ₀ Γ' →
         AlphaRetarget Γ' Α₀ Α' → sizeOf w < n →
         SubtypeTF D Δ Γ' Α' w x → SubtypeTF D Δ Γ' Α' w y) := by
    intro Γ₀ Α₀ x y d
    refine SubtypeTF.rec
      (motive_1 := fun Γ' Α₁ a b _ => a.WellFormed D Δ →
        (∀ (n : Nat) {Γ'' : LftCtx} {Α₂ : LftSet} {z : Value}, Ctx.Le Γ' Γ'' →
           AlphaRetarget Γ'' Α₁ Α₂ → sizeOf z < n →
           SubtypeTF D Δ Γ'' Α₂ b z → SubtypeTF D Δ Γ'' Α₂ a z) ∧
        (∀ (n : Nat) {Γ'' : LftCtx} {Α₂ : LftSet} {w : Value}, Ctx.Le Γ' Γ'' →
           AlphaRetarget Γ'' Α₁ Α₂ → sizeOf w < n →
           SubtypeTF D Δ Γ'' Α₂ w a → SubtypeTF D Δ Γ'' Α₂ w b))
      (motive_2 := fun Γ' q a b _ => a.WellFormed D Δ →
        SubtypeVTF.Comp D Δ Γ' q a b)
      ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed ?box ?tuple ?bot
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
      ?covariant ?contravariant ?invariant d
    case refl =>
        intro _ _ a b heq hwf
        subst heq
        exact ⟨fun _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h⟩
    case mutBorrow =>
        intro Γ₁ Α₁ _ _ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hlft hp hcur ihp ihc hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) :=
          .mutBorrow rfl rfl hlft hp hcur
        have hwfd := Value.WellFormed.mutBorrow_iff.mp hwf
        have ihp := ihp ((hp.wellFormed_iff hD).mpr hwfd.2.1)
        have ihc := ihc hwfd.2.2
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | mutBorrow he he' hlft' hp' hcur' =>
                  injection he with eα eτp eτc
                  subst eα; subst eτp; subst eτc; subst he'
                  exact .mutBorrow rfl rfl (LftLe.trans hlft' (hΓ.lftLe hlft))
                    (ihp.2 _ hΓ AlphaRetarget.empty (Nat.lt_succ_self _) hp')
                    (ihc.1 _ hΓ AlphaRetarget.empty (Nat.lt_succ_self _) hcur')
              | bot he he' hf hc =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf hc
              | mutBorrowDeadRight he' hdead hf hpc hc =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hpc hc
              | shrBorrowDeadRight he' hdead hf hc =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hc
              | mutLoanRight he he' hr hf =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrBorrow he _ _ _ | mutLoan he _ _ _ | shrLoan he _ _ _
              | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ | shrLoanDeadLeft he _ _ _
              | shrLoanSubsumed he _ _ _ _ =>
                  exact nomatch he
              | box he _ _ => exact nomatch he
              | adt he _ _ _ _ _ _ => exact nomatch he
              | cons he _ _ _ _ => exact nomatch he
              | consAdt he _ _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' w hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | mutBorrow he he' hlft' hp' hcur' =>
                  injection he' with eα eτp eτc
                  subst eα; subst eτp; subst eτc; subst he
                  exact .mutBorrow rfl rfl (LftLe.trans (hΓ.lftLe hlft) hlft')
                    (ihp.1 _ hΓ AlphaRetarget.empty (Nat.lt_succ_self _) hp')
                    (ihc.2 _ hΓ AlphaRetarget.empty (Nat.lt_succ_self _) hcur')
              | mutBorrowDeadRight he' hdead hf hpc hc =>
                  injection he' with eα eτp eτc
                  subst eα; subst eτp; subst eτc
                  have hwfy := (hbase.wellFormed_iff hD).mp hwf
                  exact .mutBorrowDeadRight rfl (LftDead.leDead hdead (hΓ.lftLe hlft)) hf
                    (Value.WellFormed.mutBorrow_iff.mp hwfy).1
                    (Compat.trans hc (hbase.toCompat hD hwf))
              | mutLoanDeadLeft he he' hdead hr =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanDeadLeft he he' hdead hr =>
                  subst he; subst he'
                  refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoanSubsumed he he' hmem₂ hle₂ hr =>
                  subst he; subst he'
                  refine .shrLoanSubsumed rfl rfl hmem₂ hle₂ (ihn hΓ hΑ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrBorrowDeadRight he' _ _ _ => exact nomatch he'
              | shrBorrow _ he' _ _ | mutLoan _ he' _ _ | shrLoan _ he' _ _
              | tuple _ he' _ _ | bot _ he' _ _ | mutLoanRight _ he' _ _ =>
                  exact nomatch he'
              | mutLoanSame _ he' _ | shrLoanRight _ he' _ | box _ he' _ =>
                  exact nomatch he'
              | adt _ he' _ _ _ _ _ => exact nomatch he'
              | cons _ he' _ _ _ => exact nomatch he'
              | consAdt _ he' _ _ _ _ _ _ | adtStruct _ he' _ _ _ _ _ _ =>
                  exact nomatch he'
    case shrBorrow =>
        intro Γ₁ Α₁ _ _ α β τ τ' he₀ he₁ hlft hss hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ (.shrBorrow α τ) (.shrBorrow β τ') :=
          .shrBorrow rfl rfl hlft hss
        have hwfτ := Value.WellFormed.shrBorrow_iff.mp hwf
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | shrBorrow he he' hlft' hss' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .shrBorrow rfl rfl (LftLe.trans hlft' (hΓ.lftLe hlft))
                    (SharedSubtype.trans hD hwfτ (hss.mono hΓ) hss')
              | bot he he' hf hc =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf hc
              | mutBorrowDeadRight he' hdead hf hpc hc =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hpc hc
              | shrBorrowDeadRight he' hdead hf hc =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hc
              | mutLoanRight he he' hr hf =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrow he _ _ _ _ | mutLoan he _ _ _ | shrLoan he _ _ _
              | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ | shrLoanDeadLeft he _ _ _
              | shrLoanSubsumed he _ _ _ _ =>
                  exact nomatch he
              | box he _ _ => exact nomatch he
              | adt he _ _ _ _ _ _ => exact nomatch he
              | cons he _ _ _ _ => exact nomatch he
              | consAdt he _ _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' w hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | shrBorrow he he' hlft' hss' =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact .shrBorrow rfl rfl (LftLe.trans (hΓ.lftLe hlft) hlft')
                    (SharedSubtype.trans hD ((hss'.wellFormed_iff hD).mpr hwfτ) hss'
                      (hss.mono hΓ))
              | shrBorrowDeadRight he' hdead hf hc =>
                  injection he' with eα eτ
                  subst eα; subst eτ
                  exact .shrBorrowDeadRight rfl (LftDead.leDead hdead (hΓ.lftLe hlft)) hf
                    (Compat.trans hc (hbase.toCompat hD hwf))
              | mutLoanDeadLeft he he' hdead hr =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanDeadLeft he he' hdead hr =>
                  subst he; subst he'
                  refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoanSubsumed he he' hmem₂ hle₂ hr =>
                  subst he; subst he'
                  refine .shrLoanSubsumed rfl rfl hmem₂ hle₂ (ihn hΓ hΑ ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he' _ _ _ _ => exact nomatch he'
              | mutBorrow _ he' _ _ _ | mutLoan _ he' _ _ | shrLoan _ he' _ _
              | tuple _ he' _ _ | bot _ he' _ _ | mutLoanRight _ he' _ _ =>
                  exact nomatch he'
              | mutLoanSame _ he' _ | shrLoanRight _ he' _ | box _ he' _ =>
                  exact nomatch he'
              | adt _ he' _ _ _ _ _ => exact nomatch he'
              | cons _ he' _ _ _ => exact nomatch he'
              | consAdt _ he' _ _ _ _ _ _ | adtStruct _ he' _ _ _ _ _ _ =>
                  exact nomatch he'
    case mutLoan =>
        intro Γ₁ Α₁ _ _ α β τ τ' he₀ he₁ hlft h ih hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ (.mutLoan α τ) (.mutLoan β τ') :=
          .mutLoan rfl rfl hlft h
        have ih := ih (Value.WellFormed.mutLoan_iff.mp hwf)
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | mutLoan he he' hlft' hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .mutLoan rfl rfl (LftLe.trans (hΓ.lftLe hlft) hlft')
                    (ih.1 _ hΓ hΑ (Nat.lt_succ_self _) hs')
              | mutLoanDeadLeft he he' hdead hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .mutLoanDeadLeft rfl rfl (LftDead.leDead hdead (hΓ.lftLe hlft))
                    (ih.1 _ hΓ hΑ (Nat.lt_succ_self _) hs')
              | bot he he' hf hc =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf hc
              | mutBorrowDeadRight he' hdead hf hpc hc =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hpc hc
              | shrBorrowDeadRight he' hdead hf hc =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hc
              | mutLoanRight he he' hr hf =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrow he _ _ _ _ | shrBorrow he _ _ _ | shrLoan he _ _ _
              | tuple he _ _ _ | shrLoanDeadLeft he _ _ _
              | shrLoanSubsumed he _ _ _ _ =>
                  exact nomatch he
              | box he _ _ => exact nomatch he
              | adt he _ _ _ _ _ _ => exact nomatch he
              | cons he _ _ _ _ => exact nomatch he
              | consAdt he _ _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' w hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | mutLoan he he' hlft' hs' =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact .mutLoan rfl rfl (LftLe.trans hlft' (hΓ.lftLe hlft))
                    (ih.2 _ hΓ hΑ (Nat.lt_succ_self _) hs')
              | mutLoanRight he he' hr hf =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact .mutLoanRight rfl rfl
                    (ih.2 _ (hΓ.trans (Ctx.Le.kill_self Γ' β)) (hΑ.kill β)
                      (Nat.lt_succ_self _)
                      (hr.mono (Ctx.Le.kill_le (hΓ.lftLe hlft))))
                    hf.change_alpha_inside
              | mutLoanSame he he' hr =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact .mutLoanSame rfl rfl (ih.2 _ hΓ hΑ (Nat.lt_succ_self _) hr)
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoanSubsumed he he' hmem₂ hle₂ hs' =>
                  subst he; subst he'
                  refine .shrLoanSubsumed rfl rfl hmem₂ hle₂ (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he' _ _ _ _ => exact nomatch he'
              | mutBorrow _ he' _ _ _ | shrBorrow _ he' _ _ | shrLoan _ he' _ _
              | tuple _ he' _ _ | bot _ he' _ _ | shrBorrowDeadRight he' _ _ _ =>
                  exact nomatch he'
              | shrLoanRight _ he' _ | box _ he' _ =>
                  exact nomatch he'
              | adt _ he' _ _ _ _ _ => exact nomatch he'
              | cons _ he' _ _ _ => exact nomatch he'
              | consAdt _ he' _ _ _ _ _ _ | adtStruct _ he' _ _ _ _ _ _ =>
                  exact nomatch he'
    case shrLoan =>
        intro Γ₁ Α₁ _ _ α β τ τ' he₀ he₁ hlft h ih hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ (.shrLoan α τ) (.shrLoan β τ') :=
          .shrLoan rfl rfl hlft h
        have ih := ih (Value.WellFormed.shrLoan_iff.mp hwf)
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | shrLoan he he' hlft' hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .shrLoan rfl rfl (LftLe.trans (hΓ.lftLe hlft) hlft')
                    (ih.1 _ hΓ (hΑ.insert_le hlft') (Nat.lt_succ_self _) hs')
              | shrLoanDeadLeft he he' hdead hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .shrLoanDeadLeft rfl rfl (LftDead.leDead hdead (hΓ.lftLe hlft))
                    (ih.1 _ hΓ (hΑ.insert_dead hdead) (Nat.lt_succ_self _) hs')
              | shrLoanSubsumed he he' hmem hle' hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .shrLoanSubsumed rfl rfl hmem
                    (LftLe.trans (hΓ.lftLe hlft) hle')
                    (ih.1 _ hΓ (hΑ.insert_head (Or.inr ⟨_, hmem, hle'⟩))
                      (Nat.lt_succ_self _) hs')
              | bot he he' hf hc =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf hc
              | mutBorrowDeadRight he' hdead hf hpc hc =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hpc hc
              | shrBorrowDeadRight he' hdead hf hc =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hc
              | mutLoanRight he he' hr hf =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrow he _ _ _ _ | shrBorrow he _ _ _ | mutLoan he _ _ _
              | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ =>
                  exact nomatch he
              | box he _ _ => exact nomatch he
              | adt he _ _ _ _ _ _ => exact nomatch he
              | cons he _ _ _ _ => exact nomatch he
              | consAdt he _ _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' w hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | shrLoan he he' hlft' hs' =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact .shrLoan rfl rfl (LftLe.trans hlft' (hΓ.lftLe hlft))
                    (ih.2 _ hΓ (hΑ.insert_le (LftLe.refl rfl)) (Nat.lt_succ_self _)
                      (hs'.relax_insert (hΓ.lftLe hlft)))
              | shrLoanRight he he' hr =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact .shrLoanRight rfl rfl
                    (ih.2 _ hΓ (hΑ.insert_le (LftLe.refl rfl)) (Nat.lt_succ_self _)
                      (hr.relax_insert (hΓ.lftLe hlft)))
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoanSubsumed he he' hmem₂ hle₂ hs' =>
                  subst he; subst he'
                  refine .shrLoanSubsumed rfl rfl hmem₂ hle₂ (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he' _ _ _ _ => exact nomatch he'
              | mutBorrow _ he' _ _ _ | shrBorrow _ he' _ _ | mutLoan _ he' _ _
              | tuple _ he' _ _ | bot _ he' _ _ | shrBorrowDeadRight he' _ _ _ =>
                  exact nomatch he'
              | mutLoanRight _ he' _ _ | mutLoanSame _ he' _ | box _ he' _ =>
                  exact nomatch he'
              | adt _ he' _ _ _ _ _ => exact nomatch he'
              | cons _ he' _ _ _ => exact nomatch he'
              | consAdt _ he' _ _ _ _ _ _ | adtStruct _ he' _ _ _ _ _ _ =>
                  exact nomatch he'
    case shrLoanSubsumed =>
        /- The source keeps its shared loan while the target is the inner type
           itself, so — exactly as in `Subtype-SharedLoan-Dead-Left` — every
           composition re-applies `Subtype-SharedLoan-Subsumed`. The witness
           `β? ∈ Α₁` need not survive retargeting verbatim: it is either dead,
           in which case `Subtype-SharedLoan-Dead-Left` applies instead, or
           subsumed by some `β'? ∈ Α₂`. `hwrap` packages that choice. -/
        intro Γ₁ Α₁ _ y₁ α β τ τ' he₀ he₁ hmem hle hs ih hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ (.shrLoan α τ) y₁ :=
          .shrLoanSubsumed rfl rfl hmem hle hs
        have ih := ih (Value.WellFormed.shrLoan_iff.mp hwf)
        have hwrap : ∀ {Γ' : LftCtx} {Α₂ : LftSet} {δ : Option Lifetime} {σ u : Value},
            Ctx.Le Γ₁ Γ' → AlphaRetarget Γ' Α₁ Α₂ → LftLe Γ' δ α →
            SubtypeTF D Δ Γ' Α₂ σ u → SubtypeTF D Δ Γ' Α₂ (.shrLoan δ σ) u := by
          intro Γ' Α₂ δ σ u hΓ hΑ hδ hσ
          rcases hΑ _ hmem with hdead | ⟨β', hmem', hle'⟩
          · exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead hdead (LftLe.trans hδ (hΓ.lftLe hle))) hσ
          · exact .shrLoanSubsumed rfl rfl hmem'
              (LftLe.trans hδ (LftLe.trans (hΓ.lftLe hle) hle')) hσ
        have hpeel : ∀ {Γ' : LftCtx} {Α₂ : LftSet}, Ctx.Le Γ₁ Γ' →
            AlphaRetarget Γ' Α₁ Α₂ → AlphaRetarget Γ' (insert α Α₂) Α₂ := by
          intro Γ' Α₂ hΓ hΑ
          refine AlphaRetarget.same.insert_head ?_
          rcases hΑ _ hmem with hdead | ⟨β', hmem', hle'⟩
          · exact Or.inl (LftDead.leDead hdead (hΓ.lftLe hle))
          · exact Or.inr ⟨β', hmem', LftLe.trans (hΓ.lftLe hle) hle'⟩
        refine ⟨?_, ?_⟩
        · intro n Γ' Α₂ z hΓ hΑ hsz g
          exact hwrap hΓ hΑ (LftLe.refl rfl) (ih.1 n hΓ hΑ hsz g)
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α₂ w hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | shrLoan he he' hlft' hs' =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact hwrap hΓ hΑ hlft'
                    (ih.2 _ hΓ hΑ (Nat.lt_succ_self _)
                      (hs'.retarget_alpha (hpeel hΓ hΑ)))
              | shrLoanRight he he' hr =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact ih.2 _ hΓ hΑ (Nat.lt_succ_self _)
                    (hr.retarget_alpha (hpeel hΓ hΑ))
              | mutLoanDeadLeft he he' hdead' hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead' (ihn hΓ hΑ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanDeadLeft he he' hdead' hs' =>
                  subst he; subst he'
                  refine .shrLoanDeadLeft rfl rfl hdead' (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoanSubsumed he he' hmem₂ hle₂ hs' =>
                  subst he; subst he'
                  refine .shrLoanSubsumed rfl rfl hmem₂ hle₂ (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he' _ _ _ _ => exact nomatch he'
              | mutBorrow _ he' _ _ _ | shrBorrow _ he' _ _ | mutLoan _ he' _ _
              | tuple _ he' _ _ | bot _ he' _ _ | shrBorrowDeadRight he' _ _ _ =>
                  exact nomatch he'
              | mutLoanRight _ he' _ _ | mutLoanSame _ he' _ | box _ he' _ =>
                  exact nomatch he'
              | adt _ he' _ _ _ _ _ => exact nomatch he'
              | cons _ he' _ _ _ => exact nomatch he'
              | consAdt _ he' _ _ _ _ _ _ | adtStruct _ he' _ _ _ _ _ _ =>
                  exact nomatch he'
    case box =>
        intro Γ₁ Α₁ _ _ τ τ' he₀ he₁ h ih hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ (.box τ) (.box τ') := .box rfl rfl h
        have ih := ih (Value.WellFormed.box_iff.mp hwf)
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | box he he' hs' =>
                  injection he with eτ
                  subst eτ; subst he'
                  exact .box rfl rfl (ih.1 _ hΓ hΑ (Nat.lt_succ_self _) hs')
              | bot he he' hf hc =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf hc
              | mutBorrowDeadRight he' hdead hf hpc hc =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hpc hc
              | shrBorrowDeadRight he' hdead hf hc =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hc
              | mutLoanRight he he' hr hf =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrow he _ _ _ _ | shrBorrow he _ _ _ | mutLoan he _ _ _
              | shrLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _
              | shrLoanDeadLeft he _ _ _
              | shrLoanSubsumed he _ _ _ _ =>
                  exact nomatch he
              | adt he _ _ _ _ _ _ => exact nomatch he
              | cons he _ _ _ _ => exact nomatch he
              | consAdt he _ _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' w hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | box he he' hs' =>
                  injection he' with eτ
                  subst eτ; subst he
                  exact .box rfl rfl (ih.2 _ hΓ hΑ (Nat.lt_succ_self _) hs')
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoanSubsumed he he' hmem₂ hle₂ hs' =>
                  subst he; subst he'
                  refine .shrLoanSubsumed rfl rfl hmem₂ hle₂ (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he' _ _ _ _ => exact nomatch he'
              | mutBorrow _ he' _ _ _ | shrBorrow _ he' _ _ | mutLoan _ he' _ _
              | shrLoan _ he' _ _ | tuple _ he' _ _ | bot _ he' _ _
              | shrBorrowDeadRight he' _ _ _ =>
                  exact nomatch he'
              | mutLoanRight _ he' _ _ | mutLoanSame _ he' _ | shrLoanRight _ he' _ =>
                  exact nomatch he'
              | adt _ he' _ _ _ _ _ => exact nomatch he'
              | cons _ he' _ _ _ => exact nomatch he'
              | consAdt _ he' _ _ _ _ _ _ | adtStruct _ he' _ _ _ _ _ _ =>
                  exact nomatch he'
    case tuple =>
        intro Γ₁ Α₁ _ _ τs τs' he₀ he₁ hlen hsub ih hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ (.tuple τs) (.tuple τs') := .tuple rfl rfl hlen hsub
        have ih := fun i (hi : i < τs.length) =>
          ih i hi (Value.WellFormed.tuple_iff.mp hwf τs[i] (List.getElem_mem hi))
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | tuple he he' hlen' hsub' =>
                  injection he with eτ
                  subst eτ; subst he'
                  exact .tuple rfl rfl (by omega)
                    (fun i hi => (ih i hi).1 _ hΓ hΑ (Nat.lt_succ_self _) (hsub' i (by omega)))
              | bot he he' hf hc =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf hc
              | mutBorrowDeadRight he' hdead hf hpc hc =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hpc hc
              | shrBorrowDeadRight he' hdead hf hc =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hc
              | mutLoanRight he he' hr hf =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrow he _ _ _ _ | shrBorrow he _ _ _ | mutLoan he _ _ _
              | shrLoan he _ _ _ | mutLoanDeadLeft he _ _ _ | shrLoanDeadLeft he _ _ _
              | shrLoanSubsumed he _ _ _ _ =>
                  exact nomatch he
              | box he _ _ => exact nomatch he
              | adt he _ _ _ _ _ _ => exact nomatch he
              | cons he _ _ _ _ => exact nomatch he
              | consAdt he _ _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ _ =>
                  exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' w hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | tuple he he' hlen' hsub' =>
                  injection he' with eτ
                  subst eτ; subst he
                  exact .tuple rfl rfl (by omega)
                    (fun i hi => (ih i (by omega)).2 _ hΓ hΑ (Nat.lt_succ_self _) (hsub' i hi))
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoanSubsumed he he' hmem₂ hle₂ hs' =>
                  subst he; subst he'
                  refine .shrLoanSubsumed rfl rfl hmem₂ hle₂ (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he' _ _ _ _ => exact nomatch he'
              | mutBorrow _ he' _ _ _ | shrBorrow _ he' _ _ | mutLoan _ he' _ _
              | shrLoan _ he' _ _ | bot _ he' _ _ | shrBorrowDeadRight he' _ _ _ =>
                  exact nomatch he'
              | mutLoanRight _ he' _ _ | mutLoanSame _ he' _ | shrLoanRight _ he' _
              | box _ he' _ =>
                  exact nomatch he'
              | adt _ he' _ _ _ _ _ => exact nomatch he'
              | cons _ he' _ _ _ => exact nomatch he'
              | consAdt _ he' _ _ _ _ _ _ | adtStruct _ he' _ _ _ _ _ _ =>
                  exact nomatch he'
    case bot =>
        intro Γ₁ Α₁ x₀ _ τ τ_b he₀ he₁ hf hc hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ x₀ (.bot τ_b) := .bot rfl rfl hf hc
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | bot he he' hf' hc' =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf' hc'
              | mutBorrowDeadRight he' hdead hf' hpc hc' =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf' hpc hc'
              | shrBorrowDeadRight he' hdead hf' hc' =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf' hc'
              | mutLoanRight he he' hr hf' =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrow he _ _ _ _ | shrBorrow he _ _ _ | mutLoan he _ _ _
              | shrLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _
              | shrLoanDeadLeft he _ _ _
              | shrLoanSubsumed he _ _ _ _ =>
                  exact nomatch he
              | box he _ _ => exact nomatch he
              | adt he _ _ _ _ _ _ => exact nomatch he
              | cons he _ _ _ _ => exact nomatch he
              | consAdt he _ _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ _ =>
                  exact nomatch he
        · intro _ Γ' Α' w hΓ hΑ _ g
          exact .bot rfl rfl
            (Forgettable.of_subtype hD ((g.wellFormed_iff hD).mpr hwf) g.toSubtype
              ((hf.mono hΓ).change_alpha hΑ.forgettable))
            (Compat.trans hc (g.toCompat_target hD hwf).symm)
    case mutBorrowDeadRight =>
        intro Γ₁ Α₁ x₀ _ α τ_p τ_c he₁ hdead hf hpc hc hwf
        subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ x₀ (.mutBorrow α τ_p τ_c) :=
          .mutBorrowDeadRight rfl hdead hf hpc hc
        have hyWF := (hbase.wellFormed_iff hD).mp hwf
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              have hgc := g.toCompat hD hyWF
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | mutBorrow he he' hlft' hp' hcur' =>
                  injection he with eα eτp eτc
                  subst eα; subst eτp; subst eτc; subst he'
                  have hzWF :=
                    (SubtypeTF.mutBorrow (D := D) (Α := ∅) rfl rfl hlft' hp'
                      hcur').wellFormed_iff hD
                  exact .mutBorrowDeadRight rfl (LftDead.leDead (hΓ.lftDead hdead) hlft')
                    ((hf.mono hΓ).change_alpha hΑ.forgettable)
                    (Value.WellFormed.mutBorrow_iff.mp (hzWF.mp hyWF)).1
                    (Compat.trans hc hgc)
              | bot he he' hf' hc' =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf' hc'
              | mutBorrowDeadRight he' hdead' hf' hpc' hc' =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead' hf' hpc' hc'
              | shrBorrowDeadRight he' hdead' hf' hc' =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead' hf' hc'
              | mutLoanRight he he' hr hf' =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrBorrow he _ _ _ | mutLoan he _ _ _ | shrLoan he _ _ _
              | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ | shrLoanDeadLeft he _ _ _
              | shrLoanSubsumed he _ _ _ _ =>
                  exact nomatch he
              | box he _ _ => exact nomatch he
              | adt he _ _ _ _ _ _ => exact nomatch he
              | cons he _ _ _ _ => exact nomatch he
              | consAdt he _ _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ _ =>
                  exact nomatch he
        · intro _ Γ' Α' w hΓ hΑ _ g
          exact .mutBorrowDeadRight rfl (hΓ.lftDead hdead)
            (Forgettable.of_subtype hD ((g.wellFormed_iff hD).mpr hwf) g.toSubtype
              ((hf.mono hΓ).change_alpha hΑ.forgettable))
            hpc (Compat.trans (g.toCompat_target hD hwf) hc)
    case shrBorrowDeadRight =>
        intro Γ₁ Α₁ x₀ _ α τ he₁ hdead hf hc hwf
        subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ x₀ (.shrBorrow α τ) :=
          .shrBorrowDeadRight rfl hdead hf hc
        have hyWF := (hbase.wellFormed_iff hD).mp hwf
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              have hgc := g.toCompat hD hyWF
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | shrBorrow he he' hlft' _ =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .shrBorrowDeadRight rfl (LftDead.leDead (hΓ.lftDead hdead) hlft')
                    ((hf.mono hΓ).change_alpha hΑ.forgettable) (Compat.trans hc hgc)
              | bot he he' hf' hc' =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf' hc'
              | mutBorrowDeadRight he' hdead' hf' hpc' hc' =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead' hf' hpc' hc'
              | shrBorrowDeadRight he' hdead' hf' hc' =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead' hf' hc'
              | mutLoanRight he he' hr hf' =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrow he _ _ _ _ | mutLoan he _ _ _ | shrLoan he _ _ _
              | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ | shrLoanDeadLeft he _ _ _
              | shrLoanSubsumed he _ _ _ _ =>
                  exact nomatch he
              | box he _ _ => exact nomatch he
              | adt he _ _ _ _ _ _ => exact nomatch he
              | cons he _ _ _ _ => exact nomatch he
              | consAdt he _ _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ _ =>
                  exact nomatch he
        · intro _ Γ' Α' w hΓ hΑ _ g
          exact .shrBorrowDeadRight rfl (hΓ.lftDead hdead)
            (Forgettable.of_subtype hD ((g.wellFormed_iff hD).mpr hwf) g.toSubtype
              ((hf.mono hΓ).change_alpha hΑ.forgettable))
            (Compat.trans (g.toCompat_target hD hwf) hc)
    case mutLoanDeadLeft =>
        intro Γ₁ Α₁ _ y₁ α τ τ' he₀ he₁ hdead hs ih hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ (.mutLoan α τ) y₁ := .mutLoanDeadLeft rfl rfl hdead hs
        have ih := ih (Value.WellFormed.mutLoan_iff.mp hwf)
        refine ⟨?_, ?_⟩
        · intro n Γ' Α' z hΓ hΑ hsz g
          exact .mutLoanDeadLeft rfl rfl (hΓ.lftDead hdead) (ih.1 n hΓ hΑ hsz g)
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' w hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | mutLoan he he' hlft' hs' =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact .mutLoanDeadLeft rfl rfl (LftDead.leDead (hΓ.lftDead hdead) hlft')
                    (ih.2 _ hΓ hΑ (Nat.lt_succ_self _) hs')
              | mutLoanRight he he' hr _ =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact ih.2 _ hΓ hΑ (Nat.lt_succ_self _)
                    (hr.mono (Ctx.Le.kill_dead (hΓ.lftDead hdead)))
              | mutLoanSame he he' hr =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact ih.2 _ hΓ hΑ (Nat.lt_succ_self _) hr
              | mutLoanDeadLeft he he' hdead' hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead' (ihn hΓ hΑ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanDeadLeft he he' hdead' hs' =>
                  subst he; subst he'
                  refine .shrLoanDeadLeft rfl rfl hdead' (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoanSubsumed he he' hmem₂ hle₂ hs' =>
                  subst he; subst he'
                  refine .shrLoanSubsumed rfl rfl hmem₂ hle₂ (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he' _ _ _ _ => exact nomatch he'
              | mutBorrow _ he' _ _ _ | shrBorrow _ he' _ _ | shrLoan _ he' _ _
              | tuple _ he' _ _ | bot _ he' _ _ | shrBorrowDeadRight he' _ _ _ =>
                  exact nomatch he'
              | shrLoanRight _ he' _ | box _ he' _ =>
                  exact nomatch he'
              | adt _ he' _ _ _ _ _ => exact nomatch he'
              | cons _ he' _ _ _ => exact nomatch he'
              | consAdt _ he' _ _ _ _ _ _ | adtStruct _ he' _ _ _ _ _ _ =>
                  exact nomatch he'
    case shrLoanDeadLeft =>
        intro Γ₁ Α₁ _ y₁ α τ τ' he₀ he₁ hdead hs ih hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ (.shrLoan α τ) y₁ := .shrLoanDeadLeft rfl rfl hdead hs
        have ih := ih (Value.WellFormed.shrLoan_iff.mp hwf)
        refine ⟨?_, ?_⟩
        · intro n Γ' Α' z hΓ hΑ hsz g
          exact .shrLoanDeadLeft rfl rfl (hΓ.lftDead hdead) (ih.1 n hΓ hΑ hsz g)
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' w hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | shrLoan he he' hlft' hs' =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact .shrLoanDeadLeft rfl rfl (LftDead.leDead (hΓ.lftDead hdead) hlft')
                    (ih.2 _ hΓ hΑ (Nat.lt_succ_self _)
                      (hs'.retarget_alpha
                        (AlphaRetarget.same.insert_dead (hΓ.lftDead hdead))))
              | shrLoanRight he he' hr =>
                  injection he' with eα eτ
                  subst eα; subst eτ; subst he
                  exact ih.2 _ hΓ hΑ (Nat.lt_succ_self _)
                    (hr.retarget_alpha
                      (AlphaRetarget.same.insert_dead (hΓ.lftDead hdead)))
              | mutLoanDeadLeft he he' hdead' hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead' (ihn hΓ hΑ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanDeadLeft he he' hdead' hs' =>
                  subst he; subst he'
                  refine .shrLoanDeadLeft rfl rfl hdead' (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoanSubsumed he he' hmem₂ hle₂ hs' =>
                  subst he; subst he'
                  refine .shrLoanSubsumed rfl rfl hmem₂ hle₂ (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he' _ _ _ _ => exact nomatch he'
              | mutBorrow _ he' _ _ _ | shrBorrow _ he' _ _ | mutLoan _ he' _ _
              | tuple _ he' _ _ | bot _ he' _ _ | shrBorrowDeadRight he' _ _ _ =>
                  exact nomatch he'
              | mutLoanRight _ he' _ _ | mutLoanSame _ he' _ | box _ he' _ =>
                  exact nomatch he'
              | adt _ he' _ _ _ _ _ => exact nomatch he'
              | cons _ he' _ _ _ => exact nomatch he'
              | consAdt _ he' _ _ _ _ _ _ | adtStruct _ he' _ _ _ _ _ _ =>
                  exact nomatch he'
    case mutLoanRight =>
        intro Γ₁ Α₁ x₀ _ α τ τ' he₀ he₁ hs hforget ih hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ x₀ (.mutLoan α τ') := .mutLoanRight rfl rfl hs hforget
        have ih := ih hwf
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | mutLoan he he' hlft' hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .mutLoanRight rfl rfl
                    (ih.1 _ ((hΓ.kill α).trans (Ctx.Le.kill_le hlft')) (hΑ.kill _)
                      (Nat.lt_succ_self _) (hs'.mono (Ctx.Le.kill_self Γ' _)))
                    ((hforget.mono hΓ).change_alpha_inside)
              | mutLoanDeadLeft he he' hdead hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact ih.1 _ ((hΓ.kill α).trans (Ctx.Le.kill_dead hdead)) hΑ
                    (Nat.lt_succ_self _) hs'
              | bot he he' hf' hc' =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf' hc'
              | mutBorrowDeadRight he' hdead' hf' hpc' hc' =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead' hf' hpc' hc'
              | shrBorrowDeadRight he' hdead' hf' hc' =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead' hf' hc'
              | mutLoanRight he he' hr hf' =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrow he _ _ _ _ | shrBorrow he _ _ _ | shrLoan he _ _ _
              | tuple he _ _ _ | shrLoanDeadLeft he _ _ _
              | shrLoanSubsumed he _ _ _ _ =>
                  exact nomatch he
              | box he _ _ => exact nomatch he
              | adt he _ _ _ _ _ _ => exact nomatch he
              | cons he _ _ _ _ => exact nomatch he
              | consAdt he _ _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ _ =>
                  exact nomatch he
        · intro _ Γ' Α' w hΓ hΑ _ g
          exact .mutLoanRight rfl rfl
            (ih.2 _ (hΓ.kill α) (hΑ.kill α) (Nat.lt_succ_self _)
              (g.mono (Ctx.Le.kill_self Γ' α)))
            (Forgettable.of_subtype hD ((g.wellFormed_iff hD).mpr hwf) g.toSubtype
              ((hforget.mono hΓ).change_alpha_inside))
    case mutLoanSame =>
        intro Γ₁ Α₁ x₀ _ α τ τ' he₀ he₁ hs ih hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ x₀ (.mutLoan α τ') := .mutLoanSame rfl rfl hs
        have ih := ih hwf
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | mutLoan he he' _ hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .mutLoanSame rfl rfl (ih.1 _ hΓ hΑ (Nat.lt_succ_self _) hs')
              | mutLoanDeadLeft he he' _ hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact ih.1 _ hΓ hΑ (Nat.lt_succ_self _) hs'
              | bot he he' hf' hc' =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf' hc'
              | mutBorrowDeadRight he' hdead' hf' hpc' hc' =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead' hf' hpc' hc'
              | shrBorrowDeadRight he' hdead' hf' hc' =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead' hf' hc'
              | mutLoanRight he he' hr hf' =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrow he _ _ _ _ | shrBorrow he _ _ _ | shrLoan he _ _ _
              | tuple he _ _ _ | shrLoanDeadLeft he _ _ _
              | shrLoanSubsumed he _ _ _ _ =>
                  exact nomatch he
              | box he _ _ => exact nomatch he
              | adt he _ _ _ _ _ _ => exact nomatch he
              | cons he _ _ _ _ => exact nomatch he
              | consAdt he _ _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ _ =>
                  exact nomatch he
        · intro _ Γ' Α' w hΓ hΑ _ g
          exact .mutLoanSame rfl rfl (ih.2 _ hΓ hΑ (Nat.lt_succ_self _) g)
    case shrLoanRight =>
        intro Γ₁ Α₁ x₀ _ α τ τ' he₀ he₁ hs ih hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ x₀ (.shrLoan α τ') := .shrLoanRight rfl rfl hs
        have ih := ih hwf
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | shrLoan he he' hlft' hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact .shrLoanRight rfl rfl
                    (ih.1 _ hΓ (hΑ.insert_le hlft') (Nat.lt_succ_self _) hs')
              | shrLoanDeadLeft he he' hdead hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact ih.1 _ hΓ (hΑ.insert_dead hdead) (Nat.lt_succ_self _) hs'
              | shrLoanSubsumed he he' hmem hle' hs' =>
                  injection he with eα eτ
                  subst eα; subst eτ; subst he'
                  exact ih.1 _ hΓ (hΑ.insert_head (Or.inr ⟨_, hmem, hle'⟩))
                    (Nat.lt_succ_self _) hs'
              | bot he he' hf' hc' =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf' hc'
              | mutBorrowDeadRight he' hdead' hf' hpc' hc' =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead' hf' hpc' hc'
              | shrBorrowDeadRight he' hdead' hf' hc' =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead' hf' hc'
              | mutLoanRight he he' hr hf' =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrow he _ _ _ _ | shrBorrow he _ _ _ | mutLoan he _ _ _
              | tuple he _ _ _ | mutLoanDeadLeft he _ _ _ =>
                  exact nomatch he
              | box he _ _ => exact nomatch he
              | adt he _ _ _ _ _ _ => exact nomatch he
              | cons he _ _ _ _ => exact nomatch he
              | consAdt he _ _ _ _ _ _ _ | adtStruct he _ _ _ _ _ _ _ =>
                  exact nomatch he
        · intro _ Γ' Α' w hΓ hΑ _ g
          exact .shrLoanRight rfl rfl
            (ih.2 _ hΓ (hΑ.insert_le (LftLe.refl rfl)) (Nat.lt_succ_self _)
              (g.mono_alpha (Finset.subset_insert _ _)))
    case cons =>
        intro Γ₁ Α₁ _ _ T m αs αs' τs τs' υs υs' he₀ he₁ hadt hlenυ hυ ihadt ihυ hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ (.cons T m αs τs υs) (.cons T m αs' τs' υs') :=
          .cons rfl rfl hadt hlenυ hυ
        have hwfc := Value.WellFormed.cons_iff.mp hwf
        have ihadt := ihadt hwfc.1
        have ihυ := fun k (hk : k < υs.length) =>
          ihυ k hk (hwfc.2.2 υs[k] (List.getElem_mem hk))
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | cons he he' hadt' hlenυ' hυ' =>
                  injection he with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he'
                  exact .cons rfl rfl (ihadt.1 _ hΓ hΑ (Nat.lt_succ_self _) hadt') (by omega)
                    (fun k hk => (ihυ k hk).1 _ hΓ hΑ (Nat.lt_succ_self _) (hυ' k (by omega)))
              | consAdt he he' hdg hadt' hm hfields hlenυ' hυ' =>
                  injection he with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he'
                  exact .consAdt rfl rfl hdg (ihadt.1 _ hΓ hΑ (Nat.lt_succ_self _) hadt') hm hfields
                    (by omega)
                    (fun k hk => (ihυ k hk).1 _ hΓ hΑ (Nat.lt_succ_self _) (hυ' k (by omega)))
              | bot he he' hf hc =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf hc
              | mutBorrowDeadRight he' hdead hf hpc hc =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hpc hc
              | shrBorrowDeadRight he' hdead hf hc =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hc
              | mutLoanRight he he' hr hf =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrow he _ _ _ _ | shrBorrow he _ _ _ | mutLoan he _ _ _
              | shrLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _
              | shrLoanDeadLeft he _ _ _
              | shrLoanSubsumed he _ _ _ _ =>
                  exact nomatch he
              | box he _ _ => exact nomatch he
              | adt he _ _ _ _ _ _ => exact nomatch he
              | adtStruct he _ _ _ _ _ _ _ => exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' w hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | cons he he' hadt' hlenυ' hυ' =>
                  injection he' with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he
                  exact .cons rfl rfl (ihadt.2 _ hΓ hΑ (Nat.lt_succ_self _) hadt') (by omega)
                    (fun k hk => (ihυ k (by omega)).2 _ hΓ hΑ (Nat.lt_succ_self _) (hυ' k hk))
              | adtStruct he he' hdg hone hadt' hfields hlenυ' hυ' =>
                  injection he' with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he
                  exact .adtStruct rfl rfl hdg hone (ihadt.2 _ hΓ hΑ (Nat.lt_succ_self _) hadt')
                    hfields (by omega)
                    (fun k hk => (ihυ k (by omega)).2 _ hΓ hΑ (Nat.lt_succ_self _) (hυ' k hk))
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoanSubsumed he he' hmem₂ hle₂ hs' =>
                  subst he; subst he'
                  refine .shrLoanSubsumed rfl rfl hmem₂ hle₂ (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he' _ _ _ _ => exact nomatch he'
              | mutBorrow _ he' _ _ _ | shrBorrow _ he' _ _ | mutLoan _ he' _ _
              | shrLoan _ he' _ _ | tuple _ he' _ _ | bot _ he' _ _
              | shrBorrowDeadRight he' _ _ _ =>
                  exact nomatch he'
              | mutLoanRight _ he' _ _ | mutLoanSame _ he' _ | shrLoanRight _ he' _
              | box _ he' _ =>
                  exact nomatch he'
              | adt _ he' _ _ _ _ _ => exact nomatch he'
              | consAdt _ he' _ _ _ _ _ _ => exact nomatch he'
    case adt =>
        intro Γ₁ Α₁ _ _ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hα hlenτ hτ ihτ hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ (.adt T αs τs) (.adt T αs' τs') :=
          .adt rfl rfl hd hlenα hα hlenτ hτ
        have hwfa := Value.WellFormed.adt_iff.mp hwf
        have ih := fun j (hj : j < τs.length) =>
          ihτ j hj (hwfa.2 τs[j] (List.getElem_mem hj))
        obtain ⟨hndl, hndt⟩ := hD.lookup_nodup hd
        have hwfa' := Value.WellFormed.adt_iff.mp ((hbase.wellFormed_iff hD).mp hwf)
        obtain ⟨T_dw, hdw, _, hlenw⟩ := hwfa.1
        rw [hdw.unique hd] at hlenw
        obtain ⟨T_dw', hdw', _, hlenw'⟩ := hwfa'.1
        rw [hdw'.unique hd] at hlenw'
        have hsubwf : SubstWfOk D T_d Δ τs τs' :=
          ⟨hD, hlenw, hlenw', hwfa.2, hwfa'.2, SubtypeVTF.map_shape hlenτ hτ⟩
        have hshComp : ∀ j (hj : j < τs.length),
            SharedSubtypeV.Comp D Δ Γ₁ (T_d.tyVarVariance j) τs[j] τs'[j] :=
          fun j hj => SharedSubtypeV.Comp.of_wf hD (hwfa.2 τs[j] (List.getElem_mem hj))
            ((hτ j hj).toSubtypeV.toShared hD (hwfa.2 τs[j] (List.getElem_mem hj)))
        have hdrsh : SubstHdr D Δ Γ₁ T_d αs αs' τs τs' :=
          SubstHdr.ofPositional hndl hndt hsubwf hlenα hα hlenτ
            (fun j hj hp _ _ hΓ' h => (hshComp j hj).2.1 hp hΓ' h)
            (fun j hj hp _ _ hΓ' h => (hshComp j hj).2.2.2 hp hΓ' h)
            (fun j hj hp _ _ hΓ' h => (hshComp j hj).1 hp hΓ' h)
            (fun j hj hp _ _ hΓ' h => (hshComp j hj).2.2.1 hp hΓ' h)
        have hdr : SubstHdrTF D Δ Γ₁ T_d αs αs' τs τs' :=
          SubstHdrTF.ofPositional hndt hdrsh hlenτ
            (fun j hj hp _ _ _ hΓ' h => (ih j hj).2.1 hp hΓ' h)
            (fun j hj hp _ _ _ hΓ' h => (ih j hj).2.2.2 hp hΓ' h)
            (fun j hj hp _ _ _ hΓ' h => (ih j hj).1 hp hΓ' h)
            (fun j hj hp _ _ _ hΓ' h => (ih j hj).2.2.1 hp hΓ' h)
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | adt he he' hdg hlenα' hα' hlenτ' hτ' =>
                  injection he with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he'
                  obtain rfl := hd.unique hdg
                  exact .adt rfl rfl hd (by omega)
                    (fun i hi => (LftComp.mono hΓ (hα i hi)).trans (hα' i (by omega)))
                    (by omega)
                    (fun j hj => (ih j hj).compL hΓ (hτ' j (by omega)))
              | adtStruct he he' hdg hone hadt' hfields' hlenυ' hυ' =>
                  injection he with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he'; subst hfields'
                  obtain rfl := hd.unique hdg
                  refine .adtStruct rfl rfl hdg hone
                    (ihn hΓ hΑ (sizeOf_adt_lt_cons_tf hsz) hadt') rfl ?_ ?_
                  · simpa only [TypeDecl.fieldTypes, List.length_map] using hlenυ'
                  · intro k hk
                    have hk' : k < (T_d.ctor 0).fields.length := by
                      simpa only [TypeDecl.fieldTypes, List.length_map] using hk
                    have hf : WfDeclTy D false Variance.covariant T_d
                        ((T_d.ctor 0).fields[k]) :=
                      ⟨hD.ctor_wfVariance hd 0 (List.getElem_mem hk'),
                        (hD.ctor_wfDeclTy hd 0 (List.getElem_mem hk')).wf⟩
                    have hfk := hυ' k (by
                      simpa only [TypeDecl.fieldTypes, List.length_map] using hk')
                    simp only [TypeDecl.fieldTypes, List.getElem_map]
                    refine (SubtypeTF.substDeclTrans hD hdr hfk hΓ hf).2.2.1
                      Variance.le_refl ?_
                    simp only [TypeDecl.fieldTypes, List.getElem_map]
              | bot he he' hf hc =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf hc
              | mutBorrowDeadRight he' hdead hf hpc hc =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hpc hc
              | shrBorrowDeadRight he' hdead hf hc =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hc
              | mutLoanRight he he' hr hf =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrow he _ _ _ _ | shrBorrow he _ _ _ | mutLoan he _ _ _
              | shrLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _
              | shrLoanDeadLeft he _ _ _
              | shrLoanSubsumed he _ _ _ _ =>
                  exact nomatch he
              | box he _ _ => exact nomatch he
              | cons he _ _ _ _ => exact nomatch he
              | consAdt he _ _ _ _ _ _ _ => exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' w hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | adt he he' hdg hlenα' hα' hlenτ' hτ' =>
                  injection he' with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he
                  obtain rfl := hd.unique hdg
                  exact .adt rfl rfl hd (by omega)
                    (fun i hi => (hα' i hi).trans (LftComp.mono hΓ (hα i (by omega))))
                    (by omega)
                    (fun j hj => (ih j (by omega)).compR hΓ (hτ' j hj))
              | consAdt he he' hdg hadt' hm hfields' hlenυ' hυ' =>
                  injection he' with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he; subst hfields'
                  obtain rfl := hd.unique hdg
                  refine .consAdt rfl rfl hdg
                    (ihn hΓ hΑ (sizeOf_adt_lt_cons_tf hsz) hadt') hm
                    rfl ?_ ?_
                  · simpa only [TypeDecl.fieldTypes, List.length_map] using hlenυ'
                  · intro k hk
                    have hl := hlenυ'
                    simp only [TypeDecl.fieldTypes, List.length_map] at hl
                    have hk' := hl ▸ hk
                    have hf : WfDeclTy D false Variance.covariant T_d _ :=
                      ⟨hD.ctor_wfVariance hd _ (List.getElem_mem hk'),
                        (hD.ctor_wfDeclTy hd _ (List.getElem_mem hk')).wf⟩
                    have hfk := hυ' k hk
                    simp only [TypeDecl.fieldTypes, List.getElem_map]
                    refine (SubtypeTF.substDeclTrans hD hdr hfk hΓ hf).1
                      Variance.le_refl ?_
                    simp only [TypeDecl.fieldTypes, List.getElem_map]
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoanSubsumed he he' hmem₂ hle₂ hs' =>
                  subst he; subst he'
                  refine .shrLoanSubsumed rfl rfl hmem₂ hle₂ (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he' _ _ _ _ => exact nomatch he'
              | mutBorrow _ he' _ _ _ | shrBorrow _ he' _ _ | mutLoan _ he' _ _
              | shrLoan _ he' _ _ | tuple _ he' _ _ | bot _ he' _ _
              | shrBorrowDeadRight he' _ _ _ =>
                  exact nomatch he'
              | mutLoanRight _ he' _ _ | mutLoanSame _ he' _ | shrLoanRight _ he' _
              | box _ he' _ =>
                  exact nomatch he'
              | cons _ he' _ _ _ => exact nomatch he'
              | adtStruct _ he' _ _ _ _ _ _ => exact nomatch he'
    case consAdt =>
        intro Γ₁ Α₁ _ _ T T_d m αs αs' τs τs' υs τf he₀ he₁ hd hadt hm hfields hlenυ hυ
          ihadt ihυ hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ (.cons T m αs τs υs) (.adt T αs' τs') :=
          .consAdt rfl rfl hd hadt hm hfields hlenυ hυ
        have hwfc := Value.WellFormed.cons_iff.mp hwf
        have ihadt := ihadt hwfc.1
        have ihυ := fun k (hk : k < υs.length) =>
          ihυ k hk (hwfc.2.2 υs[k] (List.getElem_mem hk))
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | adt he he' hdg hlenα' hα' hlenτ' hτ' =>
                  injection he with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he'; subst hfields
                  obtain rfl := hd.unique hdg
                  refine .consAdt rfl rfl hd
                    (ihadt.1 _ hΓ hΑ (Nat.lt_succ_self _)
                      (.adt rfl rfl hdg hlenα' hα' hlenτ' hτ'))
                    hm rfl ?_ ?_
                  · simpa only [TypeDecl.fieldTypes, List.length_map] using hlenυ
                  · intro k hk
                    have hgadt : SubtypeTF D Δ Γ' ∅ _ _ :=
                      SubtypeTF.adt rfl rfl hdg hlenα' hα' hlenτ' hτ'
                    have hwfm := (hadt.wellFormed_iff hD).mp hwfc.1
                    have hwf1 := Value.WellFormed.adt_iff.mp hwfm
                    have hwf2 := Value.WellFormed.adt_iff.mp ((hgadt.wellFormed_iff hD).mp hwfm)
                    obtain ⟨_, hd1, _, hlen1⟩ := hwf1.1
                    rw [hd1.unique hd] at hlen1
                    obtain ⟨_, hd2, _, hlen2⟩ := hwf2.1
                    rw [hd2.unique hd] at hlen2
                    exact (ihυ k hk).1 _ hΓ hΑ (Nat.lt_succ_self _)
                      ((TypeDecl.fieldTypes_subtypeTF (hD.consistent hd) (hD.wfVarianceCond hd)
                        (hD.wellFormedCtors hd)
                        ⟨hD, hlen1, hlen2, hwf1.2, hwf2.2,
                          SubtypeVTF.map_shape hlenτ' hτ'⟩
                        hlenα' hα' hlenτ' hτ' k (hlenυ ▸ hk)).of_empty_alpha)
              | adtStruct he he' hdg hone hadt' hfields' hlenυ' hυ' =>
                  injection he with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he'
                  obtain rfl := hd.unique hdg
                  have hm0 : m = 0 := by omega
                  subst hm0
                  rw [hfields'] at hfields
                  subst hfields
                  exact .cons rfl rfl (ihadt.1 _ hΓ hΑ (Nat.lt_succ_self _) hadt') (by omega)
                    (fun k hk => (ihυ k hk).1 _ hΓ hΑ (Nat.lt_succ_self _) (hυ' k (by omega)))
              | bot he he' hf hc =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf hc
              | mutBorrowDeadRight he' hdead hf hpc hc =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hpc hc
              | shrBorrowDeadRight he' hdead hf hc =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hc
              | mutLoanRight he he' hr hf =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrow he _ _ _ _ | shrBorrow he _ _ _ | mutLoan he _ _ _
              | shrLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _
              | shrLoanDeadLeft he _ _ _
              | shrLoanSubsumed he _ _ _ _ =>
                  exact nomatch he
              | box he _ _ => exact nomatch he
              | cons he _ _ _ _ => exact nomatch he
              | consAdt he _ _ _ _ _ _ _ => exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' w hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | cons he he' hadt' hlenυ' hυ' =>
                  injection he' with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he
                  exact .consAdt rfl rfl hd (ihadt.2 _ hΓ hΑ (Nat.lt_succ_self _) hadt') hm hfields
                    (by omega)
                    (fun k hk => (ihυ k (by omega)).2 _ hΓ hΑ (Nat.lt_succ_self _) (hυ' k hk))
              | adtStruct he he' hdg hone hadt' hfields' hlenυ' hυ' =>
                  injection he' with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he
                  obtain rfl := hd.unique hdg
                  exact ihadt.2 _ hΓ hΑ (Nat.lt_succ_self _) hadt'
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoanSubsumed he he' hmem₂ hle₂ hs' =>
                  subst he; subst he'
                  refine .shrLoanSubsumed rfl rfl hmem₂ hle₂ (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he' _ _ _ _ => exact nomatch he'
              | mutBorrow _ he' _ _ _ | shrBorrow _ he' _ _ | mutLoan _ he' _ _
              | shrLoan _ he' _ _ | tuple _ he' _ _ | bot _ he' _ _
              | shrBorrowDeadRight he' _ _ _ =>
                  exact nomatch he'
              | mutLoanRight _ he' _ _ | mutLoanSame _ he' _ | shrLoanRight _ he' _
              | box _ he' _ =>
                  exact nomatch he'
              | adt _ he' _ _ _ _ _ => exact nomatch he'
              | consAdt _ he' _ _ _ _ _ _ => exact nomatch he'
    case adtStruct =>
        intro Γ₁ Α₁ _ _ T T_d αs αs' τs τs' υs τf he₀ he₁ hd hone hadt hfields hlenυ hυ
          ihadt ihυ hwf
        subst he₀; subst he₁
        have hbase : SubtypeTF D Δ Γ₁ Α₁ (.adt T αs τs) (.cons T 0 αs' τs' υs) :=
          .adtStruct rfl rfl hd hone hadt hfields hlenυ hυ
        have ihadt := ihadt hwf
        have hτfwf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ := by
          subst hfields
          exact TypeDecl.fieldTypes_wellFormed hD hd hwf
        have ihυ := fun k (hk : k < τf.length) => ihυ k hk (hτfwf k hk)
        refine ⟨?_, ?_⟩
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' z hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | cons he he' hadt' hlenυ' hυ' =>
                  injection he with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he'
                  exact .adtStruct rfl rfl hd hone (ihadt.1 _ hΓ hΑ (Nat.lt_succ_self _) hadt')
                    hfields (by omega)
                    (fun k hk => (ihυ k hk).1 _ hΓ hΑ (Nat.lt_succ_self _) (hυ' k (by omega)))
              | consAdt he he' _ hadt' _ _ _ _ =>
                  injection he with eT em eαs eτs eυs
                  subst eT; subst em; subst eαs; subst eτs; subst eυs; subst he'
                  exact ihadt.1 _ hΓ hΑ (Nat.lt_succ_self _) hadt'
              | bot he he' hf hc =>
                  subst he; subst he'
                  exact SubtypeTF.bot_comp hD hwf ((hbase.mono hΓ).retarget_alpha hΑ) hf hc
              | mutBorrowDeadRight he' hdead hf hpc hc =>
                  subst he'
                  exact SubtypeTF.mutBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hpc hc
              | shrBorrowDeadRight he' hdead hf hc =>
                  subst he'
                  exact SubtypeTF.shrBorrowDeadRight_comp hD hwf
                    ((hbase.mono hΓ).retarget_alpha hΑ) hdead hf hc
              | mutLoanRight he he' hr hf =>
                  subst he; subst he'
                  refine .mutLoanRight rfl rfl
                    (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) (hΑ.kill _) ?_ hr)
                    (Forgettable.of_subtype hD hwf
                      ((hbase.mono hΓ).retarget_alpha hΑ).toSubtype hf)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | mutLoanSame he he' hr =>
                  subst he; subst he'
                  refine .mutLoanSame rfl rfl (ihn hΓ hΑ ?_ hr)
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanRight he he' hr =>
                  subst he; subst he'
                  refine .shrLoanRight rfl rfl (ihn hΓ (hΑ.insert_right _) ?_ hr)
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrow he _ _ _ _ | shrBorrow he _ _ _ | mutLoan he _ _ _
              | shrLoan he _ _ _ | tuple he _ _ _ | mutLoanDeadLeft he _ _ _
              | shrLoanDeadLeft he _ _ _
              | shrLoanSubsumed he _ _ _ _ =>
                  exact nomatch he
              | box he _ _ => exact nomatch he
              | adt he _ _ _ _ _ _ => exact nomatch he
              | adtStruct he _ _ _ _ _ _ _ => exact nomatch he
        · intro n
          induction n with
          | zero => exact fun _ _ hsz _ => absurd hsz (Nat.not_lt_zero _)
          | succ n ihn =>
              intro Γ' Α' w hΓ hΑ hsz g
              cases g with
              | refl he => subst he; exact (hbase.mono hΓ).retarget_alpha hΑ
              | adt he he' hdg hlenα' hα' hlenτ' hτ' =>
                  injection he' with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he; subst hfields
                  obtain rfl := hd.unique hdg
                  refine .adtStruct rfl rfl hd hone
                    (ihadt.2 _ hΓ hΑ (Nat.lt_succ_self _)
                      (.adt rfl rfl hdg hlenα' hα' hlenτ' hτ'))
                    rfl ?_ ?_
                  · simpa only [TypeDecl.fieldTypes, List.length_map] using hlenυ
                  · intro k hk
                    refine (ihυ k (by
                        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)).2 _ hΓ hΑ
                      (Nat.lt_succ_self _) ?_
                    have hgadt : SubtypeTF D Δ Γ' ∅ _ _ :=
                      SubtypeTF.adt rfl rfl hdg hlenα' hα' hlenτ' hτ'
                    have hwf1 := Value.WellFormed.adt_iff.mp hwf
                    have hwf2 := Value.WellFormed.adt_iff.mp ((hgadt.wellFormed_iff hD).mpr hwf)
                    obtain ⟨_, hd1, _, hlen1⟩ := hwf1.1
                    rw [hd1.unique hd] at hlen1
                    obtain ⟨_, hd2, _, hlen2⟩ := hwf2.1
                    rw [hd2.unique hd] at hlen2
                    exact (TypeDecl.fieldTypes_subtypeTF (hD.consistent hd)
                      (hD.wfVarianceCond hd) (hD.wellFormedCtors hd)
                      ⟨hD, hlen2, hlen1, hwf2.2, hwf1.2,
                        SubtypeVTF.map_shape hlenτ' hτ'⟩
                      hlenα' hα' hlenτ' hτ' k hk).of_empty_alpha
              | consAdt he he' hdg hadt' hm hfields' hlenυ' hυ' =>
                  injection he' with eT eαs eτs
                  subst eT; subst eαs; subst eτs; subst he
                  obtain rfl := hd.unique hdg
                  rw [hone] at hm
                  have hm0 := Nat.lt_one_iff.mp hm
                  subst hm0
                  rw [hfields] at hfields'
                  subst hfields'
                  exact .cons rfl rfl (ihadt.2 _ hΓ hΑ (Nat.lt_succ_self _) hadt') (by omega)
                    (fun k hk => (ihυ k (by omega)).2 _ hΓ hΑ (Nat.lt_succ_self _) (hυ' k hk))
              | mutLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.mutLoan.sizeOf_spec] at hsz; omega
              | shrLoanDeadLeft he he' hdead hs' =>
                  subst he; subst he'
                  refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | shrLoanSubsumed he he' hmem₂ hle₂ hs' =>
                  subst he; subst he'
                  refine .shrLoanSubsumed rfl rfl hmem₂ hle₂ (ihn hΓ hΑ ?_ hs')
                  simp only [Value.shrLoan.sizeOf_spec] at hsz; omega
              | mutBorrowDeadRight he' _ _ _ _ => exact nomatch he'
              | mutBorrow _ he' _ _ _ | shrBorrow _ he' _ _ | mutLoan _ he' _ _
              | shrLoan _ he' _ _ | tuple _ he' _ _ | bot _ he' _ _
              | shrBorrowDeadRight he' _ _ _ =>
                  exact nomatch he'
              | mutLoanRight _ he' _ _ | mutLoanSame _ he' _ | shrLoanRight _ he' _
              | box _ he' _ =>
                  exact nomatch he'
              | cons _ he' _ _ _ => exact nomatch he'
              | adtStruct _ he' _ _ _ _ _ _ => exact nomatch he'
    case covariant =>
        intro _ a b _ ih hwf
        have ih := ih hwf
        exact ⟨fun _ _ _ _ hΓ h => ih.1 _ hΓ AlphaRetarget.empty (Nat.lt_succ_self _) h,
          fun _ _ _ _ hΓ h => ih.2 _ hΓ AlphaRetarget.empty (Nat.lt_succ_self _) h,
          fun hp => absurd hp Variance.contravariant_not_le_covariant,
          fun hp => absurd hp Variance.contravariant_not_le_covariant⟩
    case contravariant =>
        intro _ a b hsub ih hwf
        have ih := ih ((hsub.wellFormed_iff hD).mpr hwf)
        exact ⟨fun hp => absurd hp Variance.covariant_not_le_contravariant,
          fun hp => absurd hp Variance.covariant_not_le_contravariant,
          fun _ _ _ _ hΓ h => ih.1 _ hΓ AlphaRetarget.empty (Nat.lt_succ_self _) h,
          fun _ _ _ _ hΓ h => ih.2 _ hΓ AlphaRetarget.empty (Nat.lt_succ_self _) h⟩
    case invariant =>
        intro _ a b hsub _ ih₀ ih₁ hwf
        have ih₁ := ih₁ ((hsub.wellFormed_iff hD).mp hwf)
        have ih₀ := ih₀ hwf
        exact ⟨fun _ _ _ _ hΓ h => ih₀.1 _ hΓ AlphaRetarget.empty (Nat.lt_succ_self _) h,
          fun _ _ _ _ hΓ h => ih₀.2 _ hΓ AlphaRetarget.empty (Nat.lt_succ_self _) h,
          fun _ _ _ _ hΓ h => ih₁.1 _ hΓ AlphaRetarget.empty (Nat.lt_succ_self _) h,
          fun _ _ _ _ hΓ h => ih₁.2 _ hΓ AlphaRetarget.empty (Nat.lt_succ_self _) h⟩
  exact (key h₀ hw₀).1 (sizeOf v₂ + 1) (Ctx.Le.refl Γ) AlphaRetarget.same
    (Nat.lt_succ_self _) h₁

set_option maxHeartbeats 1000000 in
/-- **Completeness: every well-formed subtyping normalises to a trans-free one.**

Structural recursion on the `Subtype` derivation through `Subtype.rec`. Every
rule but `Subtype-Trans` maps to its `SubtypeTF` twin, threading the source
well-formedness each premise needs; the `Subtype-Trans` case is discharged by
the cut-elimination theorem `SubtypeTF.trans`. `Forgettable` premises pass
through unchanged (motive_3 is trivial), exactly as in `SubtypeTF`. -/
theorem Subtype.toTransFree {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (hD : D.WellFormed) (hwf : v₀.WellFormed D Δ)
    (h : Subtype D Δ Γ Α v₀ v₁) : SubtypeTF D Δ Γ Α v₀ v₁ := by
  refine Subtype.rec
    (motive_1 := fun Γ Α a b _ => a.WellFormed D Δ → SubtypeTF D Δ Γ Α a b)
    (motive_2 := fun Γ q a b _ =>
      a.WellFormed D Δ → b.WellFormed D Δ → SubtypeVTF D Δ Γ q a b)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot h hwf
  case refl => intro _ _ _ _ he₀ _; exact .refl he₀
  case transRule =>
      intro _ _ _ _ _ hs₀ _ ih₀ ih₁ hwa
      exact SubtypeTF.trans hD hwa (ih₀ hwa) (ih₁ ((hs₀.wellFormed_iff hD).mp hwa))
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle hp _ ihp ihc hwa
      subst he₀; subst he₁
      obtain ⟨_, hwfp, hwfc⟩ := Value.WellFormed.mutBorrow_iff.mp hwa
      exact .mutBorrow rfl rfl hle (ihp ((hp.wellFormed_iff hD).mpr hwfp)) (ihc hwfc)
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle hss _
      subst he₀; subst he₁
      exact .shrBorrow rfl rfl hle hss
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih hwa
      subst he₀; subst he₁
      exact .mutLoan rfl rfl hle (ih (Value.WellFormed.mutLoan_iff.mp hwa))
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih hwa
      subst he₀; subst he₁
      exact .shrLoan rfl rfl hle (ih (Value.WellFormed.shrLoan_iff.mp hwa))
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih hwa
      subst he₀; subst he₁
      exact .shrLoanSubsumed rfl rfl hmem hle
        (ih (Value.WellFormed.shrLoan_iff.mp hwa))
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih hwa
      subst he₀; subst he₁
      exact .box rfl rfl (ih (Value.WellFormed.box_iff.mp hwa))
  case tuple =>
      intro _ _ _ _ τs _ he₀ he₁ hlen _ ih hwa
      subst he₀; subst he₁
      exact .tuple rfl rfl hlen
        (fun i hi => ih i hi (Value.WellFormed.tuple_iff.mp hwa τs[i] (List.getElem_mem hi)))
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hforget hcompat _ _
      subst he₀; subst he₁
      exact .bot rfl rfl hforget hcompat
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ he₁ hdead hforget hpc hc _ _
      subst he₁
      exact .mutBorrowDeadRight rfl hdead hforget hpc hc
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ he₁ hdead hforget hc _ _
      subst he₁
      exact .shrBorrowDeadRight rfl hdead hforget hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih hwa
      subst he₀; subst he₁
      exact .mutLoanDeadLeft rfl rfl hdead (ih (Value.WellFormed.mutLoan_iff.mp hwa))
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih hwa
      subst he₀; subst he₁
      exact .shrLoanDeadLeft rfl rfl hdead (ih (Value.WellFormed.shrLoan_iff.mp hwa))
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ hforget ih _ hwa
      subst he₀; subst he₁
      exact .mutLoanRight rfl rfl (ih hwa) hforget
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih hwa
      subst he₀; subst he₁
      exact .mutLoanSame rfl rfl (ih hwa)
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih hwa
      subst he₀; subst he₁
      exact .shrLoanRight rfl rfl (ih hwa)
  case adt =>
      intro _ _ _ _ _ _ αs αs' τs τs' he₀ he₁ hd hlenα hα hlenτ hτ ihτ hwa
      subst he₀; subst he₁
      have hwb :=
        ((Subtype.adt (D := D) (Δ := Δ) (Α := ∅) rfl rfl hd hlenα hα hlenτ
          hτ).wellFormed_iff hD).mp hwa
      have hwτs := (Value.WellFormed.adt_iff.mp hwa).2
      have hwτs' := (Value.WellFormed.adt_iff.mp hwb).2
      exact .adt rfl rfl hd hlenα hα hlenτ
        (fun j hj => ihτ j hj (hwτs τs[j] (List.getElem_mem hj))
          (hwτs' τs'[j] (List.getElem_mem (by omega))))
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ υs _ he₀ he₁ _ hlenυ _ ihadt ihυ hwa
      subst he₀; subst he₁
      exact .cons rfl rfl (ihadt (Value.WellFormed.ofCons hwa)) hlenυ
        (fun k hk => ihυ k hk ((Value.WellFormed.cons_iff.mp hwa).2.2 υs[k] (List.getElem_mem hk)))
  case consAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ υs _ he₀ he₁ hd _ hn hτf hlenυ _ ihadt ihυ hwa
      subst he₀; subst he₁
      exact .consAdt rfl rfl hd (ihadt (Value.WellFormed.ofCons hwa)) hn hτf hlenυ
        (fun k hk => ihυ k hk ((Value.WellFormed.cons_iff.mp hwa).2.2 υs[k] (List.getElem_mem hk)))
  case adtStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hone _ hτf hlenυ _ ihadt ihυ hwa
      subst he₀; subst he₁; subst hτf
      exact .adtStruct rfl rfl hd hone (ihadt hwa) rfl hlenυ
        (fun k hk => ihυ k hk (TypeDecl.fieldTypes_wellFormed hD hd hwa k hk))
  case covariant =>
      intro _ _ _ _ ih
      exact fun hwa _ => .covariant (ih hwa)
  case contravariant =>
      intro _ _ _ _ ih
      exact fun _ hwb => .contravariant (ih hwb)
  case invariant =>
      intro _ _ _ _ _ ih ih'
      exact fun hwa hwb => .invariant (ih hwa) (ih' hwb)
  case fVar | fBox | fTuple | fLit | fMutBorrow
    | fShrBorrow | fMutLoan | fShrLoan | fAdt | fCons | fStruct | fBot =>
      intros; trivial

end BorrowCheck.BC

end
