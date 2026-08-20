/-
  BorrowCheck.BC.Proofs.Transitivity.SubtypeT — `Type`-valued mirrors of `Subtype`,
  `SubtypeV` and `Forgettable`.

  `Subtype.trans` needs a termination measure that inspects the two derivations
  it composes, and a measure is a `Nat`, so it cannot be extracted from a `Prop`.
  This module therefore duplicates the three mutually defined judgements of
  `BC/Subtyping.lean` in `Type`, so that a derivation is *data* one can compute
  with.  `SharedSubtype` is deliberately *not* duplicated: its own transitivity
  is proved upstream (`BC.Proofs.SharedTransitivity`) and it never appears on the
  recursive path of `Subtype.trans`, so it stays a `Prop` premise.

  The two presentations are interderivable: `SubtypeT.toProp` and friends erase
  the data, and `Subtype.nonemptyT` and friends rebuild it (through
  `Classical.choice`, which is what the indexed premises of the ADT and tuple
  rules need).  Theorems are proved on the `T` versions and then ported.
-/
import BorrowCheck.BC.Proofs.Subtyping

namespace BorrowCheck.BC

/-! ## The `Type`-valued judgements

Constructor for constructor, these mirror `Subtype`, `SubtypeV` and
`Forgettable`.  Only the sort changes; the premises that do not mention the three
judgements (equalities, `LftGe`, `LftLe`, `LftDead`, `Compat`, `SharedSubtype`,
`AdtLftForgettable`, `TyVarForget`) stay in `Prop`. -/

mutual

/-- `Type`-valued mirror of `Subtype`. -/
inductive SubtypeT : DeclCtx → TyVarCtx → LftCtx → Value → Value → Type where
  /-- Subtype-Refl -/
  | refl : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ τ : Value},
      v₀ = τ →
      SubtypeT D Δ Γ v₀ τ
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      SubtypeT D Δ Γ τ'_p τ_p →
      SubtypeT D Δ Γ τ_c τ'_c →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-SharedBorrow -/
  | shrBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtype D Δ Γ τ τ' →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      SubtypeT D Δ Γ τ τ' →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-SharedLoan -/
  | shrLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      SubtypeT D Δ Γ τ τ' →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-Box -/
  | box : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      SubtypeT D Δ Γ τ τ' →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-Tuple -/
  | tuple : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        SubtypeT D Δ Γ τs[i] τs'[i]) →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-Bot -/
  | bot : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ τ τ_b : Value},
      v₀ = τ →
      v₁ = .bot τ_b →
      ForgettableT D Δ Γ false τ →
      Compat D τ_b τ →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ_p τ_c : Value},
      v₁ = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      ForgettableT D Δ Γ false v₀ →
      Compat D τ_p τ_c →
      Compat D v₀ (.mutBorrow α τ_p τ_c) →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ : Value},
      v₁ = .shrBorrow α τ →
      LftDead Γ α →
      ForgettableT D Δ Γ false v₀ →
      Compat D v₀ (.shrBorrow α τ) →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeT D Δ Γ τ τ' →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SubtypeT D Δ Γ τ τ' →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeT D Δ (Γ.kill α) τ τ' →
      ForgettableT D Δ Γ true τ →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-MutableLoan-Same -/
  | mutLoanSame : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SubtypeT D Δ Γ τ τ' →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      SubtypeT D Δ Γ τ τ' →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-Adt -/
  | adt : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {T : String}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T αs τs →
      v₁ = .adt T αs' τs' →
      (hlenα : αs.length = αs'.length) →
      (∀ i (hi : i < αs.length),
        LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i]) →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length),
        SubtypeVT D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j]) →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-Cons -/
  | cons : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {T : String} {n : Nat}
      {αs αs' : List (Option Lifetime)} {τs τs' υs υs' : List Value},
      v₀ = .cons T n αs τs υs →
      v₁ = .cons T n αs' τs' υs' →
      SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs') →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] υs'[k]) →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-Cons-Adt.  `s` is the node's **birth stamp**: carried data,
      assigned once by the entry stamping, copied verbatim by every extraction
      and by `mono`, and never recomputed. -/
  | consAdt : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {T : String} {n : Nat}
      {αs αs' : List (Option Lifetime)} {τs τs' υs τf : List Value},
      (s : Nat) →
      v₀ = .cons T n αs τs υs →
      v₁ = .adt T αs' τs' →
      SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs') →
      n < (D.lookup T).constructors.length →
      (D.lookup T).fieldTypes n αs' τs' = τf →
      (hlenυ : υs.length = τf.length) →
      (∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] τf[k]) →
      SubtypeT D Δ Γ v₀ v₁
  /-- Subtype-Adt-Struct.  `s` is the node's **birth stamp**; see `consAdt`. -/
  | adtStruct : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
      {T : String}
      {αs αs' : List (Option Lifetime)} {τs τs' υs τf : List Value},
      (s : Nat) →
      v₀ = .adt T αs τs →
      v₁ = .cons T 0 αs' τs' υs →
      (D.lookup T).constructors.length = 1 →
      SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs') →
      (D.lookup T).fieldTypes 0 αs τs = τf →
      (hlenυ : τf.length = υs.length) →
      (∀ k (hk : k < τf.length), SubtypeT D Δ Γ τf[k] υs[k]) →
      SubtypeT D Δ Γ v₀ v₁

/-- `Type`-valued mirror of `SubtypeV`. -/
inductive SubtypeVT :
    DeclCtx → TyVarCtx → LftCtx → Variance → Value → Value → Type where
  /-- SubtypeV-Covariant -/
  | covariant : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value},
      SubtypeT D Δ Γ τ τ' →
      SubtypeVT D Δ Γ .covariant τ τ'
  /-- SubtypeV-Contravariant -/
  | contravariant : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value},
      SubtypeT D Δ Γ τ' τ →
      SubtypeVT D Δ Γ .contravariant τ τ'
  /-- SubtypeV-Invariant -/
  | invariant : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value},
      SubtypeT D Δ Γ τ τ' →
      SubtypeT D Δ Γ τ' τ →
      SubtypeVT D Δ Γ .invariant τ τ'

/-- `Type`-valued mirror of `Forgettable`. -/
inductive ForgettableT :
    DeclCtx → TyVarCtx → LftCtx → Bool → Value → Type where
  /-- Forgettable-Var -/
  | var : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {inside inside' : Bool} {v : Value} {name : String},
      v = .var name →
      TyVarForget Δ name inside' →
      (inside' = true → inside = true) →
      ForgettableT D Δ Γ inside v
  /-- Forgettable-Box -/
  | box : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
      {v τ : Value},
      v = .box τ →
      ForgettableT D Δ Γ inside τ →
      ForgettableT D Δ Γ inside v
  /-- Forgettable-Tuple -/
  | tuple : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
      {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length),
        ForgettableT D Δ Γ inside τs[i]) →
      ForgettableT D Δ Γ inside v
  /-- Forgettable-Literal -/
  | lit : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
      {v : Value}
      {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      ForgettableT D Δ Γ inside v
  /-- Forgettable-MutableBorrow -/
  | mutBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {inside : Bool} {v : Value}
      {β : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow β τ_p τ_c →
      SubtypeT D Δ (Γ.kill β) τ_c τ_p →
      ForgettableT D Δ Γ true τ_c →
      ForgettableT D Δ Γ inside v
  /-- Forgettable-MutableBorrow-Endable -/
  | mutBorrowEndable : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {inside : Bool} {v : Value}
      {β : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow β τ_p τ_c →
      SubtypeT D Δ Γ τ_c τ_p →
      ForgettableT D Δ Γ inside v
  /-- Forgettable-SharedBorrow -/
  | shrBorrow : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {inside : Bool} {v : Value}
      {β : Option Lifetime} {τ : Value},
      v = .shrBorrow β τ →
      ForgettableT D Δ Γ inside v
  /-- Forgettable-MutableLoan -/
  | mutLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {inside : Bool} {v : Value} {β : Option Lifetime} {τ : Value},
      v = .mutLoan β τ →
      ForgettableT D Δ Γ inside τ →
      (inside = true ∨ LftDead Γ β) →
      ForgettableT D Δ Γ inside v
  /-- Forgettable-SharedLoan -/
  | shrLoan : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {inside : Bool} {v : Value} {β : Option Lifetime} {τ : Value},
      v = .shrLoan β τ →
      ForgettableT D Δ Γ inside τ →
      (inside = true ∨ LftDead Γ β) →
      ForgettableT D Δ Γ inside v
  /-- Forgettable-Adt -/
  | adt : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
      {v : Value} {T : String} {C : ForgetClause}
      {αs : List (Option Lifetime)} {τs : List Value},
      v = .adt T αs τs →
      (hlenα : (D.lookup T).lifetimes.length = αs.length) →
      (hlenτ : (D.lookup T).typeVars.length = τs.length) →
      (D.lookup T).forget = some C →
      (C.inside = true → inside = true) →
      AdtLftForgettable D Γ T αs →
      (∀ j (hj : j < τs.length) (inside_j : Bool),
        C.vars[j]? = some (some inside_j) →
        ForgettableT D Δ Γ inside_j τs[j]) →
      ForgettableT D Δ Γ inside v
  /-- Forgettable-Cons -/
  | cons : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
      {v : Value} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {τs υs : List Value},
      v = .cons T n αs τs υs →
      (hlenα : (D.lookup T).lifetimes.length = αs.length) →
      (hlenτ : (D.lookup T).typeVars.length = τs.length) →
      (hn : n < (D.lookup T).constructors.length) →
      (hlenυ : υs.length = ((D.lookup T).ctor n).fields.length) →
      (∀ k (hk : k < υs.length), ForgettableT D Δ Γ inside υs[k]) →
      ForgettableT D Δ Γ inside v
  /-- Forgettable-Struct -/
  | struct : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
      {v : Value} {T : String}
      {αs : List (Option Lifetime)} {τs τf : List Value},
      v = .adt T αs τs →
      (hlenα : (D.lookup T).lifetimes.length = αs.length) →
      (hlenτ : (D.lookup T).typeVars.length = τs.length) →
      (D.lookup T).constructors.length = 1 →
      (D.lookup T).fieldTypes 0 αs τs = τf →
      (∀ k (hk : k < τf.length), ForgettableT D Δ Γ inside τf[k]) →
      ForgettableT D Δ Γ inside v
  /-- Forgettable-Bot -/
  | bot : ∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
      {v τ : Value},
      v = .bot τ →
      ForgettableT D Δ Γ inside v

end

/-! ## Erasing the data

`toProp` maps a `Type`-valued derivation back to the `Prop`-valued judgement it
mirrors.  It is a plain structural recursion: each constructor is sent to the
constructor of the same name. -/

mutual

/-- A `SubtypeT` derivation is in particular a `Subtype` derivation. -/
theorem SubtypeT.toProp {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    SubtypeT D Δ Γ a b → Subtype D Δ Γ a b
  | .refl he => .refl he
  | .mutBorrow h₀ h₁ hle hp hc => .mutBorrow h₀ h₁ hle hp.toProp hc.toProp
  | .shrBorrow h₀ h₁ hle hs => .shrBorrow h₀ h₁ hle hs
  | .mutLoan h₀ h₁ hle h => .mutLoan h₀ h₁ hle h.toProp
  | .shrLoan h₀ h₁ hle h => .shrLoan h₀ h₁ hle h.toProp
  | .box h₀ h₁ h => .box h₀ h₁ h.toProp
  | .tuple h₀ h₁ hlen hs => .tuple h₀ h₁ hlen fun i hi => (hs i hi).toProp
  | .bot h₀ h₁ hf hc => .bot h₀ h₁ hf.toProp hc
  | .mutBorrowDeadRight h₁ hdead hf hpc hc =>
      .mutBorrowDeadRight h₁ hdead hf.toProp hpc hc
  | .shrBorrowDeadRight h₁ hdead hf hc => .shrBorrowDeadRight h₁ hdead hf.toProp hc
  | .mutLoanDeadLeft h₀ h₁ hdead h => .mutLoanDeadLeft h₀ h₁ hdead h.toProp
  | .shrLoanDeadLeft h₀ h₁ hdead h => .shrLoanDeadLeft h₀ h₁ hdead h.toProp
  | .mutLoanRight h₀ h₁ h hf => .mutLoanRight h₀ h₁ h.toProp hf.toProp
  | .mutLoanSame h₀ h₁ h => .mutLoanSame h₀ h₁ h.toProp
  | .shrLoanRight h₀ h₁ h => .shrLoanRight h₀ h₁ h.toProp
  | .adt h₀ h₁ hlenα hα hlenτ hτ =>
      .adt h₀ h₁ hlenα hα hlenτ fun j hj => (hτ j hj).toProp
  | .cons h₀ h₁ hadt hlenυ hf =>
      .cons h₀ h₁ hadt.toProp hlenυ fun k hk => (hf k hk).toProp
  | .consAdt _ h₀ h₁ hadt hn hft hlenυ hf =>
      .consAdt h₀ h₁ hadt.toProp hn hft hlenυ fun k hk => (hf k hk).toProp
  | .adtStruct _ h₀ h₁ hone hadt hft hlenυ hf =>
      .adtStruct h₀ h₁ hone hadt.toProp hft hlenυ fun k hk => (hf k hk).toProp

/-- A `SubtypeVT` derivation is in particular a `SubtypeV` derivation. -/
theorem SubtypeVT.toProp {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : SubtypeVT D Δ Γ p a b → SubtypeV D Δ Γ p a b
  | .covariant h => .covariant h.toProp
  | .contravariant h => .contravariant h.toProp
  | .invariant h h' => .invariant h.toProp h'.toProp

/-- A `ForgettableT` derivation is in particular a `Forgettable` derivation. -/
theorem ForgettableT.toProp {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
    {v : Value} : ForgettableT D Δ Γ inside v → Forgettable D Δ Γ inside v
  | .var h ht himp => .var h ht himp
  | .box h hf => .box h hf.toProp
  | .tuple h hs => .tuple h fun i hi => (hs i hi).toProp
  | .lit h => .lit h
  | .mutBorrow h hsub hf => .mutBorrow h hsub.toProp hf.toProp
  | .mutBorrowEndable h hsub => .mutBorrowEndable h hsub.toProp
  | .shrBorrow h => .shrBorrow h
  | .mutLoan h hf hor => .mutLoan h hf.toProp hor
  | .shrLoan h hf hor => .shrLoan h hf.toProp hor
  | .adt h hlenα hlenτ hforget hins hlft hs =>
      .adt h hlenα hlenτ hforget hins hlft fun j hj ins_j hc => (hs j hj ins_j hc).toProp
  | .cons h hlenα hlenτ hn hlenυ hs =>
      .cons h hlenα hlenτ hn hlenυ fun k hk => (hs k hk).toProp
  | .struct h hlenα hlenτ hone hft hs =>
      .struct h hlenα hlenτ hone hft fun k hk => (hs k hk).toProp
  | .bot h => .bot h

end

/-! ## Rebuilding the data

The converse direction only produces a `Nonempty`: a `Prop`-valued derivation
carries no data to rebuild from, so the `Type`-valued witness comes out of
`Classical.choice`.  That is enough, because the statements we ultimately want
are `Prop`s. -/

mutual

/-- Every `Subtype` derivation is mirrored by some `SubtypeT` derivation. -/
theorem Subtype.nonemptyT {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    Subtype D Δ Γ a b → Nonempty (SubtypeT D Δ Γ a b)
  | .refl he => ⟨.refl he⟩
  | .mutBorrow h₀ h₁ hle hp hc =>
      ⟨.mutBorrow h₀ h₁ hle hp.nonemptyT.some hc.nonemptyT.some⟩
  | .shrBorrow h₀ h₁ hle hs => ⟨.shrBorrow h₀ h₁ hle hs⟩
  | .mutLoan h₀ h₁ hle h => ⟨.mutLoan h₀ h₁ hle h.nonemptyT.some⟩
  | .shrLoan h₀ h₁ hle h => ⟨.shrLoan h₀ h₁ hle h.nonemptyT.some⟩
  | .box h₀ h₁ h => ⟨.box h₀ h₁ h.nonemptyT.some⟩
  | .tuple h₀ h₁ hlen hs => ⟨.tuple h₀ h₁ hlen fun i hi => (hs i hi).nonemptyT.some⟩
  | .bot h₀ h₁ hf hc => ⟨.bot h₀ h₁ hf.nonemptyT.some hc⟩
  | .mutBorrowDeadRight h₁ hdead hf hpc hc =>
      ⟨.mutBorrowDeadRight h₁ hdead hf.nonemptyT.some hpc hc⟩
  | .shrBorrowDeadRight h₁ hdead hf hc =>
      ⟨.shrBorrowDeadRight h₁ hdead hf.nonemptyT.some hc⟩
  | .mutLoanDeadLeft h₀ h₁ hdead h => ⟨.mutLoanDeadLeft h₀ h₁ hdead h.nonemptyT.some⟩
  | .shrLoanDeadLeft h₀ h₁ hdead h => ⟨.shrLoanDeadLeft h₀ h₁ hdead h.nonemptyT.some⟩
  | .mutLoanRight h₀ h₁ h hf =>
      ⟨.mutLoanRight h₀ h₁ h.nonemptyT.some hf.nonemptyT.some⟩
  | .mutLoanSame h₀ h₁ h => ⟨.mutLoanSame h₀ h₁ h.nonemptyT.some⟩
  | .shrLoanRight h₀ h₁ h => ⟨.shrLoanRight h₀ h₁ h.nonemptyT.some⟩
  | .adt h₀ h₁ hlenα hα hlenτ hτ =>
      ⟨.adt h₀ h₁ hlenα hα hlenτ fun j hj => (hτ j hj).nonemptyT.some⟩
  | .cons h₀ h₁ hadt hlenυ hf =>
      ⟨.cons h₀ h₁ hadt.nonemptyT.some hlenυ fun k hk => (hf k hk).nonemptyT.some⟩
  | .consAdt h₀ h₁ hadt hn hft hlenυ hf =>
      ⟨.consAdt 0 h₀ h₁ hadt.nonemptyT.some hn hft hlenυ
        fun k hk => (hf k hk).nonemptyT.some⟩
  | .adtStruct h₀ h₁ hone hadt hft hlenυ hf =>
      ⟨.adtStruct 0 h₀ h₁ hone hadt.nonemptyT.some hft hlenυ
        fun k hk => (hf k hk).nonemptyT.some⟩

/-- Every `SubtypeV` derivation is mirrored by some `SubtypeVT` derivation. -/
theorem SubtypeV.nonemptyT {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : SubtypeV D Δ Γ p a b → Nonempty (SubtypeVT D Δ Γ p a b)
  | .covariant h => ⟨.covariant h.nonemptyT.some⟩
  | .contravariant h => ⟨.contravariant h.nonemptyT.some⟩
  | .invariant h h' => ⟨.invariant h.nonemptyT.some h'.nonemptyT.some⟩

/-- Every `Forgettable` derivation is mirrored by some `ForgettableT` derivation. -/
theorem Forgettable.nonemptyT {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
    {v : Value} : Forgettable D Δ Γ inside v → Nonempty (ForgettableT D Δ Γ inside v)
  | .var h ht himp => ⟨.var h ht himp⟩
  | .box h hf => ⟨.box h hf.nonemptyT.some⟩
  | .tuple h hs => ⟨.tuple h fun i hi => (hs i hi).nonemptyT.some⟩
  | .lit h => ⟨.lit h⟩
  | .mutBorrow h hsub hf => ⟨.mutBorrow h hsub.nonemptyT.some hf.nonemptyT.some⟩
  | .mutBorrowEndable h hsub => ⟨.mutBorrowEndable h hsub.nonemptyT.some⟩
  | .shrBorrow h => ⟨.shrBorrow h⟩
  | .mutLoan h hf hor => ⟨.mutLoan h hf.nonemptyT.some hor⟩
  | .shrLoan h hf hor => ⟨.shrLoan h hf.nonemptyT.some hor⟩
  | .adt h hlenα hlenτ hforget hins hlft hs =>
      ⟨.adt h hlenα hlenτ hforget hins hlft
        fun j hj ins_j hc => (hs j hj ins_j hc).nonemptyT.some⟩
  | .cons h hlenα hlenτ hn hlenυ hs =>
      ⟨.cons h hlenα hlenτ hn hlenυ fun k hk => (hs k hk).nonemptyT.some⟩
  | .struct h hlenα hlenτ hone hft hs =>
      ⟨.struct h hlenα hlenτ hone hft fun k hk => (hs k hk).nonemptyT.some⟩
  | .bot h => ⟨.bot h⟩

end

/-- `Subtype` and `SubtypeT` are interderivable. -/
theorem Subtype.iff_nonemptyT {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    Subtype D Δ Γ a b ↔ Nonempty (SubtypeT D Δ Γ a b) :=
  ⟨Subtype.nonemptyT, fun h => h.some.toProp⟩

/-- `SubtypeV` and `SubtypeVT` are interderivable. -/
theorem SubtypeV.iff_nonemptyT {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : SubtypeV D Δ Γ p a b ↔ Nonempty (SubtypeVT D Δ Γ p a b) :=
  ⟨SubtypeV.nonemptyT, fun h => h.some.toProp⟩

/-- `Forgettable` and `ForgettableT` are interderivable. -/
theorem Forgettable.iff_nonemptyT {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {inside : Bool} {v : Value} :
    Forgettable D Δ Γ inside v ↔ Nonempty (ForgettableT D Δ Γ inside v) :=
  ⟨Forgettable.nonemptyT, fun h => h.some.toProp⟩

/-! ## Heights

The height of a derivation is what the termination measure of `Subtype.trans`
is ultimately built from.  Indexed premises (tuples, ADT arguments, constructor
fields) contribute the maximum over their index range. -/

/-- `maxUpTo n f`: the maximum of `f i` over `i < n`, and `0` when `n = 0`. -/
def maxUpTo : (n : Nat) → ((i : Nat) → i < n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f =>
      max (f n (Nat.lt_succ_self n)) (maxUpTo n fun i hi => f i (Nat.lt_succ_of_lt hi))

theorem le_maxUpTo : ∀ {n : Nat} (f : (i : Nat) → i < n → Nat) (i : Nat) (hi : i < n),
    f i hi ≤ maxUpTo n f := by
  intro n
  induction n with
  | zero => intro _ _ hi; omega
  | succ n ih =>
      intro f i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact le_trans (ih (fun i hi => f i (Nat.lt_succ_of_lt hi)) i h)
          (Nat.le_max_right _ _)
      · subst h
        exact Nat.le_max_left _ _

theorem maxUpTo_le : ∀ {n : Nat} {b : Nat} {f : (i : Nat) → i < n → Nat},
    (∀ i (hi : i < n), f i hi ≤ b) → maxUpTo n f ≤ b := by
  intro n
  induction n with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ n ih =>
      intro b f h
      exact Nat.max_le.mpr
        ⟨h n (Nat.lt_succ_self n),
         ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem maxUpTo_congr : ∀ {n : Nat} {f g : (i : Nat) → i < n → Nat},
    (∀ i (hi : i < n), f i hi = g i hi) → maxUpTo n f = maxUpTo n g := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      intro f g h
      simp only [maxUpTo, h n (Nat.lt_succ_self n),
        ih (f := fun i hi => f i (Nat.lt_succ_of_lt hi))
           (g := fun i hi => g i (Nat.lt_succ_of_lt hi))
           fun i hi => h i (Nat.lt_succ_of_lt hi)]

mutual

/-- The height of a `SubtypeT` derivation. -/
def SubtypeT.height {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    SubtypeT D Δ Γ a b → Nat
  | .refl _ => 1
  | .mutBorrow _ _ _ hp hc => 1 + max hp.height hc.height
  | .shrBorrow _ _ _ _ => 1
  | .mutLoan _ _ _ h => 1 + h.height
  | .shrLoan _ _ _ h => 1 + h.height
  | .box _ _ h => 1 + h.height
  | .tuple (τs := τs) _ _ _ hs => 1 + maxUpTo τs.length fun i hi => (hs i hi).height
  | .bot _ _ hf _ => 1 + hf.height
  | .mutBorrowDeadRight _ _ hf _ _ => 1 + hf.height
  | .shrBorrowDeadRight _ _ hf _ => 1 + hf.height
  | .mutLoanDeadLeft _ _ _ h => 1 + h.height
  | .shrLoanDeadLeft _ _ _ h => 1 + h.height
  | .mutLoanRight _ _ h hf => 1 + max h.height hf.height
  | .mutLoanSame _ _ h => 1 + h.height
  | .shrLoanRight _ _ h => 1 + h.height
  | .adt (τs := τs) _ _ _ _ _ hτ => 1 + maxUpTo τs.length fun j hj => (hτ j hj).height
  | .cons (υs := υs) _ _ hadt _ hf =>
      1 + max hadt.height (maxUpTo υs.length fun k hk => (hf k hk).height)
  | .consAdt (υs := υs) _ _ _ hadt _ _ _ hf =>
      1 + max hadt.height (maxUpTo υs.length fun k hk => (hf k hk).height)
  | .adtStruct (τf := τf) _ _ _ _ hadt _ _ hf =>
      1 + max hadt.height (maxUpTo τf.length fun k hk => (hf k hk).height)

/-- The height of a `SubtypeVT` derivation. -/
def SubtypeVT.height {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : SubtypeVT D Δ Γ p a b → Nat
  | .covariant h => 1 + h.height
  | .contravariant h => 1 + h.height
  | .invariant h h' => 1 + max h.height h'.height

/-- The height of a `ForgettableT` derivation. -/
def ForgettableT.height {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
    {v : Value} : ForgettableT D Δ Γ inside v → Nat
  | .var _ _ _ => 1
  | .box _ hf => 1 + hf.height
  | .tuple (τs := τs) _ hs => 1 + maxUpTo τs.length fun i hi => (hs i hi).height
  | .lit _ => 1
  | .mutBorrow _ hsub hf => 1 + max hsub.height hf.height
  | .mutBorrowEndable _ hsub => 1 + hsub.height
  | .shrBorrow _ => 1
  | .mutLoan _ hf _ => 1 + hf.height
  | .shrLoan _ hf _ => 1 + hf.height
  | .adt (τs := τs) (C := C) _ _ _ _ _ _ hs =>
      1 + maxUpTo τs.length fun j hj =>
        match hc : C.vars[j]? with
        | some (some inside_j) => (hs j hj inside_j hc).height
        | _ => 0
  | .cons (υs := υs) _ _ _ _ _ hs => 1 + maxUpTo υs.length fun k hk => (hs k hk).height
  | .struct (τf := τf) _ _ _ _ _ hs => 1 + maxUpTo τf.length fun k hk => (hs k hk).height
  | .bot _ => 1

end

/-! ## Context weakening

`Subtype-MutableLoan-Right` compares its premise under `Γ.kill α`, so composing
it with a derivation living in `Γ` needs that derivation transported to the
killed context.  The transport is *height-preserving*, which is what makes the
termination measure of `Subtype.trans` survive that rule. -/

mutual

/-- `SubtypeT` is preserved by context weakening, constructor by constructor. -/
def SubtypeT.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {a b : Value}
    (hΓ : Ctx.Le Γ Γ') : SubtypeT D Δ Γ a b → SubtypeT D Δ Γ' a b
  | .refl he => .refl he
  | .mutBorrow h₀ h₁ hle hp hc =>
      .mutBorrow h₀ h₁ (hΓ.lftLe hle) (hp.mono hΓ) (hc.mono hΓ)
  | .shrBorrow h₀ h₁ hle hs => .shrBorrow h₀ h₁ (hΓ.lftLe hle) (hs.mono hΓ)
  | .mutLoan h₀ h₁ hle h => .mutLoan h₀ h₁ (hΓ.lftLe hle) (h.mono hΓ)
  | .shrLoan h₀ h₁ hle h => .shrLoan h₀ h₁ (hΓ.lftLe hle) (h.mono hΓ)
  | .box h₀ h₁ h => .box h₀ h₁ (h.mono hΓ)
  | .tuple h₀ h₁ hlen hs => .tuple h₀ h₁ hlen fun i hi => (hs i hi).mono hΓ
  | .bot h₀ h₁ hf hc => .bot h₀ h₁ (hf.mono hΓ) hc
  | .mutBorrowDeadRight h₁ hdead hf hpc hc =>
      .mutBorrowDeadRight h₁ (hΓ.lftDead hdead) (hf.mono hΓ) hpc hc
  | .shrBorrowDeadRight h₁ hdead hf hc =>
      .shrBorrowDeadRight h₁ (hΓ.lftDead hdead) (hf.mono hΓ) hc
  | .mutLoanDeadLeft h₀ h₁ hdead h =>
      .mutLoanDeadLeft h₀ h₁ (hΓ.lftDead hdead) (h.mono hΓ)
  | .shrLoanDeadLeft h₀ h₁ hdead h =>
      .shrLoanDeadLeft h₀ h₁ (hΓ.lftDead hdead) (h.mono hΓ)
  | .mutLoanRight h₀ h₁ h hf =>
      .mutLoanRight h₀ h₁ (h.mono (hΓ.kill _)) (hf.mono hΓ)
  | .mutLoanSame h₀ h₁ h => .mutLoanSame h₀ h₁ (h.mono hΓ)
  | .shrLoanRight h₀ h₁ h => .shrLoanRight h₀ h₁ (h.mono hΓ)
  | .adt h₀ h₁ hlenα hα hlenτ hτ =>
      .adt h₀ h₁ hlenα (fun i hi => LftComp.mono hΓ (hα i hi)) hlenτ
        fun j hj => (hτ j hj).mono hΓ
  | .cons h₀ h₁ hadt hlenυ hf =>
      .cons h₀ h₁ (hadt.mono hΓ) hlenυ fun k hk => (hf k hk).mono hΓ
  | .consAdt s h₀ h₁ hadt hn hft hlenυ hf =>
      .consAdt s h₀ h₁ (hadt.mono hΓ) hn hft hlenυ fun k hk => (hf k hk).mono hΓ
  | .adtStruct s h₀ h₁ hone hadt hft hlenυ hf =>
      .adtStruct s h₀ h₁ hone (hadt.mono hΓ) hft hlenυ fun k hk => (hf k hk).mono hΓ

/-- `SubtypeVT` is preserved by context weakening. -/
def SubtypeVT.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {p : Variance}
    {a b : Value} (hΓ : Ctx.Le Γ Γ') :
    SubtypeVT D Δ Γ p a b → SubtypeVT D Δ Γ' p a b
  | .covariant h => .covariant (h.mono hΓ)
  | .contravariant h => .contravariant (h.mono hΓ)
  | .invariant h h' => .invariant (h.mono hΓ) (h'.mono hΓ)

/-- `ForgettableT` is preserved by context weakening. -/
def ForgettableT.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {inside : Bool}
    {v : Value} (hΓ : Ctx.Le Γ Γ') :
    ForgettableT D Δ Γ inside v → ForgettableT D Δ Γ' inside v
  | .var h ht himp => .var h ht himp
  | .box h hf => .box h (hf.mono hΓ)
  | .tuple h hs => .tuple h fun i hi => (hs i hi).mono hΓ
  | .lit h => .lit h
  | .mutBorrow h hsub hf => .mutBorrow h (hsub.mono (hΓ.kill _)) (hf.mono hΓ)
  | .mutBorrowEndable h hsub => .mutBorrowEndable h (hsub.mono hΓ)
  | .shrBorrow h => .shrBorrow h
  | .mutLoan h hf hor =>
      .mutLoan h (hf.mono hΓ) (hor.imp id fun hd => hΓ.lftDead hd)
  | .shrLoan h hf hor =>
      .shrLoan h (hf.mono hΓ) (hor.imp id fun hd => hΓ.lftDead hd)
  | .adt h hlenα hlenτ hforget hins hlft hs =>
      .adt h hlenα hlenτ hforget hins (hlft.mono hΓ)
        fun j hj ins_j hc => (hs j hj ins_j hc).mono hΓ
  | .cons h hlenα hlenτ hn hlenυ hs =>
      .cons h hlenα hlenτ hn hlenυ fun k hk => (hs k hk).mono hΓ
  | .struct h hlenα hlenτ hone hft hs =>
      .struct h hlenα hlenτ hone hft fun k hk => (hs k hk).mono hΓ
  | .bot h => .bot h

end

mutual

/-- Context weakening preserves the height of a `SubtypeT` derivation. -/
theorem SubtypeT.height_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {a b : Value} :
    ∀ (h : SubtypeT D Δ Γ a b) (hΓ : Ctx.Le Γ Γ'), (h.mono hΓ).height = h.height
  | .refl _, _ => rfl
  | .mutBorrow _ _ _ hp hc, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height, hp.height_mono hΓ, hc.height_mono hΓ]
  | .shrBorrow _ _ _ _, _ => rfl
  | .mutLoan _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height, h.height_mono hΓ]
  | .shrLoan _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height, h.height_mono hΓ]
  | .box _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height, h.height_mono hΓ]
  | .tuple _ _ _ hs, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height]
      exact congrArg _ (maxUpTo_congr fun i hi => (hs i hi).height_mono hΓ)
  | .bot _ _ hf _, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height, hf.height_mono hΓ]
  | .mutBorrowDeadRight _ _ hf _ _, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height, hf.height_mono hΓ]
  | .shrBorrowDeadRight _ _ hf _, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height, hf.height_mono hΓ]
  | .mutLoanDeadLeft _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height, h.height_mono hΓ]
  | .shrLoanDeadLeft _ _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height, h.height_mono hΓ]
  | .mutLoanRight _ _ h hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height, h.height_mono (hΓ.kill _),
        hf.height_mono hΓ]
  | .mutLoanSame _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height, h.height_mono hΓ]
  | .shrLoanRight _ _ h, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height, h.height_mono hΓ]
  | .adt _ _ _ _ _ hτ, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height]
      exact congrArg _ (maxUpTo_congr fun j hj => (hτ j hj).height_mono hΓ)
  | .cons _ _ hadt _ hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height, hadt.height_mono hΓ,
        maxUpTo_congr fun k hk => (hf k hk).height_mono hΓ]
  | .consAdt _ _ _ hadt _ _ _ hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height, hadt.height_mono hΓ,
        maxUpTo_congr fun k hk => (hf k hk).height_mono hΓ]
  | .adtStruct _ _ _ _ hadt _ _ hf, hΓ => by
      simp only [SubtypeT.mono, SubtypeT.height, hadt.height_mono hΓ,
        maxUpTo_congr fun k hk => (hf k hk).height_mono hΓ]

/-- Context weakening preserves the height of a `SubtypeVT` derivation. -/
theorem SubtypeVT.height_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} :
    ∀ (h : SubtypeVT D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ'), (h.mono hΓ).height = h.height
  | .covariant h, hΓ => by
      simp only [SubtypeVT.mono, SubtypeVT.height, h.height_mono hΓ]
  | .contravariant h, hΓ => by
      simp only [SubtypeVT.mono, SubtypeVT.height, h.height_mono hΓ]
  | .invariant h h', hΓ => by
      simp only [SubtypeVT.mono, SubtypeVT.height, h.height_mono hΓ, h'.height_mono hΓ]

/-- Context weakening preserves the height of a `ForgettableT` derivation. -/
theorem ForgettableT.height_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {inside : Bool} {v : Value} :
    ∀ (h : ForgettableT D Δ Γ inside v) (hΓ : Ctx.Le Γ Γ'),
      (h.mono hΓ).height = h.height
  | .var _ _ _, _ => rfl
  | .box _ hf, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.height, hf.height_mono hΓ]
  | .tuple _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.height]
      exact congrArg _ (maxUpTo_congr fun i hi => (hs i hi).height_mono hΓ)
  | .lit _, _ => rfl
  | .mutBorrow _ hsub hf, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.height, hsub.height_mono (hΓ.kill _),
        hf.height_mono hΓ]
  | .mutBorrowEndable _ hsub, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.height, hsub.height_mono hΓ]
  | .shrBorrow _, _ => rfl
  | .mutLoan _ hf _, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.height, hf.height_mono hΓ]
  | .shrLoan _ hf _, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.height, hf.height_mono hΓ]
  | .adt (C := C) _ _ _ _ _ _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.height]
      refine congrArg _ (maxUpTo_congr fun j hj => ?_)
      split
      case _ ins_j hc => exact (hs j hj ins_j hc).height_mono hΓ
      case _ => rfl
  | .cons _ _ _ _ _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.height]
      exact congrArg _ (maxUpTo_congr fun k hk => (hs k hk).height_mono hΓ)
  | .struct _ _ _ _ _ hs, hΓ => by
      simp only [ForgettableT.mono, ForgettableT.height]
      exact congrArg _ (maxUpTo_congr fun k hk => (hs k hk).height_mono hΓ)
  | .bot _, _ => rfl

end

end BorrowCheck.BC
