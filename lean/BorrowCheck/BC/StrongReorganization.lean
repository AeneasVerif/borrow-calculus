/-
  BorrowCheck.BC.StrongReorganization — Strong reorganization

  See `doc/BC/17-strong-reorg.typ`.
-/
module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- `has_dead_borrow(𝒟, Γ, τ)`: `τ` may use a lifetime dead in `Γ`, through a
    borrow or as an ADT lifetime argument (ADTs are opaque, so their lifetime
    arguments are conservatively treated as if they were used by a borrow). Loan
    lifetimes are ignored, and so are the activation lifetime `α?` of a
    reserved borrow (ending it activates the borrow) and the lifetimes of a
    reserved loan. A function pointer, and an ADT argument at a `Call`
    parameter, count as soon as one of their lifetimes is dead
    (`Γ ⊢ live(τ)` does not hold) (`doc/BC/17-strong-reorg.typ`).

    The reference defines `has_dead_borrow` by equations; it is mechanized as an
    inductive predicate, so that its lifetime metavariables range over optional
    *free* lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention). The equations whose
    right-hand side is `false` have no constructor; a disjunction gives one
    constructor per disjunct; the conditional `if Γ ⊢ dead(α?) then A else B` of
    the reserved-loan equation gives constructors with the premise `Γ ⊢ dead(α?)`
    (for `A`) or `¬ (Γ ⊢ dead(α?))` (for each disjunct of `B`). The bounds of the
    existential indices are implicit in the reference (they are indices of the
    vectors of the type) and explicit in Lean. -/
@[rules "Types that may use a dead lifetime", "HasDeadBorrow",
  typst "phasdeadborrow" [true, true, true] false]
inductive Value.HasDeadBorrow (D : DeclCtx) (Γ : LftCtx) : Value → Prop where
  /-- HasDeadBorrow-Tuple -/
  | tuple : ∀ {v : Value} {τs : List Value} {i : Nat},
      v = .tuple τs →
      (hi : i < τs.length) →
      HasDeadBorrow D Γ τs[i] →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-Adt-Lifetime: the first disjunct of the ADT equation. -/
  | adtLifetime : ∀ {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value} {i : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (hi : i < αs.length) →
      LftDead Γ αs[i] →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-Adt-Arg: the second disjunct of the ADT equation. -/
  | adtArg : ∀ {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (hj : j < τs.length) →
      HasDeadBorrow D Γ τs[j] →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-Adt-Call: the third disjunct of the ADT equation: an
      argument at a `Call` parameter has a lifetime that is not live. -/
  | adtCall : ∀ {v : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hj : j < τs.length) →
      T_d.callClause j = true →
      ¬ Value.AllLiveLifetimes Γ τs[j] →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-Cons -/
  | cons : ∀ {v : Value} {T : String} {n : Nat} {τs υs : List Value}
      {k : Nat},
      v = .cons T n τs υs →
      (hk : k < υs.length) →
      HasDeadBorrow D Γ υs[k] →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-Box -/
  | box : ∀ {v τ : Value},
      v = .box τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-MutBorrow-Dead -/
  | mutBorrowDead : ∀ {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-MutBorrow-Promised -/
  | mutBorrowPromised : ∀ {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      HasDeadBorrow D Γ τ_p →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-MutBorrow-Current -/
  | mutBorrowCurrent : ∀ {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      HasDeadBorrow D Γ τ_c →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-SharedBorrow-Dead -/
  | shrBorrowDead : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      LftDead Γ α →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-SharedBorrow -/
  | shrBorrow : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-ReservedBorrow-Dead -/
  | resBorrowDead : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftDead Γ β →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-ReservedBorrow-Promised -/
  | resBorrowPromised : ∀ {v : Value} {α β : Option Lifetime}
      {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      HasDeadBorrow D Γ τ_p →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-ReservedBorrow-Future -/
  | resBorrowFuture : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      HasDeadBorrow D Γ τ_f →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-MutLoan -/
  | mutLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-SharedLoan -/
  | shrLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-ReservedLoan-Dead: the `then` branch of the reserved-loan
      equation. -/
  | resLoanDead : ∀ {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      HasDeadBorrow D Γ τ_f →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-ReservedLoan-Promised: the first disjunct of the `else`
      branch of the reserved-loan equation. -/
  | resLoanPromised : ∀ {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      ¬ LftDead Γ α →
      HasDeadBorrow D Γ τ_p →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-ReservedLoan-Current: the second disjunct of the `else`
      branch of the reserved-loan equation. -/
  | resLoanCurrent : ∀ {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      ¬ LftDead Γ α →
      HasDeadBorrow D Γ τ_c →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-ReservedLoan-Future: the third disjunct of the `else`
      branch of the reserved-loan equation. -/
  | resLoanFuture : ∀ {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      ¬ LftDead Γ α →
      HasDeadBorrow D Γ τ_f →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-FnPtr -/
  | fnPtr : ∀ {v : Value} {n : Nat}
      {C : List LftVarConstraint} {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ →
      ¬ Value.AllLiveLifetimes Γ (.fnPtr n C τs τ) →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-IfThenElse-Left -/
  | ifThenElseLeft : ∀ {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      HasDeadBorrow D Γ τ₀ →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-IfThenElse-Right -/
  | ifThenElseRight : ∀ {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      HasDeadBorrow D Γ τ₁ →
      HasDeadBorrow D Γ v

noncomputable instance (D : DeclCtx) (Γ : LftCtx) (τ : Value) :
    Decidable (τ.HasDeadBorrow D Γ) :=
  Classical.propDecidable _

/-- `strong_endable(𝒟, Δ, Γ, τ)`: recursive strong endability of a BC type in the
    supplied target context (`doc/BC/17-strong-reorg.typ`).
    The outermost borrow or ADT satisfying `has_dead_borrow` is replaced by a
    bottom when strongly ending, so it must be forgettable in `Γ` — that is
    exactly what makes the regularly ended value a subtype of that bottom.
    Because the replaced value is the outermost one that may use a dead
    lifetime, replacements only happen at positive positions, so no polarity
    is tracked; the only exception would be the promised type `τ_p` of a
    reserved loan, for which `¬ has_dead_borrow(𝒟, Γ, τ_p)` is required.
    A function pointer is handled like an ADT, except that a replaced one
    imposes no condition (`true`).

    The reference defines `strong_endable` by equations; it is mechanized as an
    inductive predicate, so that its lifetime metavariables range over optional
    *free* lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention). A conditional
    `if P then A else B` gives a constructor with the premise `P` for `A` and
    one with the premise `¬ P` for `B` (the `then` constructor first); the
    conjunct `Γ ⊢ α? ≤ β?` of the reserved borrow and loan equations is
    repeated in each of their constructors. -/
@[rules "Strong endability of a BC type", "StrongEndable",
  typst "pstrongendable" [true, true, true, true] false]
inductive Value.StrongEndable (D : DeclCtx) (Δ : TyVarCtx) : LftCtx → Value → Prop where
  /-- StrongEndable-Literal -/
  | lit : ∀ {Γ : LftCtx} {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Var -/
  | var : ∀ {Γ : LftCtx} {v : Value} {a : String},
      v = .var a →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), StrongEndable D Δ Γ τs[i]) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Adt-Dead: the `then` branch of the ADT equation. -/
  | adtDead : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.adt T (αs.map LftVar.ofOpt) τs) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Adt: the `else` branch of the ADT equation. -/
  | adt : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      ¬ (Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      (∀ j (hj : j < τs.length), StrongEndable D Δ Γ τs[j]) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Cons -/
  | cons : ∀ {Γ : LftCtx} {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), StrongEndable D Δ Γ υs[k]) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Box -/
  | box : ∀ {Γ : LftCtx} {v τ : Value},
      v = .box τ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  /-- StrongEndable-MutBorrow-Dead: the `then` branch of the mutable-borrow
      equation. -/
  | mutBorrowDead : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      (Value.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-MutBorrow-Live: the `else` branch of the mutable-borrow
      equation. -/
  | mutBorrowLive : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      ¬ (Value.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ τ_p →
      StrongEndable D Δ Γ τ_c →
      StrongEndable D Δ Γ v
  /-- StrongEndable-SharedBorrow-Dead: the `then` branch of the shared-borrow
      equation. -/
  | shrBorrowDead : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      (Value.shrBorrow α τ).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.shrBorrow α τ) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-SharedBorrow-Live: the `else` branch of the shared-borrow
      equation. -/
  | shrBorrowLive : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      ¬ (Value.shrBorrow α τ).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  /-- StrongEndable-ReservedBorrow-Activate: the `then` branch of the
      reserved-borrow equation. -/
  | resBorrowActivate : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLe Γ α β →
      LftDead Γ α →
      StrongEndable D Δ Γ (.mutBorrow β τ_f τ_p) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-ReservedBorrow-Dead: the `else if` branch of the
      reserved-borrow equation. -/
  | resBorrowDead : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLe Γ α β →
      ¬ LftDead Γ α →
      (Value.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.resBorrow α τ_p β τ_f) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-ReservedBorrow-Live: the `else` branch of the
      reserved-borrow equation. -/
  | resBorrowLive : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLe Γ α β →
      ¬ LftDead Γ α →
      ¬ (Value.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ τ_p →
      StrongEndable D Δ Γ τ_f →
      StrongEndable D Δ Γ v
  /-- StrongEndable-MutLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  /-- StrongEndable-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  /-- StrongEndable-ReservedLoan-Activate: the `then` branch of the
      reserved-loan equation. -/
  | resLoanActivate : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLe Γ α β →
      LftDead Γ α →
      Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) →
      StrongEndable D Δ Γ (.mutLoan β τ_f) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-ReservedLoan-Live: the `else` branch of the reserved-loan
      equation. -/
  | resLoanLive : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLe Γ α β →
      ¬ LftDead Γ α →
      ¬ τ_p.HasDeadBorrow D Γ →
      StrongEndable D Δ Γ τ_p →
      StrongEndable D Δ Γ τ_c →
      StrongEndable D Δ Γ τ_f →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Bottom -/
  | bot : ∀ {Γ : LftCtx} {v τ : Value},
      v = .bot τ →
      StrongEndable D Δ Γ v
  /-- StrongEndable-FnPtr-Dead: the `then` branch of the function-pointer
      equation. -/
  | fnPtrDead : ∀ {Γ : LftCtx} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ →
      (Value.fnPtr n C τs τ).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ v
  /-- StrongEndable-FnPtr-Live: the `else` branch of the function-pointer
      equation. -/
  | fnPtrLive : ∀ {Γ : LftCtx} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      ¬ (Value.fnPtr n C τs τ).HasDeadBorrow D Γ →
      Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).lifetimes) →
      (∀ k (hk : k < τs.length),
        StrongEndable D Δ (Γ.addLives βs) (τs[k].openBody (βs.map some))) →
      StrongEndable D Δ (Γ.addLives βs) (τ.openBody (βs.map some)) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Symbolic -/
  | symbolic : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      StrongEndable D Δ Γ v
  /-- StrongEndable-IfThenElse -/
  | ifThenElse : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      StrongEndable D Δ Γ τ₀ →
      StrongEndable D Δ Γ τ₁ →
      StrongEndable D Δ Γ v

/-- `strong_endable(𝒟, Δ, Γ, Ω) ::= ∀ (x, τ) ∈ Ω, strong_endable(𝒟, Δ, Γ, τ)`:
    strong endability lifted pointwise to environments
    (`doc/BC/17-strong-reorg.typ`). -/
@[typst "pstrongendableenv" [true, true, true, true] false]
def Env.StrongEndable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) : Prop :=
  ∀ x τ, (x, τ) ∈ Ω.bindings → τ.StrongEndable D Δ Γ

/-- `𝒟, Δ, Γ ⊢ τ ≃_s τ'`: strong lifetime ending removes dead loans and replaces
    with compatible bottom values the outermost borrows and ADTs that may use a
    lifetime dead in `Γ` (`has_dead_borrow`) (`doc/BC/17-strong-reorg.typ`). -/
@[rules "BC strong lifetime-ending rules", "StrongEnd",
  typst "jstrongend" [true, true, true, true, true]]
inductive Value.StrongEndLifetimes (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx →
    Value → Value → Prop where
  /-- StrongEnd-Literal -/
  | lit : ∀ {Γ : LftCtx} {v v' : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      v' = .lit τ_lit →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Var -/
  | var : ∀ {Γ : LftCtx} {v v' : Value} {a : String},
      v = .var a →
      v' = .var a →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Box -/
  | box : ∀ {Γ : LftCtx} {v v' τ τ' : Value},
      v = .box τ →
      v' = .box τ' →
      StrongEndLifetimes D Δ Γ τ τ' →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-MutBorrow-Dead -/
  | mutBorrowDead : ∀ {Γ : LftCtx} {v v' τ_p τ_c τ_b : Value}
      {α : Option Lifetime},
      v = .mutBorrow α τ_p τ_c →
      v' = .bot τ_b →
      (Value.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      Compat D τ_b (.mutBorrow α τ_p τ_c) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-MutBorrow-Live -/
  | mutBorrowLive : ∀ {Γ : LftCtx} {v v' τ_p τ_c τ'_p τ'_c : Value}
      {α : Option Lifetime},
      v = .mutBorrow α τ_p τ_c →
      v' = .mutBorrow α τ'_p τ'_c →
      ¬ (Value.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      StrongEndLifetimes D Δ Γ τ_p τ'_p →
      StrongEndLifetimes D Δ Γ τ_c τ'_c →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-SharedBorrow-Dead -/
  | shrBorrowDead : ∀ {Γ : LftCtx} {v v' τ τ_b : Value}
      {α : Option Lifetime},
      v = .shrBorrow α τ →
      v' = .bot τ_b →
      (Value.shrBorrow α τ).HasDeadBorrow D Γ →
      Compat D τ_b (.shrBorrow α τ) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-SharedBorrow-Live -/
  | shrBorrowLive : ∀ {Γ : LftCtx} {v v' τ τ' : Value}
      {α : Option Lifetime},
      v = .shrBorrow α τ →
      v' = .shrBorrow α τ' →
      ¬ (Value.shrBorrow α τ).HasDeadBorrow D Γ →
      StrongEndLifetimes D Δ Γ τ τ' →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-ReservedBorrow-Activate -/
  | resBorrowActivate : ∀ {Γ : LftCtx} {v τ' τ_p τ_f : Value} {α β : Option Lifetime},
      v = .resBorrow α τ_p β τ_f →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ (.mutBorrow β τ_f τ_p) τ' →
      StrongEndLifetimes D Δ Γ v τ'
  /-- StrongEnd-ReservedBorrow-Dead: a reserved borrow whose activation
      lifetime is live but that may use a dead lifetime is replaced by a
      compatible bottom. -/
  | resBorrowDead : ∀ {Γ : LftCtx} {v v' τ_p τ_f τ_b : Value} {α β : Option Lifetime},
      v = .resBorrow α τ_p β τ_f →
      v' = .bot τ_b →
      LftLiveNonempty Γ α →
      (Value.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      Compat D τ_b (.resBorrow α τ_p β τ_f) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-ReservedBorrow-Live -/
  | resBorrowLive : ∀ {Γ : LftCtx} {v v' τ_p τ'_p τ_f τ'_f : Value}
      {α β : Option Lifetime},
      v = .resBorrow α τ_p β τ_f →
      v' = .resBorrow α τ'_p β τ'_f →
      LftLiveNonempty Γ α →
      ¬ (Value.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      StrongEndLifetimes D Δ Γ τ_p τ'_p →
      StrongEndLifetimes D Δ Γ τ_f τ'_f →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-MutLoan-Dead -/
  | mutLoanDead : ∀ {Γ : LftCtx} {v τ τ' : Value}
      {α : Option Lifetime},
      v = .mutLoan α τ →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ τ τ' →
      StrongEndLifetimes D Δ Γ v τ'
  /-- StrongEnd-MutLoan-Live -/
  | mutLoanLive : ∀ {Γ : LftCtx} {v v' τ τ' : Value}
      {α : Option Lifetime},
      v = .mutLoan α τ →
      v' = .mutLoan α τ' →
      LftLiveNonempty Γ α →
      StrongEndLifetimes D Δ Γ τ τ' →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-SharedLoan-Dead -/
  | shrLoanDead : ∀ {Γ : LftCtx} {v τ τ' : Value}
      {α : Option Lifetime},
      v = .shrLoan α τ →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ τ τ' →
      StrongEndLifetimes D Δ Γ v τ'
  /-- StrongEnd-SharedLoan-Live -/
  | shrLoanLive : ∀ {Γ : LftCtx} {v v' τ τ' : Value}
      {α : Option Lifetime},
      v = .shrLoan α τ →
      v' = .shrLoan α τ' →
      LftLiveNonempty Γ α →
      StrongEndLifetimes D Δ Γ τ τ' →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-ReservedLoan-Activate -/
  | resLoanActivate : ∀ {Γ : LftCtx} {v τ' τ_p τ_c τ_f : Value} {α β : Option Lifetime},
      v = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ (.mutLoan β τ_f) τ' →
      StrongEndLifetimes D Δ Γ v τ'
  /-- StrongEnd-ReservedLoan-Live -/
  | resLoanLive : ∀ {Γ : LftCtx} {v v' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
      {α β : Option Lifetime},
      v = .resLoan α τ_p τ_c β τ_f →
      v' = .resLoan α τ'_p τ'_c β τ'_f →
      LftLiveNonempty Γ α →
      StrongEndLifetimes D Δ Γ τ_p τ'_p →
      StrongEndLifetimes D Δ Γ τ_c τ'_c →
      StrongEndLifetimes D Δ Γ τ_f τ'_f →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Bottom: as for `End-Bottom`, the annotation may be replaced by
      any compatible type. -/
  | bot : ∀ {Γ : LftCtx} {v v' τ τ' : Value},
      v = .bot τ →
      v' = .bot τ' →
      Compat D τ τ' →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-FnPtr-Dead: a function pointer satisfying `has_dead_borrow` (it
      may use a dead lifetime) is replaced by a compatible bottom. -/
  | fnPtrDead : ∀ {Γ : LftCtx} {v v' τ τ_b : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value},
      v = .fnPtr n C τs τ →
      v' = .bot τ_b →
      (Value.fnPtr n C τs τ).HasDeadBorrow D Γ →
      Compat D τ_b (.fnPtr n C τs τ) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-FnPtr-Live: the binder is opened with fresh lifetimes, made live,
      and closed back; the constraints are ended with `endConstraints`. As in
      `End-FnPtr`, `open(βs, C)` is the coercion of constraints `C_o` between
      optional free lifetimes, which the rule ends instead (coercion artefact
      `open(βs, C) = ↑C_o` of the ⚠ Convention of `doc/BC/01-grammar.typ`). -/
  | fnPtrLive : ∀ {Γ : LftCtx} {Γ' : LftCtx} {v v' τ τ' τ'' : Value} {n : Nat}
      {C C' : List LftVarConstraint} {C_o : List LftOptConstraint}
      {τs τs' τs'' : List Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      v' = .fnPtr n C' τs' τ' →
      ¬ (Value.fnPtr n C τs τ).HasDeadBorrow D Γ →
      Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).lifetimes) →
      Γ' = Γ.addLives βs →
      (hlen : τs.length = τs'.length) →
      (hlen' : τs'.length = τs''.length) →
      /- `∀ k. StrongEnd(…, τ''_k) ∧ τ'_k = close(βs, τ''_k)` is split in two
         premises: Lean does not accept the judgement nested inside a
         conjunction -/
      (∀ k (hk : k < τs.length),
        StrongEndLifetimes D Δ Γ' (τs[k].openBody (βs.map some)) τs''[k]) →
      (∀ k (hk : k < τs.length), τs'[k] = τs''[k].closeBody βs) →
      StrongEndLifetimes D Δ Γ' (τ.openBody (βs.map some)) τ'' →
      τ' = τ''.closeBody βs →
      LftVarConstraint.openBody (βs.map some) C = C_o.map LftOptConstraint.toVar →
      C' = LftOptConstraint.closeBody βs (endConstraints Γ' C_o) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {v v' : Value} {τs τs' : List Value},
      v = .tuple τs →
      v' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), StrongEndLifetimes D Δ Γ τs[i] τs'[i]) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Adt-Dead: as for borrows, an ADT that may use a dead lifetime
      is replaced by a compatible bottom. -/
  | adtDead : ∀ {Γ : LftCtx} {v v' τ_b : Value} {T : String}
      {αs : List (Option Lifetime)} {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      v' = .bot τ_b →
      (Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      Compat D τ_b (.adt T (αs.map LftVar.ofOpt) τs) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Adt -/
  | adt : ∀ {Γ : LftCtx} {v v' : Value} {T : String}
      {αs : List (Option Lifetime)} {τs τs' : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      v' = .adt T (αs.map LftVar.ofOpt) τs' →
      ¬ (Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), StrongEndLifetimes D Δ Γ τs[j] τs'[j]) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Cons -/
  | cons : ∀ {Γ : LftCtx} {v v' : Value} {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      v = .cons T n τs υs →
      v' = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), StrongEndLifetimes D Δ Γ υs[k] υs'[k]) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Symbolic -/
  | symbolic : ∀ {Γ : LftCtx} {v v' : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      v' = .symbolic s τ_lit →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-IfThenElse -/
  | ifThenElse : ∀ {Γ : LftCtx} {v v' τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      v = .ifThenElse s τ₀ τ₁ →
      v' = .ifThenElse s τ'₀ τ'₁ →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ₁ τ'₁ →
      StrongEndLifetimes D Δ Γ v v'

/-- `𝒟, Δ, Γ ⊢ Ω ≃_s Ω'`: strong ending lifted pointwise to environments. With
    `Ω = [(x_i, τ_i)]_i`, `∃ (τs'). Ω' = [(x_i, τ'_i)]_i ∧ ∀ i. 𝒟, Δ, Γ ⊢ τ_i ≃_s τ'_i`
    (`doc/BC/17-strong-reorg.typ`). The length equality of `τs'` is implicit in
    the reference (`i` ranges over the indices of `Ω`). -/
@[typst "jstrongend" [true, true, true, true, true]]
def Env.StrongEndLifetimes (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ τs' : List Value, ∃ _hlen : τs'.length = Ω.bindings.length,
    Ω'.bindings = List.ofFn (fun (i : Fin Ω.bindings.length) => (Ω.bindings[i].1, τs'[i])) ∧
    ∀ i (hi : i < Ω.bindings.length),
      Value.StrongEndLifetimes D Δ Γ Ω.bindings[i].2 τs'[i]

/-! ### DocGen annotations -/
attribute [docRule "Tuple"] Value.HasDeadBorrow.tuple
attribute [docRule "Adt-Lifetime"] Value.HasDeadBorrow.adtLifetime
attribute [docRule "Adt-Arg"] Value.HasDeadBorrow.adtArg
attribute [docRule "Adt-Call"] Value.HasDeadBorrow.adtCall
attribute [docRule "Cons"] Value.HasDeadBorrow.cons
attribute [docRule "Box"] Value.HasDeadBorrow.box
attribute [docRule "MutBorrow-Dead"] Value.HasDeadBorrow.mutBorrowDead
attribute [docRule "MutBorrow-Promised"] Value.HasDeadBorrow.mutBorrowPromised
attribute [docRule "MutBorrow-Current"] Value.HasDeadBorrow.mutBorrowCurrent
attribute [docRule "SharedBorrow-Dead"] Value.HasDeadBorrow.shrBorrowDead
attribute [docRule "SharedBorrow"] Value.HasDeadBorrow.shrBorrow
attribute [docRule "ReservedBorrow-Dead"] Value.HasDeadBorrow.resBorrowDead
attribute [docRule "ReservedBorrow-Promised"] Value.HasDeadBorrow.resBorrowPromised
attribute [docRule "ReservedBorrow-Future"] Value.HasDeadBorrow.resBorrowFuture
attribute [docRule "MutLoan"] Value.HasDeadBorrow.mutLoan
attribute [docRule "SharedLoan"] Value.HasDeadBorrow.shrLoan
attribute [docRule "ReservedLoan-Dead"] Value.HasDeadBorrow.resLoanDead
attribute [docRule "ReservedLoan-Promised"] Value.HasDeadBorrow.resLoanPromised
attribute [docRule "ReservedLoan-Current"] Value.HasDeadBorrow.resLoanCurrent
attribute [docRule "ReservedLoan-Future"] Value.HasDeadBorrow.resLoanFuture
attribute [docRule "FnPtr"] Value.HasDeadBorrow.fnPtr
attribute [docRule "IfThenElse-Left"] Value.HasDeadBorrow.ifThenElseLeft
attribute [docRule "IfThenElse-Right"] Value.HasDeadBorrow.ifThenElseRight
attribute [docRule "Literal"] Value.StrongEndable.lit
attribute [docRule "Var"] Value.StrongEndable.var
attribute [docRule "Tuple"] Value.StrongEndable.tuple
attribute [docRule "Adt-Dead"] Value.StrongEndable.adtDead
attribute [docRule "Adt"] Value.StrongEndable.adt
attribute [docRule "Cons"] Value.StrongEndable.cons
attribute [docRule "Box"] Value.StrongEndable.box
attribute [docRule "MutBorrow-Dead"] Value.StrongEndable.mutBorrowDead
attribute [docRule "MutBorrow-Live"] Value.StrongEndable.mutBorrowLive
attribute [docRule "SharedBorrow-Dead"] Value.StrongEndable.shrBorrowDead
attribute [docRule "SharedBorrow-Live"] Value.StrongEndable.shrBorrowLive
attribute [docRule "ReservedBorrow-Activate"] Value.StrongEndable.resBorrowActivate
attribute [docRule "ReservedBorrow-Dead"] Value.StrongEndable.resBorrowDead
attribute [docRule "ReservedBorrow-Live"] Value.StrongEndable.resBorrowLive
attribute [docRule "MutLoan"] Value.StrongEndable.mutLoan
attribute [docRule "SharedLoan"] Value.StrongEndable.shrLoan
attribute [docRule "ReservedLoan-Activate"] Value.StrongEndable.resLoanActivate
attribute [docRule "ReservedLoan-Live"] Value.StrongEndable.resLoanLive
attribute [docRule "Bottom"] Value.StrongEndable.bot
attribute [docRule "FnPtr-Dead"] Value.StrongEndable.fnPtrDead
attribute [docRule "FnPtr-Live"] Value.StrongEndable.fnPtrLive
attribute [docRule "Symbolic"] Value.StrongEndable.symbolic
attribute [docRule "IfThenElse"] Value.StrongEndable.ifThenElse
attribute [docRule "Literal"] Value.StrongEndLifetimes.lit
attribute [docRule "Var"] Value.StrongEndLifetimes.var
attribute [docRule "Box"] Value.StrongEndLifetimes.box
attribute [docRule "MutBorrow-Dead"] Value.StrongEndLifetimes.mutBorrowDead
attribute [docRule "MutBorrow-Live"] Value.StrongEndLifetimes.mutBorrowLive
attribute [docRule "SharedBorrow-Dead"] Value.StrongEndLifetimes.shrBorrowDead
attribute [docRule "SharedBorrow-Live"] Value.StrongEndLifetimes.shrBorrowLive
attribute [docRule "ReservedBorrow-Activate"] Value.StrongEndLifetimes.resBorrowActivate
attribute [docRule "ReservedBorrow-Dead"] Value.StrongEndLifetimes.resBorrowDead
attribute [docRule "ReservedBorrow-Live"] Value.StrongEndLifetimes.resBorrowLive
attribute [docRule "MutLoan-Dead"] Value.StrongEndLifetimes.mutLoanDead
attribute [docRule "MutLoan-Live"] Value.StrongEndLifetimes.mutLoanLive
attribute [docRule "SharedLoan-Dead"] Value.StrongEndLifetimes.shrLoanDead
attribute [docRule "SharedLoan-Live"] Value.StrongEndLifetimes.shrLoanLive
attribute [docRule "ReservedLoan-Activate"] Value.StrongEndLifetimes.resLoanActivate
attribute [docRule "ReservedLoan-Live"] Value.StrongEndLifetimes.resLoanLive
attribute [docRule "Bottom"] Value.StrongEndLifetimes.bot
attribute [docRule "FnPtr-Dead"] Value.StrongEndLifetimes.fnPtrDead
attribute [docRule "FnPtr-Live"] Value.StrongEndLifetimes.fnPtrLive
attribute [docRule "Tuple"] Value.StrongEndLifetimes.tuple
attribute [docRule "Adt-Dead"] Value.StrongEndLifetimes.adtDead
attribute [docRule "Adt"] Value.StrongEndLifetimes.adt
attribute [docRule "Cons"] Value.StrongEndLifetimes.cons
attribute [docRule "Symbolic"] Value.StrongEndLifetimes.symbolic
attribute [docRule "IfThenElse"] Value.StrongEndLifetimes.ifThenElse

end BorrowCheck.BC

end
