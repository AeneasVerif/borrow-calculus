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
inductive Ty.HasDeadBorrow (D : DeclCtx) (Γ : LftCtx) : Ty → Prop where
  /-- HasDeadBorrow-Tuple -/
  | tuple : ∀ {v : Ty} {τs : List Ty} {i : Nat},
      v = .tuple τs →
      (hi : i < τs.length) →
      HasDeadBorrow D Γ τs[i] →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-Adt-Lifetime: the first disjunct of the ADT equation. -/
  | adtLifetime : ∀ {v : Ty} {T : String} {αs : List (Option Lifetime)}
      {τs : List Ty} {i : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (hi : i < αs.length) →
      LftDead Γ αs[i] →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-Adt-Arg: the second disjunct of the ADT equation. -/
  | adtArg : ∀ {v : Ty} {T : String} {αs : List (Option Lifetime)}
      {τs : List Ty} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (hj : j < τs.length) →
      HasDeadBorrow D Γ τs[j] →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-Adt-Call: the third disjunct of the ADT equation: an
      argument at a `Call` parameter has a lifetime that is not live. -/
  | adtCall : ∀ {v : Ty} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Ty} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hj : j < τs.length) →
      T_d.varIsCall j = true →
      ¬ Ty.LiveLifetimes Γ τs[j] →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-Cons -/
  | cons : ∀ {v : Ty} {T : String} {n : Nat} {τs υs : List Ty}
      {k : Nat},
      v = .cons T n τs υs →
      (hk : k < υs.length) →
      HasDeadBorrow D Γ υs[k] →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-Box -/
  | box : ∀ {v τ : Ty},
      v = .box τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-MutBorrow-Dead -/
  | mutBorrowDead : ∀ {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-MutBorrow-Promised -/
  | mutBorrowPromised : ∀ {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      HasDeadBorrow D Γ τ_p →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-MutBorrow-Current -/
  | mutBorrowCurrent : ∀ {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      HasDeadBorrow D Γ τ_c →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-SharedBorrow-Dead -/
  | shrBorrowDead : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrBorrow α τ →
      LftDead Γ α →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-SharedBorrow -/
  | shrBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrBorrow α τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-ReservedBorrow-Dead -/
  | resBorrowDead : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      LftDead Γ β →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-ReservedBorrow-Promised -/
  | resBorrowPromised : ∀ {v : Ty} {α β : Option Lifetime}
      {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      HasDeadBorrow D Γ τ_p →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-ReservedBorrow-Future -/
  | resBorrowFuture : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      HasDeadBorrow D Γ τ_f →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-MutLoan -/
  | mutLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .mutLoan α τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-SharedLoan -/
  | shrLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrLoan α τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-ReservedLoan-Dead: the `then` branch of the reserved-loan
      equation. -/
  | resLoanDead : ∀ {v : Ty} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      HasDeadBorrow D Γ τ_f →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-ReservedLoan-Promised: the first disjunct of the `else`
      branch of the reserved-loan equation. -/
  | resLoanPromised : ∀ {v : Ty} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      ¬ LftDead Γ α →
      HasDeadBorrow D Γ τ_p →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-ReservedLoan-Current: the second disjunct of the `else`
      branch of the reserved-loan equation. -/
  | resLoanCurrent : ∀ {v : Ty} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      ¬ LftDead Γ α →
      HasDeadBorrow D Γ τ_c →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-ReservedLoan-Future: the third disjunct of the `else`
      branch of the reserved-loan equation. -/
  | resLoanFuture : ∀ {v : Ty} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      ¬ LftDead Γ α →
      HasDeadBorrow D Γ τ_f →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-FnPtr -/
  | fnPtr : ∀ {v : Ty} {n : Nat}
      {C : List LftVarConstraint} {τs : List Ty} {τ : Ty},
      v = .fnPtr n C τs τ →
      ¬ Ty.LiveLifetimes Γ (.fnPtr n C τs τ) →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-IfThenElse-Left -/
  | ifThenElseLeft : ∀ {v : Ty} {s : SymbolicId} {τ₀ τ₁ : Ty},
      v = .ifThenElse s τ₀ τ₁ →
      HasDeadBorrow D Γ τ₀ →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-IfThenElse-Right -/
  | ifThenElseRight : ∀ {v : Ty} {s : SymbolicId} {τ₀ τ₁ : Ty},
      v = .ifThenElse s τ₀ τ₁ →
      HasDeadBorrow D Γ τ₁ →
      HasDeadBorrow D Γ v
  /-- HasDeadBorrow-Variants -/
  | variants : ∀ {v : Ty} {T : String} {τs : List Ty} {V : List (Option (List Ty))}
      {n : Nat} {υs : List Ty} {k : Nat},
      v = .variants T τs V →
      Variants.lookup V n = some υs →
      (hk : k < υs.length) →
      HasDeadBorrow D Γ υs[k] →
      HasDeadBorrow D Γ v

noncomputable instance (D : DeclCtx) (Γ : LftCtx) (τ : Ty) :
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
inductive Ty.StrongEndable (D : DeclCtx) (Δ : TyVarCtx) : LftCtx → Ty → Prop where
  /-- StrongEndable-Literal -/
  | lit : ∀ {Γ : LftCtx} {v : Ty} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Var -/
  | var : ∀ {Γ : LftCtx} {v : Ty} {a : String},
      v = .var a →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {v : Ty} {τs : List Ty},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), StrongEndable D Δ Γ τs[i]) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Adt-Dead: the `then` branch of the ADT equation. -/
  | adtDead : ∀ {Γ : LftCtx} {v : Ty} {T : String} {αs : List (Option Lifetime)}
      {τs : List Ty},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (Ty.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.adt T (αs.map LftVar.ofOpt) τs) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Adt: the `else` branch of the ADT equation. -/
  | adt : ∀ {Γ : LftCtx} {v : Ty} {T : String} {αs : List (Option Lifetime)}
      {τs : List Ty},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      ¬ (Ty.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      (∀ j (hj : j < τs.length), StrongEndable D Δ Γ τs[j]) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Cons -/
  | cons : ∀ {Γ : LftCtx} {v : Ty} {T : String} {n : Nat} {τs υs : List Ty},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), StrongEndable D Δ Γ υs[k]) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Box -/
  | box : ∀ {Γ : LftCtx} {v τ : Ty},
      v = .box τ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  /-- StrongEndable-MutBorrow-Dead: the `then` branch of the mutable-borrow
      equation. -/
  | mutBorrowDead : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      (Ty.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-MutBorrow-Live: the `else` branch of the mutable-borrow
      equation. -/
  | mutBorrowLive : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      ¬ (Ty.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ τ_p →
      StrongEndable D Δ Γ τ_c →
      StrongEndable D Δ Γ v
  /-- StrongEndable-SharedBorrow-Dead: the `then` branch of the shared-borrow
      equation. -/
  | shrBorrowDead : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrBorrow α τ →
      (Ty.shrBorrow α τ).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.shrBorrow α τ) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-SharedBorrow-Live: the `else` branch of the shared-borrow
      equation. -/
  | shrBorrowLive : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrBorrow α τ →
      ¬ (Ty.shrBorrow α τ).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  /-- StrongEndable-ReservedBorrow-Activate: the `then` branch of the
      reserved-borrow equation. -/
  | resBorrowActivate : ∀ {Γ : LftCtx} {v : Ty} {α β : Option Lifetime}
      {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      LftLe Γ α β →
      LftDead Γ α →
      StrongEndable D Δ Γ (.mutBorrow β τ_f τ_p) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-ReservedBorrow-Dead: the `else if` branch of the
      reserved-borrow equation. -/
  | resBorrowDead : ∀ {Γ : LftCtx} {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      LftLe Γ α β →
      ¬ LftDead Γ α →
      (Ty.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.resBorrow α τ_p β τ_f) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-ReservedBorrow-Live: the `else` branch of the
      reserved-borrow equation. -/
  | resBorrowLive : ∀ {Γ : LftCtx} {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      LftLe Γ α β →
      ¬ LftDead Γ α →
      ¬ (Ty.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ τ_p →
      StrongEndable D Δ Γ τ_f →
      StrongEndable D Δ Γ v
  /-- StrongEndable-MutLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .mutLoan α τ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  /-- StrongEndable-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrLoan α τ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  /-- StrongEndable-ReservedLoan-Activate: the `then` branch of the
      reserved-loan equation. -/
  | resLoanActivate : ∀ {Γ : LftCtx} {v : Ty} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLe Γ α β →
      LftDead Γ α →
      Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) →
      StrongEndable D Δ Γ (.mutLoan β τ_f) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-ReservedLoan-Live: the `else` branch of the reserved-loan
      equation. -/
  | resLoanLive : ∀ {Γ : LftCtx} {v : Ty} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLe Γ α β →
      ¬ LftDead Γ α →
      ¬ τ_p.HasDeadBorrow D Γ →
      StrongEndable D Δ Γ τ_p →
      StrongEndable D Δ Γ τ_c →
      StrongEndable D Δ Γ τ_f →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Bottom -/
  | bot : ∀ {Γ : LftCtx} {v τ : Ty},
      v = .bot τ →
      StrongEndable D Δ Γ v
  /-- StrongEndable-FnPtr-Dead: the `then` branch of the function-pointer
      equation. -/
  | fnPtrDead : ∀ {Γ : LftCtx} {v : Ty} {n : Nat} {C : List LftVarConstraint}
      {τs : List Ty} {τ : Ty},
      v = .fnPtr n C τs τ →
      (Ty.fnPtr n C τs τ).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ v
  /-- StrongEndable-FnPtr-Live: the `else` branch of the function-pointer
      equation. -/
  | fnPtrLive : ∀ {Γ : LftCtx} {v : Ty} {n : Nat} {C : List LftVarConstraint}
      {τs : List Ty} {τ : Ty} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      ¬ (Ty.fnPtr n C τs τ).HasDeadBorrow D Γ →
      Fresh n βs (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes) →
      (∀ k (hk : k < τs.length),
        StrongEndable D Δ (Γ.addLives βs) (τs[k].open (βs.map some))) →
      StrongEndable D Δ (Γ.addLives βs) (τ.open (βs.map some)) →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Symbolic -/
  | symbolic : ∀ {Γ : LftCtx} {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      StrongEndable D Δ Γ v
  /-- StrongEndable-IfThenElse -/
  | ifThenElse : ∀ {Γ : LftCtx} {v : Ty} {s : SymbolicId} {τ₀ τ₁ : Ty},
      v = .ifThenElse s τ₀ τ₁ →
      StrongEndable D Δ Γ τ₀ →
      StrongEndable D Δ Γ τ₁ →
      StrongEndable D Δ Γ v
  /-- StrongEndable-Variants -/
  | variants : ∀ {Γ : LftCtx} {v : Ty} {T : String} {τs : List Ty}
      {V : List (Option (List Ty))},
      v = .variants T τs V →
      (∀ n υs, Variants.lookup V n = some υs →
        ∀ k (hk : k < υs.length), StrongEndable D Δ Γ υs[k]) →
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
inductive Ty.StrongEndLifetimes (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx →
    Ty → Ty → Prop where
  /-- StrongEnd-Literal -/
  | lit : ∀ {Γ : LftCtx} {v v' : Ty} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      v' = .lit τ_lit →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Var -/
  | var : ∀ {Γ : LftCtx} {v v' : Ty} {a : String},
      v = .var a →
      v' = .var a →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Box -/
  | box : ∀ {Γ : LftCtx} {v v' τ τ' : Ty},
      v = .box τ →
      v' = .box τ' →
      StrongEndLifetimes D Δ Γ τ τ' →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-MutBorrow-Dead -/
  | mutBorrowDead : ∀ {Γ : LftCtx} {v v' τ_p τ_c τ_b : Ty}
      {α : Option Lifetime},
      v = .mutBorrow α τ_p τ_c →
      v' = .bot τ_b →
      (Ty.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      Compat D τ_b (.mutBorrow α τ_p τ_c) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-MutBorrow-Live -/
  | mutBorrowLive : ∀ {Γ : LftCtx} {v v' τ_p τ_c τ'_p τ'_c : Ty}
      {α : Option Lifetime},
      v = .mutBorrow α τ_p τ_c →
      v' = .mutBorrow α τ'_p τ'_c →
      ¬ (Ty.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      StrongEndLifetimes D Δ Γ τ_p τ'_p →
      StrongEndLifetimes D Δ Γ τ_c τ'_c →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-SharedBorrow-Dead -/
  | shrBorrowDead : ∀ {Γ : LftCtx} {v v' τ τ_b : Ty}
      {α : Option Lifetime},
      v = .shrBorrow α τ →
      v' = .bot τ_b →
      (Ty.shrBorrow α τ).HasDeadBorrow D Γ →
      Compat D τ_b (.shrBorrow α τ) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-SharedBorrow-Live -/
  | shrBorrowLive : ∀ {Γ : LftCtx} {v v' τ τ' : Ty}
      {α : Option Lifetime},
      v = .shrBorrow α τ →
      v' = .shrBorrow α τ' →
      ¬ (Ty.shrBorrow α τ).HasDeadBorrow D Γ →
      StrongEndLifetimes D Δ Γ τ τ' →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-ReservedBorrow-Activate -/
  | resBorrowActivate : ∀ {Γ : LftCtx} {v τ' τ_p τ_f : Ty} {α β : Option Lifetime},
      v = .resBorrow α τ_p β τ_f →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ (.mutBorrow β τ_f τ_p) τ' →
      StrongEndLifetimes D Δ Γ v τ'
  /-- StrongEnd-ReservedBorrow-Dead: a reserved borrow whose activation
      lifetime is live but that may use a dead lifetime is replaced by a
      compatible bottom. -/
  | resBorrowDead : ∀ {Γ : LftCtx} {v v' τ_p τ_f τ_b : Ty} {α β : Option Lifetime},
      v = .resBorrow α τ_p β τ_f →
      v' = .bot τ_b →
      LftLiveOpt Γ α →
      (Ty.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      Compat D τ_b (.resBorrow α τ_p β τ_f) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-ReservedBorrow-Live -/
  | resBorrowLive : ∀ {Γ : LftCtx} {v v' τ_p τ'_p τ_f τ'_f : Ty}
      {α β : Option Lifetime},
      v = .resBorrow α τ_p β τ_f →
      v' = .resBorrow α τ'_p β τ'_f →
      LftLiveOpt Γ α →
      ¬ (Ty.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      StrongEndLifetimes D Δ Γ τ_p τ'_p →
      StrongEndLifetimes D Δ Γ τ_f τ'_f →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-MutLoan-Dead -/
  | mutLoanDead : ∀ {Γ : LftCtx} {v τ τ' : Ty}
      {α : Option Lifetime},
      v = .mutLoan α τ →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ τ τ' →
      StrongEndLifetimes D Δ Γ v τ'
  /-- StrongEnd-MutLoan-Live -/
  | mutLoanLive : ∀ {Γ : LftCtx} {v v' τ τ' : Ty}
      {α : Option Lifetime},
      v = .mutLoan α τ →
      v' = .mutLoan α τ' →
      LftLiveOpt Γ α →
      StrongEndLifetimes D Δ Γ τ τ' →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-SharedLoan-Dead -/
  | shrLoanDead : ∀ {Γ : LftCtx} {v τ τ' : Ty}
      {α : Option Lifetime},
      v = .shrLoan α τ →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ τ τ' →
      StrongEndLifetimes D Δ Γ v τ'
  /-- StrongEnd-SharedLoan-Live -/
  | shrLoanLive : ∀ {Γ : LftCtx} {v v' τ τ' : Ty}
      {α : Option Lifetime},
      v = .shrLoan α τ →
      v' = .shrLoan α τ' →
      LftLiveOpt Γ α →
      StrongEndLifetimes D Δ Γ τ τ' →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-ReservedLoan-Activate -/
  | resLoanActivate : ∀ {Γ : LftCtx} {v τ' τ_p τ_c τ_f : Ty} {α β : Option Lifetime},
      v = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ (.mutLoan β τ_f) τ' →
      StrongEndLifetimes D Δ Γ v τ'
  /-- StrongEnd-ReservedLoan-Live -/
  | resLoanLive : ∀ {Γ : LftCtx} {v v' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty}
      {α β : Option Lifetime},
      v = .resLoan α τ_p τ_c β τ_f →
      v' = .resLoan α τ'_p τ'_c β τ'_f →
      LftLiveOpt Γ α →
      StrongEndLifetimes D Δ Γ τ_p τ'_p →
      StrongEndLifetimes D Δ Γ τ_c τ'_c →
      StrongEndLifetimes D Δ Γ τ_f τ'_f →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Bottom: as for `End-Bottom`, the annotation may be replaced by
      any compatible type. -/
  | bot : ∀ {Γ : LftCtx} {v v' τ τ' : Ty},
      v = .bot τ →
      v' = .bot τ' →
      Compat D τ τ' →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-FnPtr-Dead: a function pointer satisfying `has_dead_borrow` (it
      may use a dead lifetime) is replaced by a compatible bottom. -/
  | fnPtrDead : ∀ {Γ : LftCtx} {v v' τ τ_b : Ty} {n : Nat} {C : List LftVarConstraint}
      {τs : List Ty},
      v = .fnPtr n C τs τ →
      v' = .bot τ_b →
      (Ty.fnPtr n C τs τ).HasDeadBorrow D Γ →
      Compat D τ_b (.fnPtr n C τs τ) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-FnPtr-Live: the binder is opened with fresh lifetimes, made live,
      and closed back; the constraints are ended with `endConstraints`. As in
      `End-FnPtr`, `open(βs, C)` is the coercion of constraints `C_o` between
      optional free lifetimes, which the rule ends instead (coercion artefact
      `open(βs, C) = ↑C_o` of the ⚠ Convention of `doc/BC/01-grammar.typ`). -/
  | fnPtrLive : ∀ {Γ : LftCtx} {Γ' : LftCtx} {v v' τ τ' τ'' : Ty} {n : Nat}
      {C C' : List LftVarConstraint} {C_o : List LftOptConstraint}
      {τs τs' τs'' : List Ty} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      v' = .fnPtr n C' τs' τ' →
      ¬ (Ty.fnPtr n C τs τ).HasDeadBorrow D Γ →
      Fresh n βs (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes) →
      Γ' = Γ.addLives βs →
      (hlen : τs.length = τs'.length) →
      (hlen' : τs'.length = τs''.length) →
      /- `∀ k. StrongEnd(…, τ''_k) ∧ τ'_k = close(βs, τ''_k)` is split in two
         premises: Lean does not accept the judgement nested inside a
         conjunction -/
      (∀ k (hk : k < τs.length),
        StrongEndLifetimes D Δ Γ' (τs[k].open (βs.map some)) τs''[k]) →
      (∀ k (hk : k < τs.length), τs'[k] = τs''[k].close βs) →
      StrongEndLifetimes D Δ Γ' (τ.open (βs.map some)) τ'' →
      τ' = τ''.close βs →
      LftVarConstraint.open (βs.map some) 0 C = C_o.map LftOptConstraint.toVar →
      C' = LftOptConstraint.close βs (endConstraints Γ' C_o) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {v v' : Ty} {τs τs' : List Ty},
      v = .tuple τs →
      v' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), StrongEndLifetimes D Δ Γ τs[i] τs'[i]) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Adt-Dead: as for borrows, an ADT that may use a dead lifetime
      is replaced by a compatible bottom. -/
  | adtDead : ∀ {Γ : LftCtx} {v v' τ_b : Ty} {T : String}
      {αs : List (Option Lifetime)} {τs : List Ty},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      v' = .bot τ_b →
      (Ty.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      Compat D τ_b (.adt T (αs.map LftVar.ofOpt) τs) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Adt -/
  | adt : ∀ {Γ : LftCtx} {v v' : Ty} {T : String}
      {αs : List (Option Lifetime)} {τs τs' : List Ty},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      v' = .adt T (αs.map LftVar.ofOpt) τs' →
      ¬ (Ty.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), StrongEndLifetimes D Δ Γ τs[j] τs'[j]) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Cons -/
  | cons : ∀ {Γ : LftCtx} {v v' : Ty} {T : String} {n : Nat}
      {τs τs' υs υs' : List Ty},
      v = .cons T n τs υs →
      v' = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), StrongEndLifetimes D Δ Γ υs[k] υs'[k]) →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Symbolic -/
  | symbolic : ∀ {Γ : LftCtx} {v v' : Ty} {s : SymbolicId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      v' = .symbolic s τ_lit →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-IfThenElse -/
  | ifThenElse : ∀ {Γ : LftCtx} {v v' τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId},
      v = .ifThenElse s τ₀ τ₁ →
      v' = .ifThenElse s τ'₀ τ'₁ →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ₁ τ'₁ →
      StrongEndLifetimes D Δ Γ v v'
  /-- StrongEnd-Variants. The bound `hk'` is Lean-only: it follows from the
      preceding length premise. -/
  | variants : ∀ {Γ : LftCtx} {v v' : Ty} {T : String} {τs τs' : List Ty}
      {V V' : List (Option (List Ty))},
      v = .variants T τs V →
      v' = .variants T τs' V' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      V.length = V'.length →
      (∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none) →
      (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
        υs.length = υs'.length) →
      (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length),
          StrongEndLifetimes D Δ Γ υs[k] υs'[k]) →
      StrongEndLifetimes D Δ Γ v v'

/-- `𝒟, Δ, Γ ⊢ Ω ≃_s Ω'`: strong ending lifted pointwise to environments. With
    `Ω = [(x_i, τ_i)]_i`, `∃ (τs'). Ω' = [(x_i, τ'_i)]_i ∧ ∀ i. 𝒟, Δ, Γ ⊢ τ_i ≃_s τ'_i`
    (`doc/BC/17-strong-reorg.typ`). The length equality of `τs'` is implicit in
    the reference (`i` ranges over the indices of `Ω`). -/
@[typst "jstrongend" [true, true, true, true, true]]
def Env.StrongEndLifetimes (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ τs' : List Ty, ∃ _hlen : τs'.length = Ω.bindings.length,
    Ω'.bindings = List.ofFn (fun (i : Fin Ω.bindings.length) => (Ω.bindings[i].1, τs'[i])) ∧
    ∀ i (hi : i < Ω.bindings.length),
      Ty.StrongEndLifetimes D Δ Γ Ω.bindings[i].2 τs'[i]

/-! ### DocGen annotations -/
attribute [docRule "Tuple"] Ty.HasDeadBorrow.tuple
attribute [docRule "Adt-Lifetime"] Ty.HasDeadBorrow.adtLifetime
attribute [docRule "Adt-Arg"] Ty.HasDeadBorrow.adtArg
attribute [docRule "Adt-Call"] Ty.HasDeadBorrow.adtCall
attribute [docRule "Cons"] Ty.HasDeadBorrow.cons
attribute [docRule "Box"] Ty.HasDeadBorrow.box
attribute [docRule "MutBorrow-Dead"] Ty.HasDeadBorrow.mutBorrowDead
attribute [docRule "MutBorrow-Promised"] Ty.HasDeadBorrow.mutBorrowPromised
attribute [docRule "MutBorrow-Current"] Ty.HasDeadBorrow.mutBorrowCurrent
attribute [docRule "SharedBorrow-Dead"] Ty.HasDeadBorrow.shrBorrowDead
attribute [docRule "SharedBorrow"] Ty.HasDeadBorrow.shrBorrow
attribute [docRule "ReservedBorrow-Dead"] Ty.HasDeadBorrow.resBorrowDead
attribute [docRule "ReservedBorrow-Promised"] Ty.HasDeadBorrow.resBorrowPromised
attribute [docRule "ReservedBorrow-Future"] Ty.HasDeadBorrow.resBorrowFuture
attribute [docRule "MutLoan"] Ty.HasDeadBorrow.mutLoan
attribute [docRule "SharedLoan"] Ty.HasDeadBorrow.shrLoan
attribute [docRule "ReservedLoan-Dead"] Ty.HasDeadBorrow.resLoanDead
attribute [docRule "ReservedLoan-Promised"] Ty.HasDeadBorrow.resLoanPromised
attribute [docRule "ReservedLoan-Current"] Ty.HasDeadBorrow.resLoanCurrent
attribute [docRule "ReservedLoan-Future"] Ty.HasDeadBorrow.resLoanFuture
attribute [docRule "FnPtr"] Ty.HasDeadBorrow.fnPtr
attribute [docRule "IfThenElse-Left"] Ty.HasDeadBorrow.ifThenElseLeft
attribute [docRule "IfThenElse-Right"] Ty.HasDeadBorrow.ifThenElseRight
attribute [docRule "Variants"] Ty.HasDeadBorrow.variants
attribute [docRule "Literal"] Ty.StrongEndable.lit
attribute [docRule "Var"] Ty.StrongEndable.var
attribute [docRule "Tuple"] Ty.StrongEndable.tuple
attribute [docRule "Adt-Dead"] Ty.StrongEndable.adtDead
attribute [docRule "Adt"] Ty.StrongEndable.adt
attribute [docRule "Cons"] Ty.StrongEndable.cons
attribute [docRule "Box"] Ty.StrongEndable.box
attribute [docRule "MutBorrow-Dead"] Ty.StrongEndable.mutBorrowDead
attribute [docRule "MutBorrow-Live"] Ty.StrongEndable.mutBorrowLive
attribute [docRule "SharedBorrow-Dead"] Ty.StrongEndable.shrBorrowDead
attribute [docRule "SharedBorrow-Live"] Ty.StrongEndable.shrBorrowLive
attribute [docRule "ReservedBorrow-Activate"] Ty.StrongEndable.resBorrowActivate
attribute [docRule "ReservedBorrow-Dead"] Ty.StrongEndable.resBorrowDead
attribute [docRule "ReservedBorrow-Live"] Ty.StrongEndable.resBorrowLive
attribute [docRule "MutLoan"] Ty.StrongEndable.mutLoan
attribute [docRule "SharedLoan"] Ty.StrongEndable.shrLoan
attribute [docRule "ReservedLoan-Activate"] Ty.StrongEndable.resLoanActivate
attribute [docRule "ReservedLoan-Live"] Ty.StrongEndable.resLoanLive
attribute [docRule "Bottom"] Ty.StrongEndable.bot
attribute [docRule "FnPtr-Dead"] Ty.StrongEndable.fnPtrDead
attribute [docRule "FnPtr-Live"] Ty.StrongEndable.fnPtrLive
attribute [docRule "Symbolic"] Ty.StrongEndable.symbolic
attribute [docRule "IfThenElse"] Ty.StrongEndable.ifThenElse
attribute [docRule "Variants"] Ty.StrongEndable.variants
attribute [docRule "Literal"] Ty.StrongEndLifetimes.lit
attribute [docRule "Var"] Ty.StrongEndLifetimes.var
attribute [docRule "Box"] Ty.StrongEndLifetimes.box
attribute [docRule "MutBorrow-Dead"] Ty.StrongEndLifetimes.mutBorrowDead
attribute [docRule "MutBorrow-Live"] Ty.StrongEndLifetimes.mutBorrowLive
attribute [docRule "SharedBorrow-Dead"] Ty.StrongEndLifetimes.shrBorrowDead
attribute [docRule "SharedBorrow-Live"] Ty.StrongEndLifetimes.shrBorrowLive
attribute [docRule "ReservedBorrow-Activate"] Ty.StrongEndLifetimes.resBorrowActivate
attribute [docRule "ReservedBorrow-Dead"] Ty.StrongEndLifetimes.resBorrowDead
attribute [docRule "ReservedBorrow-Live"] Ty.StrongEndLifetimes.resBorrowLive
attribute [docRule "MutLoan-Dead"] Ty.StrongEndLifetimes.mutLoanDead
attribute [docRule "MutLoan-Live"] Ty.StrongEndLifetimes.mutLoanLive
attribute [docRule "SharedLoan-Dead"] Ty.StrongEndLifetimes.shrLoanDead
attribute [docRule "SharedLoan-Live"] Ty.StrongEndLifetimes.shrLoanLive
attribute [docRule "ReservedLoan-Activate"] Ty.StrongEndLifetimes.resLoanActivate
attribute [docRule "ReservedLoan-Live"] Ty.StrongEndLifetimes.resLoanLive
attribute [docRule "Bottom"] Ty.StrongEndLifetimes.bot
attribute [docRule "FnPtr-Dead"] Ty.StrongEndLifetimes.fnPtrDead
attribute [docRule "FnPtr-Live"] Ty.StrongEndLifetimes.fnPtrLive
attribute [docRule "Tuple"] Ty.StrongEndLifetimes.tuple
attribute [docRule "Adt-Dead"] Ty.StrongEndLifetimes.adtDead
attribute [docRule "Adt"] Ty.StrongEndLifetimes.adt
attribute [docRule "Cons"] Ty.StrongEndLifetimes.cons
attribute [docRule "Symbolic"] Ty.StrongEndLifetimes.symbolic
attribute [docRule "IfThenElse"] Ty.StrongEndLifetimes.ifThenElse
attribute [docRule "Variants"] Ty.StrongEndLifetimes.variants

end BorrowCheck.BC

end
