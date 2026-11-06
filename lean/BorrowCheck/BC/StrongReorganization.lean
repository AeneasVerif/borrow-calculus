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
    (for `A`) or `¬ (Γ ⊢ dead(α?))` (for each disjunct of `B`). -/
@[rules "Types that may use a dead lifetime", "HasDeadBorrow",
  typst "phasdeadborrow" [true, true, true] false]
inductive Value.HasDeadBorrow (D : DeclCtx) : LftCtx → Value → Prop where
  | tuple : ∀ {Γ : LftCtx} {v : Value} {τs : List Value} {i : Nat},
      v = .tuple τs →
      (hi : i < τs.length) →
      HasDeadBorrow D Γ τs[i] →
      HasDeadBorrow D Γ v
  | adtLifetime : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value} {i : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (hi : i < αs.length) →
      LftDead Γ αs[i] →
      HasDeadBorrow D Γ v
  | adtArg : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (hj : j < τs.length) →
      HasDeadBorrow D Γ τs[j] →
      HasDeadBorrow D Γ v
  /-- The third disjunct of the ADT equation: an argument at a `Call`
      parameter has a lifetime that is not live. -/
  | adtCall : ∀ {Γ : LftCtx} {v : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value} {j : Nat},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      (hj : j < τs.length) →
      T_d.callClause j = true →
      ¬ Value.AllLiveLifetimes Γ τs[j] →
      HasDeadBorrow D Γ v
  | cons : ∀ {Γ : LftCtx} {v : Value} {T : String} {n : Nat} {τs υs : List Value}
      {k : Nat},
      v = .cons T n τs υs →
      (hk : k < υs.length) →
      HasDeadBorrow D Γ υs[k] →
      HasDeadBorrow D Γ v
  | box : ∀ {Γ : LftCtx} {v τ : Value},
      v = .box τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  | mutBorrowDead : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      HasDeadBorrow D Γ v
  | mutBorrowPromised : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      HasDeadBorrow D Γ τ_p →
      HasDeadBorrow D Γ v
  | mutBorrowCurrent : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      HasDeadBorrow D Γ τ_c →
      HasDeadBorrow D Γ v
  | shrBorrowDead : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      LftDead Γ α →
      HasDeadBorrow D Γ v
  | shrBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  | mutLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  | shrLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      HasDeadBorrow D Γ τ →
      HasDeadBorrow D Γ v
  | fnPtr : ∀ {Γ : LftCtx} {v : Value} {n : Nat}
      {C : List LftVarConstraint} {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ →
      ¬ Value.AllLiveLifetimes Γ (.fnPtr n C τs τ) →
      HasDeadBorrow D Γ v
  | resBorrowDead : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftDead Γ β →
      HasDeadBorrow D Γ v
  | resBorrowPromised : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      HasDeadBorrow D Γ τ_p →
      HasDeadBorrow D Γ v
  | resBorrowFuture : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      HasDeadBorrow D Γ τ_f →
      HasDeadBorrow D Γ v
  /-- The `then` branch of the reserved-loan equation. -/
  | resLoanDead : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      HasDeadBorrow D Γ τ_f →
      HasDeadBorrow D Γ v
  /-- The `else` branch of the reserved-loan equation (three disjuncts). -/
  | resLoanPromised : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      ¬ LftDead Γ α →
      HasDeadBorrow D Γ τ_p →
      HasDeadBorrow D Γ v
  | resLoanCurrent : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      ¬ LftDead Γ α →
      HasDeadBorrow D Γ τ_c →
      HasDeadBorrow D Γ v
  | resLoanFuture : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      ¬ LftDead Γ α →
      HasDeadBorrow D Γ τ_f →
      HasDeadBorrow D Γ v
  | ifThenElseLeft : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      HasDeadBorrow D Γ τ₀ →
      HasDeadBorrow D Γ v
  | ifThenElseRight : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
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
    reserved loan, for which `¬ has_dead_borrow(𝒟, Δ, Γ, τ_p)` is required.
    A function pointer is handled like an ADT, except that a replaced one
    imposes no condition (`true`).

    The reference defines `strong_endable` by equations; it is mechanized as an
    inductive predicate, so that its lifetime metavariables range over optional
    *free* lifetimes (`doc/BC/01-grammar.typ`, ⚠ Convention). A conditional
    `if P then A else B` gives a constructor with the premise `P` for `A` and
    one with the premise `¬ P` for `B`; the conjunct `Γ ⊢ α? ≤ β?` of the
    reserved borrow and loan equations is repeated in each of their
    constructors. -/
@[rules "Strong endability of a BC type", "StrongEndable",
  typst "pstrongendable" [true, true, true, true] false]
inductive Value.StrongEndable (D : DeclCtx) (Δ : TyVarCtx) : LftCtx → Value → Prop where
  | lit : ∀ {Γ : LftCtx} {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      StrongEndable D Δ Γ v
  | var : ∀ {Γ : LftCtx} {v : Value} {a : String},
      v = .var a →
      StrongEndable D Δ Γ v
  | tuple : ∀ {Γ : LftCtx} {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), StrongEndable D Δ Γ τs[i]) →
      StrongEndable D Δ Γ v
  | adtDead : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      (Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.adt T (αs.map LftVar.ofOpt) τs) →
      StrongEndable D Δ Γ v
  | adt : ∀ {Γ : LftCtx} {v : Value} {T : String} {αs : List (Option Lifetime)}
      {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      ¬ (Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      (∀ j (hj : j < τs.length), StrongEndable D Δ Γ τs[j]) →
      StrongEndable D Δ Γ v
  | cons : ∀ {Γ : LftCtx} {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), StrongEndable D Δ Γ υs[k]) →
      StrongEndable D Δ Γ v
  | box : ∀ {Γ : LftCtx} {v τ : Value},
      v = .box τ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  | mutBorrowDead : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      (Value.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) →
      StrongEndable D Δ Γ v
  | mutBorrowLive : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      ¬ (Value.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ τ_p →
      StrongEndable D Δ Γ τ_c →
      StrongEndable D Δ Γ v
  | shrBorrowDead : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      (Value.shrBorrow α τ).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.shrBorrow α τ) →
      StrongEndable D Δ Γ v
  | shrBorrowLive : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      ¬ (Value.shrBorrow α τ).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  | mutLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  | shrLoan : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      StrongEndable D Δ Γ τ →
      StrongEndable D Δ Γ v
  | bot : ∀ {Γ : LftCtx} {v τ : Value},
      v = .bot τ →
      StrongEndable D Δ Γ v
  | fnPtrDead : ∀ {Γ : LftCtx} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ →
      (Value.fnPtr n C τs τ).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ v
  | fnPtrLive : ∀ {Γ : LftCtx} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      ¬ (Value.fnPtr n C τs τ).HasDeadBorrow D Γ →
      Fresh n βs (Γ.lifetimes ∪ v.lifetimes) →
      (∀ k (hk : k < τs.length),
        StrongEndable D Δ (Γ.addLives βs) (τs[k].openBody (βs.map some))) →
      StrongEndable D Δ (Γ.addLives βs) (τ.openBody (βs.map some)) →
      StrongEndable D Δ Γ v
  | resBorrowActivate : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLe Γ α β →
      LftDead Γ α →
      StrongEndable D Δ Γ (.mutBorrow β τ_f τ_p) →
      StrongEndable D Δ Γ v
  | resBorrowDead : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLe Γ α β →
      ¬ LftDead Γ α →
      (Value.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      Forgettable D Δ Γ ∅ false (.resBorrow α τ_p β τ_f) →
      StrongEndable D Δ Γ v
  | resBorrowLive : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      LftLe Γ α β →
      ¬ LftDead Γ α →
      ¬ (Value.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      StrongEndable D Δ Γ τ_p →
      StrongEndable D Δ Γ τ_f →
      StrongEndable D Δ Γ v
  | resLoanActivate : ∀ {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
      {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftLe Γ α β →
      LftDead Γ α →
      Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) →
      StrongEndable D Δ Γ (.mutLoan β τ_f) →
      StrongEndable D Δ Γ v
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
  | symbolic : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      StrongEndable D Δ Γ v
  | ifThenElse : ∀ {Γ : LftCtx} {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      StrongEndable D Δ Γ τ₀ →
      StrongEndable D Δ Γ τ₁ →
      StrongEndable D Δ Γ v

/-- Pointwise strong endability of a BC environment. -/
@[typst "pstrongendableenv" [true, true, true, true] false]
def Env.StrongEndable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) : Prop :=
  Ω.bindings.Forall (fun p => p.2.StrongEndable D Δ Γ)

/-- Strong lifetime ending removes dead loans and replaces with compatible
    bottom values the outermost borrows and ADTs that may use a lifetime dead
    in `Γ` (`has_dead_borrow`). -/
@[rules "BC strong lifetime-ending rules", "StrongEnd",
  typst "jstrongend" [true, true, true, true, true]]
inductive Value.StrongEndLifetimes (D : DeclCtx) (Δ : TyVarCtx) :
    LftCtx →
    Value → Value → Prop where
  | lit : ∀ {Γ : LftCtx} {τ τ' : Value} {l : Literal.Ty},
      τ = .lit l →
      τ' = .lit l →
      StrongEndLifetimes D Δ Γ τ τ'
  | var : ∀ {Γ : LftCtx} {τ τ' : Value} {name : String},
      τ = .var name →
      τ' = .var name →
      StrongEndLifetimes D Δ Γ τ τ'
  | tuple : ∀ {Γ : LftCtx} {τ τ' : Value} {τs τs' : List Value},
      τ = .tuple τs →
      τ' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        StrongEndLifetimes D Δ Γ
          τs[i]
          τs'[i]) →
      StrongEndLifetimes D Δ Γ τ τ'
  | box : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value},
      τ = .box τ₀ →
      τ' = .box τ'₀ →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ τ'
  /-- StrongEnd-Adt-Dead: as for borrows, an ADT that may use a dead lifetime
      is replaced by a compatible bottom. -/
  | adtDead : ∀ {Γ : LftCtx} {τ τ' τ_b : Value} {T : String}
      {αs : List (Option Lifetime)} {τs : List Value},
      τ = .adt T (αs.map LftVar.ofOpt) τs →
      τ' = .bot τ_b →
      (Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      Compat D τ_b (.adt T (αs.map LftVar.ofOpt) τs) →
      StrongEndLifetimes D Δ Γ τ τ'
  | adt : ∀ {Γ : LftCtx} {τ τ' : Value} {T : String}
      {αs : List (Option Lifetime)} {τs τs' : List Value},
      τ = .adt T (αs.map LftVar.ofOpt) τs →
      τ' = .adt T (αs.map LftVar.ofOpt) τs' →
      ¬ (Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), StrongEndLifetimes D Δ Γ τs[j] τs'[j]) →
      StrongEndLifetimes D Δ Γ τ τ'
  | cons : ∀ {Γ : LftCtx} {τ τ' : Value} {T : String} {n : Nat}
      {τs τs' υs υs' : List Value},
      τ = .cons T n τs υs →
      τ' = .cons T n τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      (hlenυ : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), StrongEndLifetimes D Δ Γ υs[k] υs'[k]) →
      StrongEndLifetimes D Δ Γ τ τ'
  | mutBorrowDead : ∀ {Γ : LftCtx} {τ τ' τ_p τ_c τ_b : Value}
      {α : Option Lifetime},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .bot τ_b →
      (Value.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      Compat D τ_b (.mutBorrow α τ_p τ_c) →
      StrongEndLifetimes D Δ Γ τ τ'
  | mutBorrowLive : ∀ {Γ : LftCtx} {τ τ' τ_p τ_c τ'_p τ'_c : Value}
      {α : Option Lifetime},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow α τ'_p τ'_c →
      ¬ (Value.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ →
      StrongEndLifetimes D Δ Γ τ_p τ'_p →
      StrongEndLifetimes D Δ Γ τ_c τ'_c →
      StrongEndLifetimes D Δ Γ τ τ'
  | shrBorrowDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ_b : Value}
      {α : Option Lifetime},
      τ = .shrBorrow α τ₀ →
      τ' = .bot τ_b →
      (Value.shrBorrow α τ₀).HasDeadBorrow D Γ →
      Compat D τ_b (.shrBorrow α τ₀) →
      StrongEndLifetimes D Δ Γ τ τ'
  | shrBorrowLive : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrBorrow α τ₀ →
      τ' = .shrBorrow α τ'₀ →
      ¬ (Value.shrBorrow α τ₀).HasDeadBorrow D Γ →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ τ'
  | mutLoanDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .mutLoan α τ₀ →
      τ' = τ'₀ →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ τ'
  | mutLoanLive : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .mutLoan α τ₀ →
      τ' = .mutLoan α τ'₀ →
      LftLiveNonempty Γ α →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ τ'
  | shrLoanDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrLoan α τ₀ →
      τ' = τ'₀ →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ τ'
  | shrLoanLive : ∀ {Γ : LftCtx} {τ τ' τ₀ τ'₀ : Value}
      {α : Option Lifetime},
      τ = .shrLoan α τ₀ →
      τ' = .shrLoan α τ'₀ →
      LftLiveNonempty Γ α →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ τ'
  | resBorrowActivate : ∀ {Γ : LftCtx} {τ τ' τ_p τ_f : Value} {α β : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ (.mutBorrow β τ_f τ_p) τ' →
      StrongEndLifetimes D Δ Γ τ τ'
  /-- StrongEnd-ReservedBorrow-Dead: a reserved borrow whose activation
      lifetime is live but that may use a dead lifetime is replaced by a
      compatible bottom. -/
  | resBorrowDead : ∀ {Γ : LftCtx} {τ τ' τ_p τ_f τ_b : Value} {α β : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      τ' = .bot τ_b →
      LftLiveNonempty Γ α →
      (Value.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      Compat D τ_b (.resBorrow α τ_p β τ_f) →
      StrongEndLifetimes D Δ Γ τ τ'
  | resBorrowLive : ∀ {Γ : LftCtx} {τ τ' τ_p τ'_p τ_f τ'_f : Value}
      {α β : Option Lifetime},
      τ = .resBorrow α τ_p β τ_f →
      τ' = .resBorrow α τ'_p β τ'_f →
      LftLiveNonempty Γ α →
      ¬ (Value.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ →
      StrongEndLifetimes D Δ Γ τ_p τ'_p →
      StrongEndLifetimes D Δ Γ τ_f τ'_f →
      StrongEndLifetimes D Δ Γ τ τ'
  | resLoanActivate : ∀ {Γ : LftCtx} {τ τ' τ_p τ_c τ_f : Value} {α β : Option Lifetime},
      τ = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ α →
      StrongEndLifetimes D Δ Γ (.mutLoan β τ_f) τ' →
      StrongEndLifetimes D Δ Γ τ τ'
  | resLoanLive : ∀ {Γ : LftCtx} {τ τ' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
      {α β : Option Lifetime},
      τ = .resLoan α τ_p τ_c β τ_f →
      τ' = .resLoan α τ'_p τ'_c β τ'_f →
      LftLiveNonempty Γ α →
      StrongEndLifetimes D Δ Γ τ_p τ'_p →
      StrongEndLifetimes D Δ Γ τ_c τ'_c →
      StrongEndLifetimes D Δ Γ τ_f τ'_f →
      StrongEndLifetimes D Δ Γ τ τ'
  /-- StrongEnd-Bottom: as for `End-Bottom`, the annotation may be replaced by
      any compatible type. -/
  | bot : ∀ {Γ : LftCtx} {τ τ' τ_b τ'_b : Value},
      τ = .bot τ_b →
      τ' = .bot τ'_b →
      Compat D τ_b τ'_b →
      StrongEndLifetimes D Δ Γ τ τ'
  /-- StrongEnd-FnPtr-Dead: a function pointer satisfying `has_dead_borrow` (it
      may use a dead lifetime) is replaced by a
      compatible bottom. -/
  | fnPtrDead : ∀ {Γ : LftCtx} {τ τ' τ₀ τ_b : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value},
      τ = .fnPtr n C τs τ₀ →
      τ' = .bot τ_b →
      (Value.fnPtr n C τs τ₀).HasDeadBorrow D Γ →
      Compat D τ_b (.fnPtr n C τs τ₀) →
      StrongEndLifetimes D Δ Γ τ τ'
  /-- StrongEnd-FnPtr-Live: the binder is opened with fresh lifetimes, made live,
      and closed back; the constraints are ended with `endConstraints`. The
      premise `closed(open(β⃗, C))` is a Lean-only artefact, as in `End-FnPtr`. -/
  | fnPtrLive : ∀ {Γ : LftCtx} {Γ' : LftCtx} {τ τ' τ₀ τ'₀ τ''₀ : Value} {n : Nat}
      {C C' : List LftVarConstraint} {τs τs' τs'' : List Value} {βs : List Lifetime},
      τ = .fnPtr n C τs τ₀ →
      τ' = .fnPtr n C' τs' τ'₀ →
      ¬ (Value.fnPtr n C τs τ₀).HasDeadBorrow D Γ →
      Fresh n βs (Γ.lifetimes ∪ τ.lifetimes) →
      Γ' = Γ.addLives βs →
      (hlen : τs.length = τs''.length) →
      (hlen' : τs.length = τs'.length) →
      /- `∀ k. End(…, τ''_k) ∧ τ'_k = close(β⃗, τ''_k)` is split in two premises:
         Lean does not accept the judgement nested inside a conjunction -/
      (∀ k (hk : k < τs.length), StrongEndLifetimes D Δ Γ' (τs[k].openBody (βs.map some)) τs''[k]) →
      (∀ k (hk : k < τs.length), τs'[k] = τs''[k].closeBody βs) →
      StrongEndLifetimes D Δ Γ' (τ₀.openBody (βs.map some)) τ''₀ →
      τ'₀ = τ''₀.closeBody βs →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) →
      C' = LftOptConstraint.closeBody βs
        (endConstraints Γ' (LftVarConstraint.openFree (βs.map some) C)) →
      StrongEndLifetimes D Δ Γ τ τ'
  | symbolic : ∀ {Γ : LftCtx} {τ τ' : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      τ = .symbolic s τ_lit →
      τ' = .symbolic s τ_lit →
      StrongEndLifetimes D Δ Γ τ τ'
  | ifThenElse : ∀ {Γ : LftCtx} {τ τ' τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      τ = .ifThenElse s τ₀ τ₁ →
      τ' = .ifThenElse s τ'₀ τ'₁ →
      StrongEndLifetimes D Δ Γ τ₀ τ'₀ →
      StrongEndLifetimes D Δ Γ τ₁ τ'₁ →
      StrongEndLifetimes D Δ Γ τ τ'

@[typst "jstrongend" [true, true, true, true, true]]
def Env.StrongEndLifetimes (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun p p' =>
      p.1 = p'.1 ∧ Value.StrongEndLifetimes D Δ Γ p.2 p'.2)
    Ω.bindings Ω'.bindings

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.StrongEndLifetimes.lit
attribute [docRule "Var"] Value.StrongEndLifetimes.var
attribute [docRule "Tuple"] Value.StrongEndLifetimes.tuple
attribute [docRule "Box"] Value.StrongEndLifetimes.box
attribute [docRule "MutBorrow-Dead"] Value.StrongEndLifetimes.mutBorrowDead
attribute [docRule "MutBorrow-Live"] Value.StrongEndLifetimes.mutBorrowLive
attribute [docRule "SharedBorrow-Dead"] Value.StrongEndLifetimes.shrBorrowDead
attribute [docRule "SharedBorrow-Live"] Value.StrongEndLifetimes.shrBorrowLive
attribute [docRule "MutLoan-Dead"] Value.StrongEndLifetimes.mutLoanDead
attribute [docRule "MutLoan-Live"] Value.StrongEndLifetimes.mutLoanLive
attribute [docRule "SharedLoan-Dead"] Value.StrongEndLifetimes.shrLoanDead
attribute [docRule "SharedLoan-Live"] Value.StrongEndLifetimes.shrLoanLive
attribute [docRule "ReservedBorrow-Activate"] Value.StrongEndLifetimes.resBorrowActivate
attribute [docRule "ReservedBorrow-Dead"] Value.StrongEndLifetimes.resBorrowDead
attribute [docRule "ReservedBorrow-Live"] Value.StrongEndLifetimes.resBorrowLive
attribute [docRule "ReservedLoan-Activate"] Value.StrongEndLifetimes.resLoanActivate
attribute [docRule "ReservedLoan-Live"] Value.StrongEndLifetimes.resLoanLive
attribute [docRule "Bottom"] Value.StrongEndLifetimes.bot
attribute [docRule "FnPtr-Dead"] Value.StrongEndLifetimes.fnPtrDead
attribute [docRule "FnPtr-Live"] Value.StrongEndLifetimes.fnPtrLive
attribute [docRule "Adt-Dead"] Value.StrongEndLifetimes.adtDead
attribute [docRule "Adt"] Value.StrongEndLifetimes.adt
attribute [docRule "Cons"] Value.StrongEndLifetimes.cons
attribute [docRule "Symbolic"] Value.StrongEndLifetimes.symbolic
attribute [docRule "IfThenElse"] Value.StrongEndLifetimes.ifThenElse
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
attribute [docRule "MutLoan"] Value.HasDeadBorrow.mutLoan
attribute [docRule "SharedLoan"] Value.HasDeadBorrow.shrLoan
attribute [docRule "FnPtr"] Value.HasDeadBorrow.fnPtr
attribute [docRule "ReservedBorrow-Dead"] Value.HasDeadBorrow.resBorrowDead
attribute [docRule "ReservedBorrow-Promised"] Value.HasDeadBorrow.resBorrowPromised
attribute [docRule "ReservedBorrow-Future"] Value.HasDeadBorrow.resBorrowFuture
attribute [docRule "ReservedLoan-Dead"] Value.HasDeadBorrow.resLoanDead
attribute [docRule "ReservedLoan-Promised"] Value.HasDeadBorrow.resLoanPromised
attribute [docRule "ReservedLoan-Current"] Value.HasDeadBorrow.resLoanCurrent
attribute [docRule "ReservedLoan-Future"] Value.HasDeadBorrow.resLoanFuture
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
attribute [docRule "MutLoan"] Value.StrongEndable.mutLoan
attribute [docRule "SharedLoan"] Value.StrongEndable.shrLoan
attribute [docRule "Bottom"] Value.StrongEndable.bot
attribute [docRule "FnPtr-Dead"] Value.StrongEndable.fnPtrDead
attribute [docRule "FnPtr-Live"] Value.StrongEndable.fnPtrLive
attribute [docRule "ReservedBorrow-Activate"] Value.StrongEndable.resBorrowActivate
attribute [docRule "ReservedBorrow-Dead"] Value.StrongEndable.resBorrowDead
attribute [docRule "ReservedBorrow-Live"] Value.StrongEndable.resBorrowLive
attribute [docRule "ReservedLoan-Activate"] Value.StrongEndable.resLoanActivate
attribute [docRule "ReservedLoan-Live"] Value.StrongEndable.resLoanLive
attribute [docRule "Symbolic"] Value.StrongEndable.symbolic
attribute [docRule "IfThenElse"] Value.StrongEndable.ifThenElse

end BorrowCheck.BC

end
