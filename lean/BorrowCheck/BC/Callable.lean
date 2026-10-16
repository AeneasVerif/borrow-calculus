/-
  BorrowCheck.BC.Callable — the callability predicate on BC types

  See `doc/BC/09-callable.typ` for the canonical definition, and
  `doc/BC/14-adt.typ` for the `has Callable` marker of a type declaration.

  This lives in its own module, like `Moveable.lean`, because
  `DeclWellFormed.lean` needs callability to state the well-formedness of the
  `has Callable` marker, and must not depend on the evaluation judgements.
-/
module

public import BorrowCheck.BC.Declarations
public import BorrowCheck.BC.Subtyping

@[expose] public section

namespace BorrowCheck.BC

/-- `Γ ⊢ live(α?)` for the liveness predicate `live` that callability is
    parameterized by (`Value.CallableAt`): `live Γ α?`. It is a definition only
    so that the premise is displayed as liveness, as in `doc/BC/09-callable.typ`. -/
@[typst "jlftlive"]
def LftLiveBy {live : LftCtx → Option Lifetime → Prop} (Γ : LftCtx)
    (α : Option Lifetime) : Prop :=
  live Γ α

/-- Callability, parameterized by the predicate `live Γ α?` that the lifetimes
    occurring in the type must satisfy.

    `callable(𝒟, Δ, Γ, τ)` (`Value.Callable`) instantiates `live` with liveness
    `Γ ⊢ α?` (`LftLiveNonempty`, false at `∅`). The LLBCα well-formedness of a
    function pointer (`LLBCA.Value.WellFormed`) treats `∅` as live, and
    instantiates `live` with validity (`LftLiveOpt`).

    The reference defines `callable` by equations; it is mechanized as an
    inductive predicate with one constructor per equation whose right-hand side
    is not `false` (`doc/BC/09-callable.typ`), so that its lifetime
    metavariables range over optional *free* lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention). The binder of a function pointer is opened with fresh
    lifetimes, made live. -/
@[rules "Callable types", "Callable", typst "pcallable" [true, true, true, true] false]
inductive Value.CallableAt (D : DeclCtx) (Δ : TyVarCtx)
    {live : LftCtx → Option Lifetime → Prop} : LftCtx → Value → Prop where
  | lit : ∀ {Γ : LftCtx} {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      CallableAt D Δ Γ v
  | var : ∀ {Γ : LftCtx} {v : Value} {a : String},
      v = .var a →
      TyVarCallable Δ a →
      CallableAt D Δ Γ v
  | tuple : ∀ {Γ : LftCtx} {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), CallableAt D Δ Γ τs[i]) →
      CallableAt D Δ Γ v
  | mutBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      LftLiveBy (live := live) Γ α →
      CallableAt D Δ Γ τ_p →
      CallableAt D Δ Γ τ_c →
      CallableAt D Δ Γ v
  | shrBorrow : ∀ {Γ : LftCtx} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      LftLiveBy (live := live) Γ α →
      CallableAt D Δ Γ τ →
      CallableAt D Δ Γ v
  | box : ∀ {Γ : LftCtx} {v τ : Value},
      v = .box τ →
      CallableAt D Δ Γ τ →
      CallableAt D Δ Γ v
  /-- An ADT is callable only if its declaration has the `has Callable` marker;
      then all its lifetime arguments must be live and all its type arguments
      callable. -/
  | adt : ∀ {Γ : LftCtx} {v : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      T_d.hasCallable = true →
      (∀ i (hi : i < αs.length), LftLiveBy (live := live) Γ αs[i]) →
      (∀ j (hj : j < τs.length), CallableAt D Δ Γ τs[j]) →
      CallableAt D Δ Γ v
  /-- The type arguments of a constructor application only describe the
      layout. -/
  | cons : ∀ {Γ : LftCtx} {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), CallableAt D Δ Γ υs[k]) →
      CallableAt D Δ Γ v
  | fnPtr : ∀ {Γ : LftCtx} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      Fresh n βs (Γ.lifetimes ∪ v.allLifetimes) →
      (∀ k (hk : k < τs.length),
        CallableAt D Δ (Γ.addLives βs) (τs[k].openBody (βs.map some))) →
      CallableAt D Δ (Γ.addLives βs) (τ.openBody (βs.map some)) →
      CallableAt D Δ Γ v

/-- `callable(𝒟, Δ, Γ, τ)`: `τ` is a type that a function can manipulate in its
    signature — it contains no `⊥`, loan, reserved borrow, symbolic value or
    conditional type, and all its lifetimes are live in `Γ`.
    See `doc/BC/09-callable.typ`. -/
@[typst "pcallable" [true, true, true, true] false]
def Value.Callable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ : Value) : Prop :=
  Value.CallableAt (live := LftLiveNonempty) D Δ Γ τ

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.CallableAt.lit
attribute [docRule "Var"] Value.CallableAt.var
attribute [docRule "Tuple"] Value.CallableAt.tuple
attribute [docRule "MutBorrow"] Value.CallableAt.mutBorrow
attribute [docRule "SharedBorrow"] Value.CallableAt.shrBorrow
attribute [docRule "Box"] Value.CallableAt.box
attribute [docRule "Adt"] Value.CallableAt.adt
attribute [docRule "Cons"] Value.CallableAt.cons
attribute [docRule "FnPtr"] Value.CallableAt.fnPtr

end BorrowCheck.BC

end
