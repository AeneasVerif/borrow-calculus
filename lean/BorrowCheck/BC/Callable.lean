/-
  BorrowCheck.BC.Callable — the callability predicate on BC types

  See `doc/BC/09-callable.typ` for the canonical definition, and
  `doc/BC/14-adt.typ` for the `has Callable` marker of a type declaration.

  This lives in its own module, like `Moveable.lean`, because
  `DeclWellFormed.lean` needs callability to state the well-formedness of the
  `has Callable` marker, and must not depend on the evaluation judgements. It
  precedes `Subtyping.lean`, whose function-pointer and ADT rules have
  `callable` premises.
-/
module

public import BorrowCheck.BC.Declarations

@[expose] public section

namespace BorrowCheck.BC

/-- `callable(𝒟, Δ, τ)`: `τ` is a type that a function can manipulate in its
    signature — it contains no `⊥`, loan, reserved borrow, symbolic value or
    conditional type. Liveness of its lifetimes is checked separately
    (`Value.AllLiveLifetimes`).

    The reference defines `callable` by equations; it is mechanized as an
    inductive predicate with one constructor per equation whose right-hand side
    is not `false` (`doc/BC/09-callable.typ`), so that its lifetime
    metavariables range over optional *free* lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention). The binder of a function pointer is opened with lifetimes
    fresh for the lifetimes of the function-pointer type. -/
@[rules "Callable types", "Callable", typst "pcallable" [true, true, true] false]
inductive Value.Callable (D : DeclCtx) (Δ : TyVarCtx) : Value → Prop where
  | lit : ∀ {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      Callable D Δ v
  | var : ∀ {v : Value} {a : String},
      v = .var a →
      TyVarCallable Δ a →
      Callable D Δ v
  | tuple : ∀ {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), Callable D Δ τs[i]) →
      Callable D Δ v
  | mutBorrow : ∀ {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      Callable D Δ τ_p →
      Callable D Δ τ_c →
      Callable D Δ v
  | shrBorrow : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      Callable D Δ τ →
      Callable D Δ v
  | box : ∀ {v τ : Value},
      v = .box τ →
      Callable D Δ τ →
      Callable D Δ v
  /-- An ADT is callable only if its declaration has the `has Callable` marker
      and all its type arguments are callable. -/
  | adt : ∀ {v : Value} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      T_d.hasCallable = true →
      (∀ j (hj : j < τs.length), Callable D Δ τs[j]) →
      Callable D Δ v
  /-- The type arguments of a constructor application only describe the
      layout. -/
  | cons : ∀ {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), Callable D Δ υs[k]) →
      Callable D Δ v
  | fnPtr : ∀ {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      Fresh n βs v.allLifetimes →
      (∀ k (hk : k < τs.length), Callable D Δ (τs[k].openBody (βs.map some))) →
      Callable D Δ (τ.openBody (βs.map some)) →
      Callable D Δ v

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.Callable.lit
attribute [docRule "Var"] Value.Callable.var
attribute [docRule "Tuple"] Value.Callable.tuple
attribute [docRule "MutBorrow"] Value.Callable.mutBorrow
attribute [docRule "SharedBorrow"] Value.Callable.shrBorrow
attribute [docRule "Box"] Value.Callable.box
attribute [docRule "Adt"] Value.Callable.adt
attribute [docRule "Cons"] Value.Callable.cons
attribute [docRule "FnPtr"] Value.Callable.fnPtr

end BorrowCheck.BC

end
