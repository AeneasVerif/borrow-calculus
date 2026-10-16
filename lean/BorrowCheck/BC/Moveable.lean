/-
  BorrowCheck.BC.Moveable — the moveability predicate on BC types

  See `doc/BC/09-operand.typ` (`Op-Move`) and `doc/BC/14-adt.typ` (the move
  clause of a type declaration) for the canonical definitions.

  This lives in its own module rather than beside `Op-Move` in `EvalRvalue.lean`
  because `DeclWellFormed.lean` needs moveability to state the well-formedness of
  a move clause, and must not depend on the evaluation judgements.
-/
module

public import BorrowCheck.BC.Declarations

@[expose] public section

namespace BorrowCheck.BC

/-- `moveable(𝒟, Δ, τ)` (`doc/BC/09-operand.typ`, *Definition (moveable)*).

    The reference defines `moveable` by equations; it is mechanized as an
    inductive predicate with one constructor per equation, so that its lifetime
    metavariables range over optional *free* lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention).

    A loan is moveable exactly when its lifetime is empty: a loan for a non-empty
    lifetime records an outstanding borrow, but a loan for `∅` can never be
    claimed, so the place simply holds `τ`. The premise `α? = ∅` is stated on the
    lifetime seen as a lifetime of a type (`LftVar.ofOpt α = none`, equivalent to
    `α = none`) so that it stays a premise, as in the reference, instead of being
    substituted into the conclusion by the document generator. -/
@[rules "Moveable types", "Moveable", typst "vmoveable" [true, true, true]]
inductive Value.isMoveable (D : DeclCtx) (Δ : TyVarCtx) : Value → Prop where
  | lit : ∀ {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      isMoveable D Δ v
  | var : ∀ {v : Value} {a : String},
      v = .var a →
      TyVarMove Δ a →
      isMoveable D Δ v
  | mutBorrow : ∀ {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      isMoveable D Δ v
  | shrBorrow : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      isMoveable D Δ v
  | resBorrow : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      isMoveable D Δ v
  | box : ∀ {v τ : Value},
      v = .box τ →
      isMoveable D Δ v
  | bot : ∀ {v τ : Value},
      v = .bot τ →
      isMoveable D Δ v
  | fnPtr : ∀ {v : Value} {n : Nat} {C : List LftVarConstraint} {τs : List Value}
      {τ : Value},
      v = .fnPtr n C τs τ →
      isMoveable D Δ v
  | tuple : ∀ {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), isMoveable D Δ τs[i]) →
      isMoveable D Δ v
  /-- An ADT is moveable only if it declares a move clause, and then only the
      type parameters that the clause selects have to be moveable. -/
  | adt : ∀ {v : Value} {T : String} {T_d : TypeDecl} {C : List Bool}
      {αs : List (Option Lifetime)} {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      T_d.move = some C →
      (∀ j (hj : j < τs.length), C[j]? = some true → isMoveable D Δ τs[j]) →
      isMoveable D Δ v
  /-- A constructor application is moveable when all its fields are. -/
  | cons : ∀ {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), isMoveable D Δ υs[k]) →
      isMoveable D Δ v
  | mutLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      LftVar.ofOpt α = none →
      isMoveable D Δ τ →
      isMoveable D Δ v
  | shrLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      LftVar.ofOpt α = none →
      isMoveable D Δ τ →
      isMoveable D Δ v
  | resLoan : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftVar.ofOpt α = none →
      LftVar.ofOpt β = none →
      isMoveable D Δ τ_f →
      isMoveable D Δ v
  | symbolic : ∀ {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      isMoveable D Δ v
  | ifThenElse : ∀ {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      isMoveable D Δ τ₀ →
      isMoveable D Δ τ₁ →
      isMoveable D Δ v

abbrev valuesMoveable (D : DeclCtx) (Δ : TyVarCtx) (vs : List Value) : Prop :=
  ∀ v ∈ vs, v.isMoveable D Δ

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.isMoveable.lit
attribute [docRule "Var"] Value.isMoveable.var
attribute [docRule "MutBorrow"] Value.isMoveable.mutBorrow
attribute [docRule "SharedBorrow"] Value.isMoveable.shrBorrow
attribute [docRule "ReservedBorrow"] Value.isMoveable.resBorrow
attribute [docRule "Box"] Value.isMoveable.box
attribute [docRule "Bottom"] Value.isMoveable.bot
attribute [docRule "FnPtr"] Value.isMoveable.fnPtr
attribute [docRule "Tuple"] Value.isMoveable.tuple
attribute [docRule "Adt"] Value.isMoveable.adt
attribute [docRule "Cons"] Value.isMoveable.cons
attribute [docRule "MutLoan"] Value.isMoveable.mutLoan
attribute [docRule "SharedLoan"] Value.isMoveable.shrLoan
attribute [docRule "ReservedLoan"] Value.isMoveable.resLoan
attribute [docRule "Symbolic"] Value.isMoveable.symbolic
attribute [docRule "IfThenElse"] Value.isMoveable.ifThenElse

end BorrowCheck.BC

end
