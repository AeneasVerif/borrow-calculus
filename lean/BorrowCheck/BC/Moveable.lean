/-
  BorrowCheck.BC.Moveable — the moveability predicate on BC types

  See `doc/BC/10-operand.typ` (`Op-Move`) and `doc/BC/15-adt.typ` (the move
  clause of a type declaration) for the canonical definitions.

  This lives in its own module rather than beside `Op-Move` in `EvalOperand.lean`
  because `TypeDeclWellFormed.lean` needs moveability to state the well-formedness of
  a move clause, and must not depend on the evaluation judgements.
-/
module

public import BorrowCheck.BC.Declarations
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- `moveable(𝒟, Δ, τ)` (`doc/BC/10-operand.typ`, *Definition (moveable)*).

    The reference defines `moveable` by equations; it is mechanized as an
    inductive predicate with one constructor per equation, so that its lifetime
    metavariables range over optional *free* lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention).

    A loan is moveable exactly when its lifetime is empty: a loan for a non-empty
    lifetime records an outstanding borrow, but a loan for `∅` can never be
    claimed, so the place simply holds `τ`. The premise `α? = ∅` is stated on the
    lifetime coerced into a lifetime variable (`LftVar.ofOpt α = none`, equivalent
    to `α = none`) so that it stays a premise, as in the reference, instead of
    being substituted into the conclusion by the document generator. -/
@[rules "Moveable types", "Moveable", typst "pmoveable" [true, true, true]]
inductive Value.isMoveable (D : DeclCtx) (Δ : TyVarCtx) : Value → Prop where
  /-- Moveable-Literal -/
  | lit : ∀ {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      isMoveable D Δ v
  /-- Moveable-Var -/
  | var : ∀ {v : Value} {a : String},
      v = .var a →
      TyVarMove Δ a →
      isMoveable D Δ v
  /-- Moveable-MutableBorrow -/
  | mutBorrow : ∀ {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      isMoveable D Δ v
  /-- Moveable-SharedBorrow -/
  | shrBorrow : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      isMoveable D Δ v
  /-- Moveable-ReservedBorrow -/
  | resBorrow : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      isMoveable D Δ v
  /-- Moveable-Box -/
  | box : ∀ {v τ : Value},
      v = .box τ →
      isMoveable D Δ v
  /-- Moveable-Bot -/
  | bot : ∀ {v τ : Value},
      v = .bot τ →
      isMoveable D Δ v
  /-- Moveable-FnPtr -/
  | fnPtr : ∀ {v : Value} {n : Nat} {C : List LftVarConstraint} {τs : List Value}
      {τ : Value},
      v = .fnPtr n C τs τ →
      isMoveable D Δ v
  /-- Moveable-Tuple -/
  | tuple : ∀ {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), isMoveable D Δ τs[i]) →
      isMoveable D Δ v
  /-- Moveable-Adt: an ADT is moveable only if it declares a move clause, and
      then only the type parameters that the clause selects have to be
      moveable. The reference writes the clause `C[j]`; the Lean
      lookup `C[j]? = some true` makes the clause false for an index `j` out of
      the range of `C` (Lean-only artefact). -/
  | adt : ∀ {v : Value} {T : String} {T_d : TypeDecl} {C : List Bool}
      {αs : List (Option Lifetime)} {τs : List Value},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      T_d.move = some C →
      τs.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), C[j]? = some true → isMoveable D Δ τs[j]) →
      isMoveable D Δ v
  /-- Moveable-Cons: a constructor application is moveable when all its fields
      are. -/
  | cons : ∀ {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), isMoveable D Δ υs[k]) →
      isMoveable D Δ v
  /-- Moveable-MutableLoan -/
  | mutLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      LftVar.ofOpt α = none →
      isMoveable D Δ τ →
      isMoveable D Δ v
  /-- Moveable-SharedLoan -/
  | shrLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      LftVar.ofOpt α = none →
      isMoveable D Δ τ →
      isMoveable D Δ v
  /-- Moveable-ReservedLoan -/
  | resLoan : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      LftVar.ofOpt α = none →
      LftVar.ofOpt β = none →
      isMoveable D Δ τ_f →
      isMoveable D Δ v
  /-- Moveable-Symbolic -/
  | symbolic : ∀ {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      isMoveable D Δ v
  /-- Moveable-IfThenElse -/
  | ifThenElse : ∀ {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      isMoveable D Δ τ₀ →
      isMoveable D Δ τ₁ →
      isMoveable D Δ v

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.isMoveable.lit
attribute [docRule "Var"] Value.isMoveable.var
attribute [docRule "MutableBorrow"] Value.isMoveable.mutBorrow
attribute [docRule "SharedBorrow"] Value.isMoveable.shrBorrow
attribute [docRule "ReservedBorrow"] Value.isMoveable.resBorrow
attribute [docRule "Box"] Value.isMoveable.box
attribute [docRule "Bot"] Value.isMoveable.bot
attribute [docRule "FnPtr"] Value.isMoveable.fnPtr
attribute [docRule "Tuple"] Value.isMoveable.tuple
attribute [docRule "Adt"] Value.isMoveable.adt
attribute [docRule "Cons"] Value.isMoveable.cons
attribute [docRule "MutableLoan"] Value.isMoveable.mutLoan
attribute [docRule "SharedLoan"] Value.isMoveable.shrLoan
attribute [docRule "ReservedLoan"] Value.isMoveable.resLoan
attribute [docRule "Symbolic"] Value.isMoveable.symbolic
attribute [docRule "IfThenElse"] Value.isMoveable.ifThenElse

end BorrowCheck.BC

end
