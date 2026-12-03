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
inductive Ty.Moveable (D : DeclCtx) (Δ : TyVarCtx) : Ty → Prop where
  /-- Moveable-Literal -/
  | lit : ∀ {v : Ty} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      Moveable D Δ v
  /-- Moveable-Var -/
  | var : ∀ {v : Ty} {a : String},
      v = .var a →
      TyVarMove Δ a →
      Moveable D Δ v
  /-- Moveable-MutableBorrow -/
  | mutBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      Moveable D Δ v
  /-- Moveable-SharedBorrow -/
  | shrBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrBorrow α τ →
      Moveable D Δ v
  /-- Moveable-ReservedBorrow -/
  | resBorrow : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      Moveable D Δ v
  /-- Moveable-Box -/
  | box : ∀ {v τ : Ty},
      v = .box τ →
      Moveable D Δ v
  /-- Moveable-Bot -/
  | bot : ∀ {v τ : Ty},
      v = .bot τ →
      Moveable D Δ v
  /-- Moveable-FnPtr -/
  | fnPtr : ∀ {v : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty}
      {τ : Ty},
      v = .fnPtr n C τs τ →
      Moveable D Δ v
  /-- Moveable-Tuple -/
  | tuple : ∀ {v : Ty} {τs : List Ty},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), Moveable D Δ τs[i]) →
      Moveable D Δ v
  /-- Moveable-Adt: an ADT is moveable only if it declares a move clause, and
      then only the type parameters that the clause selects have to be
      moveable. The reference writes the clause `C[j]`; the Lean
      lookup `C[j]? = some true` makes the clause false for an index `j` out of
      the range of `C` (Lean-only artefact). -/
  | adt : ∀ {v : Ty} {T : String} {T_d : TypeDecl} {C : List Bool}
      {αs : List (Option Lifetime)} {τs : List Ty},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      T_d.move = some C →
      τs.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), C[j]? = some true → Moveable D Δ τs[j]) →
      Moveable D Δ v
  /-- Moveable-Cons: a constructor application is moveable when all its fields
      are. -/
  | cons : ∀ {v : Ty} {T : String} {n : Nat} {τs υs : List Ty},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), Moveable D Δ υs[k]) →
      Moveable D Δ v
  /-- Moveable-MutableLoan -/
  | mutLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .mutLoan α τ →
      LftVar.ofOpt α = none →
      Moveable D Δ τ →
      Moveable D Δ v
  /-- Moveable-SharedLoan -/
  | shrLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrLoan α τ →
      LftVar.ofOpt α = none →
      Moveable D Δ τ →
      Moveable D Δ v
  /-- Moveable-ReservedLoan -/
  | resLoan : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      LftVar.ofOpt α = none →
      LftVar.ofOpt β = none →
      Moveable D Δ τ_f →
      Moveable D Δ v
  /-- Moveable-Symbolic -/
  | symbolic : ∀ {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      Moveable D Δ v
  /-- Moveable-IfThenElse -/
  | ifThenElse : ∀ {v : Ty} {s : SymbolicId} {τ₀ τ₁ : Ty},
      v = .ifThenElse s τ₀ τ₁ →
      Moveable D Δ τ₀ →
      Moveable D Δ τ₁ →
      Moveable D Δ v
  /-- Moveable-Variants -/
  | variants : ∀ {v : Ty} {T : String} {τs : List Ty} {V : List (Option (List Ty))},
      v = .variants T τs V →
      (∀ n υs, Variants.lookup V n = some υs →
        ∀ k (hk : k < υs.length), Moveable D Δ υs[k]) →
      Moveable D Δ v

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Ty.Moveable.lit
attribute [docRule "Var"] Ty.Moveable.var
attribute [docRule "MutableBorrow"] Ty.Moveable.mutBorrow
attribute [docRule "SharedBorrow"] Ty.Moveable.shrBorrow
attribute [docRule "ReservedBorrow"] Ty.Moveable.resBorrow
attribute [docRule "Box"] Ty.Moveable.box
attribute [docRule "Bot"] Ty.Moveable.bot
attribute [docRule "FnPtr"] Ty.Moveable.fnPtr
attribute [docRule "Tuple"] Ty.Moveable.tuple
attribute [docRule "Adt"] Ty.Moveable.adt
attribute [docRule "Cons"] Ty.Moveable.cons
attribute [docRule "MutableLoan"] Ty.Moveable.mutLoan
attribute [docRule "SharedLoan"] Ty.Moveable.shrLoan
attribute [docRule "ReservedLoan"] Ty.Moveable.resLoan
attribute [docRule "Symbolic"] Ty.Moveable.symbolic
attribute [docRule "IfThenElse"] Ty.Moveable.ifThenElse
attribute [docRule "Variants"] Ty.Moveable.variants

end BorrowCheck.BC

end
