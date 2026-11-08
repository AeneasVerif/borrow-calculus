/-
  BorrowCheck.BC.Copy — copyable types and the copy judgement on BC types

  See `doc/BC/10-operand.typ` (§ Copyable types, `Op-Copy`) and
  `doc/BC/15-adt.typ` (the copy clause of a type declaration) for the canonical
  definitions.

  This lives in its own module rather than beside `Op-Copy` in
  `EvalOperand.lean` because `TypeDeclWellFormed.lean` needs copyability to state the
  well-formedness of a copy clause, and must not depend on the evaluation
  judgements (as for `Moveable.lean`).
-/
module

public import BorrowCheck.BC.Declarations
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- `copyable(𝒟, Δ, τ)`. An ADT is copyable only if its declaration has a copy
    clause. The lifetime arguments of `Copyable-Adt` are non-empty free
    lifetimes `α_i`, coerced into lifetime variables. -/
@[rules "Copyable types", "Copyable", typst "pcopyable" [true, true, true]]
inductive Copyable (D : DeclCtx) (Δ : TyVarCtx) : Value → Prop where
  /-- Copyable-Literal -/
  | lit : ∀ {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit → Copyable D Δ v
  /-- Copyable-Var -/
  | var : ∀ {v : Value} {a : String},
      v = .var a → TyVarCopy Δ a → Copyable D Δ v
  /-- Copyable-SharedBorrow -/
  | shrBorrow : ∀ {v : Value} {α : Lifetime} {τ : Value},
      v = .shrBorrow (some α) τ → Copyable D Δ v
  /-- Copyable-SharedLoan -/
  | shrLoan : ∀ {v : Value}
      {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ → Copyable D Δ τ → Copyable D Δ v
  /-- Copyable-Tuple -/
  | tuple : ∀ {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), Copyable D Δ τs[i]) →
      Copyable D Δ v
  /-- Copyable-Symbolic -/
  | symbolic : ∀ {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      Copyable D Δ v
  /-- Copyable-IfThenElse -/
  | ifThenElse : ∀ {v τ₀ τ₁ : Value} {s : SymbolId},
      v = .ifThenElse s τ₀ τ₁ →
      Copyable D Δ τ₀ →
      Copyable D Δ τ₁ →
      Copyable D Δ v
  /-- Copyable-FnPtr -/
  | fnPtr : ∀ {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ →
      Copyable D Δ v
  /-- Copyable-Adt. The reference writes the clause `C[j]`; the Lean
      lookup `C[j]? = some true` makes the clause false for an index `j` out of
      the range of `C` (Lean-only artefact). -/
  | adt : ∀ {v : Value} {T : String} {T_d : TypeDecl} {C : List Bool}
      {αs : List Lifetime} {τs : List Value},
      v = .adt T ((αs.map Option.some).map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      T_d.copy = some C →
      τs.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), C[j]? = some true → Copyable D Δ τs[j]) →
      Copyable D Δ v
  /-- Copyable-Cons -/
  | cons : ∀ {v : Value} {T : String} {n : Nat} {τs υs : List Value},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), Copyable D Δ υs[k]) →
      Copyable D Δ v

/-- `𝒟, Δ ⊢ copy(τ) = τ'`. -/
@[rules "Copy rules", "Copy", typst "jcopy" [true, true, true, true]]
inductive Copy (D : DeclCtx) (Δ : TyVarCtx) : Value → Value → Prop where
  /-- Copy-Literal -/
  | lit : ∀ {v v' : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit → v' = .lit τ_lit → Copy D Δ v v'
  /-- Copy-Var -/
  | var : ∀ {v v' : Value} {a : String},
      v = .var a →
      v' = .var a →
      TyVarCopy Δ a →
      Copy D Δ v v'
  /-- Copy-SharedBorrow -/
  | shrBorrow : ∀ {v v' : Value} {α : Lifetime} {τ : Value},
      v = .shrBorrow (some α) τ →
      v' = .shrBorrow (some α) τ →
      Copy D Δ v v'
  /-- Copy-Tuple -/
  | tuple : ∀ {v v' : Value} {τs τs' : List Value},
      v = .tuple τs →
      v' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        Copy D Δ τs[i] τs'[i]) →
      Copy D Δ v v'
  /-- Copy-SharedLoan -/
  | shrLoan : ∀ {v v' : Value}
      {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ → Copy D Δ τ v' → Copy D Δ v v'
  /-- Copy-Symbolic -/
  | symbolic : ∀ {v v' : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      v' = .symbolic s τ_lit →
      Copy D Δ v v'
  /-- Copy-IfThenElse -/
  | ifThenElse : ∀ {v v' τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId},
      v = .ifThenElse s τ₀ τ₁ →
      v' = .ifThenElse s τ'₀ τ'₁ →
      Copy D Δ τ₀ τ'₀ →
      Copy D Δ τ₁ τ'₁ →
      Copy D Δ v v'
  /-- Copy-FnPtr -/
  | fnPtr : ∀ {v v' : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ →
      v' = .fnPtr n C τs τ →
      Copy D Δ v v'
  /-- Copy-Adt. The reference writes the clause `C[j]`; the Lean
      lookup `C[j]? = some true` makes the clause false for an index `j` out of
      the range of `C` (Lean-only artefact). -/
  | adt : ∀ {v v' : Value} {T : String} {T_d : TypeDecl} {C : List Bool}
      {αs : List Lifetime} {τs : List Value},
      v = .adt T ((αs.map Option.some).map LftVar.ofOpt) τs →
      v' = .adt T ((αs.map Option.some).map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      T_d.copy = some C →
      τs.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), C[j]? = some true → Copyable D Δ τs[j]) →
      Copy D Δ v v'
  /-- Copy-Cons -/
  | cons : ∀ {v v' : Value} {T : String} {n : Nat} {τs υs υs' : List Value},
      v = .cons T n τs υs →
      v' = .cons T n τs υs' →
      (hlen : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), Copy D Δ υs[k] υs'[k]) →
      Copy D Δ v v'

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Copyable.lit
attribute [docRule "Var"] Copyable.var
attribute [docRule "SharedBorrow"] Copyable.shrBorrow
attribute [docRule "SharedLoan"] Copyable.shrLoan
attribute [docRule "Tuple"] Copyable.tuple
attribute [docRule "Symbolic"] Copyable.symbolic
attribute [docRule "IfThenElse"] Copyable.ifThenElse
attribute [docRule "FnPtr"] Copyable.fnPtr
attribute [docRule "Adt"] Copyable.adt
attribute [docRule "Cons"] Copyable.cons
attribute [docRule "Literal"] Copy.lit
attribute [docRule "Var"] Copy.var
attribute [docRule "SharedBorrow"] Copy.shrBorrow
attribute [docRule "Tuple"] Copy.tuple
attribute [docRule "SharedLoan"] Copy.shrLoan
attribute [docRule "Symbolic"] Copy.symbolic
attribute [docRule "IfThenElse"] Copy.ifThenElse
attribute [docRule "FnPtr"] Copy.fnPtr
attribute [docRule "Adt"] Copy.adt
attribute [docRule "Cons"] Copy.cons

end BorrowCheck.BC

end
