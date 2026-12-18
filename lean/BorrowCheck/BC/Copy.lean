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
inductive Copyable (D : DeclCtx) (Δ : TyVarCtx) : Ty → Prop where
  /-- Copyable-Literal -/
  | lit : ∀ {v : Ty} {τ_lit : Literal.Ty},
      v = .lit τ_lit → Copyable D Δ v
  /-- Copyable-Var -/
  | var : ∀ {v : Ty} {a : String},
      v = .var a → TyVarCopy Δ a → Copyable D Δ v
  /-- Copyable-SharedBorrow -/
  | shrBorrow : ∀ {v : Ty} {α : Lifetime} {τ : Ty},
      v = .shrBorrow (some α) τ → Copyable D Δ v
  /-- Copyable-SharedLoan -/
  | shrLoan : ∀ {v : Ty}
      {α : Option Lifetime} {τ : Ty},
      v = .shrLoan α τ → Copyable D Δ τ → Copyable D Δ v
  /-- Copyable-Tuple -/
  | tuple : ∀ {v : Ty} {τs : List Ty},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), Copyable D Δ τs[i]) →
      Copyable D Δ v
  /-- Copyable-Symbolic -/
  | symbolic : ∀ {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      Copyable D Δ v
  /-- Copyable-IfThenElse -/
  | ifThenElse : ∀ {v τ₀ τ₁ : Ty} {s : SymbolicId},
      v = .ifThenElse s τ₀ τ₁ →
      Copyable D Δ τ₀ →
      Copyable D Δ τ₁ →
      Copyable D Δ v
  /-- Copyable-FnPtr -/
  | fnPtr : ∀ {v : Ty} {n : Nat} {C : List LftVarConstraint}
      {τs : List Ty} {τ : Ty},
      v = .fnPtr n C τs τ →
      Copyable D Δ v
  /-- Copyable-Adt. The reference writes the clause `C[j]`; the Lean
      lookup `C[j]? = some true` makes the clause false for an index `j` out of
      the range of `C` (Lean-only artefact). -/
  | adt : ∀ {v : Ty} {T : String} {T_d : TypeDecl} {C : List Bool}
      {αs : List Lifetime} {τs : List Ty},
      v = .adt T ((αs.map Option.some).map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      T_d.copy = some C →
      τs.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), C[j]? = some true → Copyable D Δ τs[j]) →
      Copyable D Δ v
  /-- Copyable-Cons -/
  | cons : ∀ {v : Ty} {T : String} {n : Nat} {τs υs : List Ty},
      v = .cons T n τs υs →
      (∀ k (hk : k < υs.length), Copyable D Δ υs[k]) →
      Copyable D Δ v
  /-- Copyable-Variants -/
  | variants : ∀ {v : Ty} {T : String} {τs : List Ty} {V : List (Option (List Ty))},
      v = .variants T τs V →
      (∀ n υs, Variants.lookup V n = some υs →
        ∀ k (hk : k < υs.length), Copyable D Δ υs[k]) →
      Copyable D Δ v

/-- `𝒟, Δ ⊢ copy(τ) = τ'`. -/
@[rules "Copy rules", "Copy", typst "jcopy" [true, true, true, true]]
inductive Copy (D : DeclCtx) (Δ : TyVarCtx) : Ty → Ty → Prop where
  /-- Copy-Literal -/
  | lit : ∀ {v v' : Ty} {τ_lit : Literal.Ty},
      v = .lit τ_lit → v' = .lit τ_lit → Copy D Δ v v'
  /-- Copy-Var -/
  | var : ∀ {v v' : Ty} {a : String},
      v = .var a →
      v' = .var a →
      TyVarCopy Δ a →
      Copy D Δ v v'
  /-- Copy-SharedBorrow -/
  | shrBorrow : ∀ {v v' : Ty} {α : Lifetime} {τ : Ty},
      v = .shrBorrow (some α) τ →
      v' = .shrBorrow (some α) τ →
      Copy D Δ v v'
  /-- Copy-Tuple -/
  | tuple : ∀ {v v' : Ty} {τs τs' : List Ty},
      v = .tuple τs →
      v' = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        Copy D Δ τs[i] τs'[i]) →
      Copy D Δ v v'
  /-- Copy-SharedLoan -/
  | shrLoan : ∀ {v v' : Ty}
      {α : Option Lifetime} {τ : Ty},
      v = .shrLoan α τ → Copy D Δ τ v' → Copy D Δ v v'
  /-- Copy-Symbolic -/
  | symbolic : ∀ {v v' : Ty} {s : SymbolicId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      v' = .symbolic s τ_lit →
      Copy D Δ v v'
  /-- Copy-IfThenElse -/
  | ifThenElse : ∀ {v v' τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId},
      v = .ifThenElse s τ₀ τ₁ →
      v' = .ifThenElse s τ'₀ τ'₁ →
      Copy D Δ τ₀ τ'₀ →
      Copy D Δ τ₁ τ'₁ →
      Copy D Δ v v'
  /-- Copy-FnPtr -/
  | fnPtr : ∀ {v v' : Ty} {n : Nat} {C : List LftVarConstraint}
      {τs : List Ty} {τ : Ty},
      v = .fnPtr n C τs τ →
      v' = .fnPtr n C τs τ →
      Copy D Δ v v'
  /-- Copy-Adt. The reference writes the clause `C[j]`; the Lean
      lookup `C[j]? = some true` makes the clause false for an index `j` out of
      the range of `C` (Lean-only artefact). -/
  | adt : ∀ {v v' : Ty} {T : String} {T_d : TypeDecl} {C : List Bool}
      {αs : List Lifetime} {τs : List Ty},
      v = .adt T ((αs.map Option.some).map LftVar.ofOpt) τs →
      v' = .adt T ((αs.map Option.some).map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      T_d.copy = some C →
      τs.length = T_d.typeVars.length →
      (∀ j (hj : j < τs.length), C[j]? = some true → Copyable D Δ τs[j]) →
      Copy D Δ v v'
  /-- Copy-Cons -/
  | cons : ∀ {v v' : Ty} {T : String} {n : Nat} {τs υs υs' : List Ty},
      v = .cons T n τs υs →
      v' = .cons T n τs υs' →
      (hlen : υs.length = υs'.length) →
      (∀ k (hk : k < υs.length), Copy D Δ υs[k] υs'[k]) →
      Copy D Δ v v'
  /-- Copy-Variants. The bound `hk'` is Lean-only: it follows from the preceding
      length premise. -/
  | variants : ∀ {v v' : Ty} {T : String} {τs : List Ty}
      {V V' : List (Option (List Ty))},
      v = .variants T τs V →
      v' = .variants T τs V' →
      V.length = V'.length →
      (∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none) →
      (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
        υs.length = υs'.length) →
      (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length), Copy D Δ υs[k] υs'[k]) →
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
attribute [docRule "Variants"] Copyable.variants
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
attribute [docRule "Variants"] Copy.variants

end BorrowCheck.BC

end
