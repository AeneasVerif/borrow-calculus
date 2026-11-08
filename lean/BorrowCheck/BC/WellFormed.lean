/-
  BorrowCheck.BC.WellFormed — Well-formedness of BC values

  See `doc/BC/13-well-formed.typ` for the canonical definition.
-/
module

public import BorrowCheck.BC.Compatibility
public import BorrowCheck.BC.Env
public import BorrowCheck.BC.Termination
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- `well_formed(𝒟, Δ, τ)`: every type variable mentioned by `τ` is bound by `Δ`,
    the promised and current types of every mutable borrow and the two branches
    of every conditional are compatible, every ADT type and every ADT
    constructor have the proper number of arguments, and every constructor
    application has fields compatible with the
    types declared by the type declaration. The binder of a function pointer is
    opened with arbitrary lifetimes. See `doc/BC/13-well-formed.typ`.

    The reference defines `well_formed` by equations; it is mechanized as an
    inductive judgement with one constructor per equation. Its lifetime
    metavariables are optional *free* lifetimes, which encodes the requirement
    that all bound lifetimes of `τ` are properly captured by binders (at the level
    of function pointers) (`doc/BC/01-grammar.typ`, ⚠ Convention). -/
@[rules "Well-formed types", "WellFormed", typst "pwellformed" [true, true, true] false]
inductive Value.WellFormed (D : DeclCtx) (Δ : TyVarCtx) : Value → Prop where
  /-- WellFormed-Literal -/
  | lit : ∀ {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      WellFormed D Δ v
  /-- WellFormed-Var -/
  | var : ∀ {v : Value} {a : String},
      v = .var a →
      a ∈ Δ.names →
      WellFormed D Δ v
  /-- WellFormed-Tuple -/
  | tuple : ∀ {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), WellFormed D Δ τs[i]) →
      WellFormed D Δ v
  /-- WellFormed-Adt -/
  | adt : ∀ {v : Value} {T : String} {αs : List (Option Lifetime)} {τs : List Value}
      {T_d : TypeDecl},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      T_d.lifetimes.length = αs.length →
      T_d.typeVars.length = τs.length →
      (∀ j (hj : j < τs.length), WellFormed D Δ τs[j]) →
      WellFormed D Δ v
  /-- WellFormed-Cons. The `let σ = {T_d.lifetimes[i] ↦ ∅, T_d.typeVars[j] ↦ τ_j}`
      of the reference is the premise `σ = T_d.substParams T_d.emptyLftArgs τs`. -/
  | cons : ∀ {v : Value} {T : String} {n : Nat} {τs υs : List Value} {T_d : TypeDecl}
      {σ : Subst},
      v = .cons T n τs υs →
      (∀ j (hj : j < τs.length), WellFormed D Δ τs[j]) →
      D.HasTypeDecl T T_d →
      T_d.typeVars.length = τs.length →
      n < T_d.constructors.length →
      (hlen : (T_d.ctor n).fields.length = υs.length) →
      σ = T_d.substParams T_d.emptyLftArgs τs →
      (∀ k (hk : k < υs.length),
        Compat D (Value.subst σ (T_d.ctor n).fields[k]) υs[k]) →
      (∀ k (hk : k < υs.length), WellFormed D Δ υs[k]) →
      WellFormed D Δ v
  /-- WellFormed-Box -/
  | box : ∀ {v τ : Value},
      v = .box τ →
      WellFormed D Δ τ →
      WellFormed D Δ v
  /-- WellFormed-MutableBorrow -/
  | mutBorrow : ∀ {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      Compat D τ_p τ_c →
      WellFormed D Δ τ_p →
      WellFormed D Δ τ_c →
      WellFormed D Δ v
  /-- WellFormed-SharedBorrow -/
  | shrBorrow : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      WellFormed D Δ τ →
      WellFormed D Δ v
  /-- WellFormed-ReservedBorrow -/
  | resBorrow : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      Compat D τ_p τ_f →
      WellFormed D Δ τ_p →
      WellFormed D Δ τ_f →
      WellFormed D Δ v
  /-- WellFormed-MutableLoan -/
  | mutLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      WellFormed D Δ τ →
      WellFormed D Δ v
  /-- WellFormed-SharedLoan -/
  | shrLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      WellFormed D Δ τ →
      WellFormed D Δ v
  /-- WellFormed-ReservedLoan -/
  | resLoan : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c →
      Compat D τ_p τ_f →
      WellFormed D Δ τ_p →
      WellFormed D Δ τ_c →
      WellFormed D Δ τ_f →
      WellFormed D Δ v
  /-- WellFormed-Bot -/
  | bot : ∀ {v τ : Value},
      v = .bot τ →
      WellFormed D Δ τ →
      WellFormed D Δ v
  /-- WellFormed-Symbolic -/
  | symbolic : ∀ {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      WellFormed D Δ v
  /-- WellFormed-IfThenElse -/
  | ifThenElse : ∀ {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      Compat D τ₀ τ₁ →
      WellFormed D Δ τ₀ →
      WellFormed D Δ τ₁ →
      WellFormed D Δ v
  /-- WellFormed-FnPtr -/
  | fnPtr : ∀ {v : Value} {n : Nat} {C : List LftVarConstraint} {τs : List Value}
      {τ : Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      βs.length = n →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) →
      (∀ k (hk : k < τs.length), WellFormed D Δ (τs[k].openBody (βs.map some))) →
      WellFormed D Δ (τ.openBody (βs.map some)) →
      WellFormed D Δ v

/-- Well-formedness lifted pointwise to environments:
    `well_formed(𝒟, Δ, Ω) ::= ∀ (x, τ) ∈ Ω, well_formed(𝒟, Δ, τ)`. -/
@[typst "pwellformed" [true, true, true] false]
def Env.WellFormed (D : DeclCtx) (Δ : TyVarCtx) (Ω : Env) : Prop :=
  ∀ x τ, (x, τ) ∈ Ω.bindings → τ.WellFormed D Δ

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.WellFormed.lit
attribute [docRule "Var"] Value.WellFormed.var
attribute [docRule "Tuple"] Value.WellFormed.tuple
attribute [docRule "Adt"] Value.WellFormed.adt
attribute [docRule "Cons"] Value.WellFormed.cons
attribute [docRule "Box"] Value.WellFormed.box
attribute [docRule "MutableBorrow"] Value.WellFormed.mutBorrow
attribute [docRule "SharedBorrow"] Value.WellFormed.shrBorrow
attribute [docRule "ReservedBorrow"] Value.WellFormed.resBorrow
attribute [docRule "MutableLoan"] Value.WellFormed.mutLoan
attribute [docRule "SharedLoan"] Value.WellFormed.shrLoan
attribute [docRule "ReservedLoan"] Value.WellFormed.resLoan
attribute [docRule "Bot"] Value.WellFormed.bot
attribute [docRule "Symbolic"] Value.WellFormed.symbolic
attribute [docRule "IfThenElse"] Value.WellFormed.ifThenElse
attribute [docRule "FnPtr"] Value.WellFormed.fnPtr

end BorrowCheck.BC

end
