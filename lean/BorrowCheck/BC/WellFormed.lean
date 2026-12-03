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
    of every conditional are compatible, every ADT type, every ADT
    constructor and every set of variants have the proper number of arguments,
    and every constructor application (and every variant of a set of variants)
    has fields compatible with the
    types declared by the type declaration. The binder of a function pointer is
    opened with arbitrary lifetimes. See `doc/BC/13-well-formed.typ`.

    The reference defines `well_formed` by equations; it is mechanized as an
    inductive judgement with one constructor per equation. Its lifetime
    metavariables are optional *free* lifetimes, which encodes the requirement
    that all bound lifetimes of `τ` are properly captured by binders (at the level
    of function pointers) (`doc/BC/01-grammar.typ`, ⚠ Convention). -/
@[rules "Well-formed types", "WellFormed", typst "pwellformed" [true, true, true] false]
inductive Ty.WellFormed (D : DeclCtx) (Δ : TyVarCtx) : Ty → Prop where
  /-- WellFormed-Literal -/
  | lit : ∀ {v : Ty} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      WellFormed D Δ v
  /-- WellFormed-Var -/
  | var : ∀ {v : Ty} {a : String},
      v = .var a →
      a ∈ Δ.names →
      WellFormed D Δ v
  /-- WellFormed-Tuple -/
  | tuple : ∀ {v : Ty} {τs : List Ty},
      v = .tuple τs →
      (∀ i (hi : i < τs.length), WellFormed D Δ τs[i]) →
      WellFormed D Δ v
  /-- WellFormed-Adt -/
  | adt : ∀ {v : Ty} {T : String} {αs : List (Option Lifetime)} {τs : List Ty}
      {T_d : TypeDecl},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      T_d.lifetimes.length = αs.length →
      T_d.typeVars.length = τs.length →
      (∀ j (hj : j < τs.length), WellFormed D Δ τs[j]) →
      WellFormed D Δ v
  /-- WellFormed-Cons. The `let σ = {T_d.lifetimes[i] ↦ ∅, T_d.typeVars[j] ↦ τ_j}`
      of the reference is the premise `σ = T_d.substParams T_d.emptyLftArgs τs`. -/
  | cons : ∀ {v : Ty} {T : String} {n : Nat} {τs υs : List Ty} {T_d : TypeDecl}
      {σ : Subst},
      v = .cons T n τs υs →
      (∀ j (hj : j < τs.length), WellFormed D Δ τs[j]) →
      D.HasTypeDecl T T_d →
      T_d.typeVars.length = τs.length →
      n < T_d.constructors.length →
      (hlen : (T_d.ctor n).fields.length = υs.length) →
      σ = T_d.substParams T_d.emptyLftArgs τs →
      (∀ k (hk : k < υs.length),
        Compat D (Ty.subst σ (T_d.ctor n).fields[k]) υs[k]) →
      (∀ k (hk : k < υs.length), WellFormed D Δ υs[k]) →
      WellFormed D Δ v
  /-- WellFormed-Box -/
  | box : ∀ {v τ : Ty},
      v = .box τ →
      WellFormed D Δ τ →
      WellFormed D Δ v
  /-- WellFormed-MutableBorrow -/
  | mutBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      Compat D τ_p τ_c →
      WellFormed D Δ τ_p →
      WellFormed D Δ τ_c →
      WellFormed D Δ v
  /-- WellFormed-SharedBorrow -/
  | shrBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrBorrow α τ →
      WellFormed D Δ τ →
      WellFormed D Δ v
  /-- WellFormed-ReservedBorrow -/
  | resBorrow : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      Compat D τ_p τ_f →
      WellFormed D Δ τ_p →
      WellFormed D Δ τ_f →
      WellFormed D Δ v
  /-- WellFormed-MutableLoan -/
  | mutLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .mutLoan α τ →
      WellFormed D Δ τ →
      WellFormed D Δ v
  /-- WellFormed-SharedLoan -/
  | shrLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrLoan α τ →
      WellFormed D Δ τ →
      WellFormed D Δ v
  /-- WellFormed-ReservedLoan -/
  | resLoan : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c →
      Compat D τ_p τ_f →
      WellFormed D Δ τ_p →
      WellFormed D Δ τ_c →
      WellFormed D Δ τ_f →
      WellFormed D Δ v
  /-- WellFormed-Bot -/
  | bot : ∀ {v τ : Ty},
      v = .bot τ →
      WellFormed D Δ τ →
      WellFormed D Δ v
  /-- WellFormed-Symbolic -/
  | symbolic : ∀ {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      WellFormed D Δ v
  /-- WellFormed-IfThenElse -/
  | ifThenElse : ∀ {v : Ty} {s : SymbolicId} {τ₀ τ₁ : Ty},
      v = .ifThenElse s τ₀ τ₁ →
      Compat D τ₀ τ₁ →
      WellFormed D Δ τ₀ →
      WellFormed D Δ τ₁ →
      WellFormed D Δ v
  /-- WellFormed-Variants. As for `WellFormed-Cons`, the `let σ = …` of the
      reference is the premise `σ = T_d.substParams T_d.emptyLftArgs τs`. The
      bound `hk'` is Lean-only: it follows from the preceding length premise. -/
  | variants : ∀ {v : Ty} {T : String} {τs : List Ty} {V : List (Option (List Ty))}
      {T_d : TypeDecl} {σ : Subst},
      v = .variants T τs V →
      (∀ j (hj : j < τs.length), WellFormed D Δ τs[j]) →
      D.HasTypeDecl T T_d →
      T_d.typeVars.length = τs.length →
      T_d.constructors.length = V.length →
      (∃ n, Variants.lookup V n ≠ none) →
      σ = T_d.substParams T_d.emptyLftArgs τs →
      (∀ n υs, Variants.lookup V n = some υs → (T_d.ctor n).fields.length = υs.length) →
      (∀ n υs, Variants.lookup V n = some υs →
        ∀ k (hk : k < υs.length) (hk' : k < (T_d.ctor n).fields.length),
          Compat D (Ty.subst σ (T_d.ctor n).fields[k]) υs[k]) →
      (∀ n υs, Variants.lookup V n = some υs →
        ∀ k (hk : k < υs.length), WellFormed D Δ υs[k]) →
      WellFormed D Δ v
  /-- WellFormed-FnPtr -/
  | fnPtr : ∀ {v : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty}
      {τ : Ty} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      βs.length = n →
      LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C) →
      (∀ k (hk : k < τs.length), WellFormed D Δ (τs[k].open (βs.map some))) →
      WellFormed D Δ (τ.open (βs.map some)) →
      WellFormed D Δ v

/-- Well-formedness lifted pointwise to environments:
    `well_formed(𝒟, Δ, Ω) ::= ∀ (x, τ) ∈ Ω, well_formed(𝒟, Δ, τ)`. -/
@[typst "pwellformed" [true, true, true] false]
def Env.WellFormed (D : DeclCtx) (Δ : TyVarCtx) (Ω : Env) : Prop :=
  ∀ x τ, (x, τ) ∈ Ω.bindings → τ.WellFormed D Δ

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Ty.WellFormed.lit
attribute [docRule "Var"] Ty.WellFormed.var
attribute [docRule "Tuple"] Ty.WellFormed.tuple
attribute [docRule "Adt"] Ty.WellFormed.adt
attribute [docRule "Cons"] Ty.WellFormed.cons
attribute [docRule "Box"] Ty.WellFormed.box
attribute [docRule "MutableBorrow"] Ty.WellFormed.mutBorrow
attribute [docRule "SharedBorrow"] Ty.WellFormed.shrBorrow
attribute [docRule "ReservedBorrow"] Ty.WellFormed.resBorrow
attribute [docRule "MutableLoan"] Ty.WellFormed.mutLoan
attribute [docRule "SharedLoan"] Ty.WellFormed.shrLoan
attribute [docRule "ReservedLoan"] Ty.WellFormed.resLoan
attribute [docRule "Bot"] Ty.WellFormed.bot
attribute [docRule "Symbolic"] Ty.WellFormed.symbolic
attribute [docRule "IfThenElse"] Ty.WellFormed.ifThenElse
attribute [docRule "Variants"] Ty.WellFormed.variants
attribute [docRule "FnPtr"] Ty.WellFormed.fnPtr

end BorrowCheck.BC

end
