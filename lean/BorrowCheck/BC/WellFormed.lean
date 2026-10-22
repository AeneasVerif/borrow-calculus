/-
  BorrowCheck.BC.WellFormed — Well-formedness of BC values

  See `doc/BC/12-well-formed.typ` for the canonical definition.
-/
module

public import BorrowCheck.BC.Compatibility
public import BorrowCheck.BC.Callable
public import BorrowCheck.BC.Env
public import BorrowCheck.BC.Termination
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- `well_formed(𝒟, Δ, τ)`: every type variable mentioned by `τ` is bound by `Δ`,
    the promised and current types of every mutable borrow and the two branches
    of every conditional are compatible, every ADT type and every ADT
    constructor have the proper number of arguments, the type arguments of an
    ADT at its `Callable`-marked parameters and every function-pointer type
    are callable, and every constructor application has fields compatible with the
    types declared by the type declaration. The binder of a function pointer is
    opened with arbitrary lifetimes. See `doc/BC/12-well-formed.typ`.

    The reference defines `well_formed` by equations; it is mechanized as an
    inductive judgement with one constructor per equation. Its lifetime
    metavariables are optional *free* lifetimes, which encodes the requirement
    that the lifetimes of `τ` are not bound outside its function pointers
    (`doc/BC/01-grammar.typ`, ⚠ Convention). -/
@[rules "Well-formed types", "WellFormed", typst "pwellformed" [true, true, true] false]
inductive Value.WellFormed (D : DeclCtx) (Δ : TyVarCtx) : Value → Prop where
  | lit : ∀ {v : Value} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      WellFormed D Δ v
  | var : ∀ {v : Value} {a : String},
      v = .var a →
      a ∈ Δ.names →
      WellFormed D Δ v
  | tuple : ∀ {v : Value} {τs : List Value},
      v = .tuple τs →
      (∀ τ ∈ τs, WellFormed D Δ τ) →
      WellFormed D Δ v
  | adt : ∀ {v : Value} {T : String} {αs : List (Option Lifetime)} {τs : List Value}
      {T_d : TypeDecl},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      T_d.lifetimes.length = αs.length →
      T_d.typeVars.length = τs.length →
      (∀ τ ∈ τs, WellFormed D Δ τ) →
      (∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
        Value.Callable D Δ τs[j]) →
      WellFormed D Δ v
  | cons : ∀ {v : Value} {T : String} {n : Nat} {τs υs : List Value} {T_d : TypeDecl},
      v = .cons T n τs υs →
      (∀ τ ∈ τs, WellFormed D Δ τ) →
      D.HasTypeDecl T T_d →
      T_d.typeVars.length = τs.length →
      n < T_d.constructors.length →
      (T_d.ctor n).fields.length = υs.length →
      (∀ k (hk : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length) (hk' : k < υs.length),
        Compat D (T_d.fieldTypes n T_d.emptyLftArgs τs)[k] υs[k]) →
      (∀ υ ∈ υs, WellFormed D Δ υ) →
      WellFormed D Δ v
  | box : ∀ {v τ : Value},
      v = .box τ →
      WellFormed D Δ τ →
      WellFormed D Δ v
  | mutBorrow : ∀ {v : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow α τ_p τ_c →
      Compat D τ_p τ_c →
      WellFormed D Δ τ_p →
      WellFormed D Δ τ_c →
      WellFormed D Δ v
  | shrBorrow : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      WellFormed D Δ τ →
      WellFormed D Δ v
  | mutLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      WellFormed D Δ τ →
      WellFormed D Δ v
  | shrLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      WellFormed D Δ τ →
      WellFormed D Δ v
  | resBorrow : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      v = .resBorrow α τ_p β τ_f →
      Compat D τ_p τ_f →
      WellFormed D Δ τ_p →
      WellFormed D Δ τ_f →
      WellFormed D Δ v
  | resLoan : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      v = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c →
      Compat D τ_p τ_f →
      WellFormed D Δ τ_p →
      WellFormed D Δ τ_c →
      WellFormed D Δ τ_f →
      WellFormed D Δ v
  | bot : ∀ {v τ : Value},
      v = .bot τ →
      WellFormed D Δ τ →
      WellFormed D Δ v
  | symbolic : ∀ {v : Value} {s : SymbolId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      WellFormed D Δ v
  | ifThenElse : ∀ {v : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      v = .ifThenElse s τ₀ τ₁ →
      Compat D τ₀ τ₁ →
      WellFormed D Δ τ₀ →
      WellFormed D Δ τ₁ →
      WellFormed D Δ v
  | fnPtr : ∀ {v : Value} {n : Nat} {C : List LftVarConstraint} {τs : List Value}
      {τ : Value} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      Value.Callable D Δ (.fnPtr n C τs τ) →
      βs.length = n →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) →
      (∀ τ_k ∈ τs, WellFormed D Δ (τ_k.openBody (βs.map some))) →
      WellFormed D Δ (τ.openBody (βs.map some)) →
      WellFormed D Δ v

abbrev Values.WellFormed (D : DeclCtx) (Δ : TyVarCtx) (τs : List Value) : Prop :=
  ∀ τ ∈ τs, τ.WellFormed D Δ

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Value.WellFormed.lit
attribute [docRule "Var"] Value.WellFormed.var
attribute [docRule "Tuple"] Value.WellFormed.tuple
attribute [docRule "Adt"] Value.WellFormed.adt
attribute [docRule "Cons"] Value.WellFormed.cons
attribute [docRule "Box"] Value.WellFormed.box
attribute [docRule "MutableBorrow"] Value.WellFormed.mutBorrow
attribute [docRule "SharedBorrow"] Value.WellFormed.shrBorrow
attribute [docRule "MutableLoan"] Value.WellFormed.mutLoan
attribute [docRule "SharedLoan"] Value.WellFormed.shrLoan
attribute [docRule "ReservedBorrow"] Value.WellFormed.resBorrow
attribute [docRule "ReservedLoan"] Value.WellFormed.resLoan
attribute [docRule "Bot"] Value.WellFormed.bot
attribute [docRule "Symbolic"] Value.WellFormed.symbolic
attribute [docRule "IfThenElse"] Value.WellFormed.ifThenElse
attribute [docRule "FnPtr"] Value.WellFormed.fnPtr

/-- Well-formedness lifted pointwise to environments. -/
def Env.WellFormed (D : DeclCtx) (Δ : TyVarCtx) (Ω : Env) : Prop :=
  Ω.bindings.Forall (fun p => p.2.WellFormed D Δ)

end BorrowCheck.BC

end
