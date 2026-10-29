/-
  BorrowCheck.BC.SharedVariance — Shared-covariant existential lifetimes

  See `doc/BC/15-adt.typ`, § Shared-covariant existential lifetimes, for the canonical
  definitions: the mode states, the shared variance judgement `sv(𝒟, X, ς, τ)` and the
  predicate `exists_shared_covariant(𝒟, T_d, n)`.
-/
module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- The mode states `ς ∈ {E⁺, E, S}` of the shared variance judgement: `E⁺` stands for
    `shared-exists(μ)` with `μ ≤ ρ^?`, `E` for `shared-exists(μ)` for an unknown `μ`,
    and `S` for `shared-strict`. -/
inductive SvState where
  /-- `E⁺` -/
  | exLe
  /-- `E` -/
  | ex
  /-- `S` -/
  | strict
  deriving DecidableEq

attribute [typst "svexle"] SvState.exLe
attribute [typst "svex"] SvState.ex
attribute [typst "svstrict"] SvState.strict

/-- `α^? ∈ X`: the optional lifetime `α^?` belongs to the set of lifetimes `X` (`∅` never
    does). -/
@[typst "plftoptin" [true, true] false]
def LftOptIn (α : Option Lifetime) (X : Finset Lifetime) : Prop :=
  ∃ a, α = some a ∧ a ∈ X

/-- `α^? ∉ X`: the optional lifetime `α^?` does not belong to the set of lifetimes `X`
    (`∅` never does). -/
@[typst "plftoptnotin" [true, true] false]
def LftOptNotIn (α : Option Lifetime) (X : Finset Lifetime) : Prop :=
  ∀ a, α = some a → a ∉ X

open Classical in
/-- The shared variance judgement `sv(𝒟, X, ς, τ)`: the lifetimes `X` are used
    shared-covariantly in `τ`, in the mode state `ς`.

    The premise `∀ j. if c_j then sv(𝒟, X, S, τ_j) else X ∩ lifetimes(τ_j) = ∅` of
    SharedVariance-Adt is stated as the two premises `∀ j. c_j → sv(𝒟, X, S, τ_j)` and
    `∀ j. ¬ c_j → X ∩ lifetimes(τ_j) = ∅`: Lean rejects the occurrence of the judgement
    being defined under an `if` (and under a conjunction), and the `if` cannot be split
    into one constructor per branch since it is under the quantifier `∀ j`. -/
@[rules "Shared variance rules", "SharedVariance",
  typst "psv" [true, true, true, true]]
inductive SharedVariance (D : DeclCtx) (X : Finset Lifetime) : SvState → Value → Prop where
  /-- SharedVariance-Free -/
  | free : ∀ {ς : SvState} {τ : Value},
      X ∩ τ.allLifetimes = ∅ →
      SharedVariance D X ς τ
  /-- SharedVariance-Tuple -/
  | tuple : ∀ {ς : SvState} {τ : Value} {τs : List Value},
      τ = .tuple τs →
      (∀ i (hi : i < τs.length), SharedVariance D X ς τs[i]) →
      SharedVariance D X ς τ
  /-- SharedVariance-Box -/
  | box : ∀ {ς : SvState} {τ τ₀ : Value},
      τ = .box τ₀ →
      SharedVariance D X ς τ₀ →
      SharedVariance D X ς τ
  /-- SharedVariance-IfThenElse -/
  | ifThenElse : ∀ {ς : SvState} {τ : Value} {s : SymbolId} {τ₀ τ₁ : Value},
      τ = .ifThenElse s τ₀ τ₁ →
      SharedVariance D X ς τ₀ →
      SharedVariance D X ς τ₁ →
      SharedVariance D X ς τ
  /-- SharedVariance-Cons -/
  | cons : ∀ {ς : SvState} {τ : Value} {U : String} {n : Nat} {τs υs : List Value},
      τ = .cons U n τs υs →
      (∀ k (hk : k < υs.length), SharedVariance D X ς υs[k]) →
      SharedVariance D X ς τ
  /-- SharedVariance-SharedBorrow -/
  | shrBorrow : ∀ {ς : SvState} {τ : Value} {α : Option Lifetime} {τ₀ : Value},
      τ = .shrBorrow α τ₀ →
      SharedVariance D X (if LftOptIn α X then .exLe else .ex) τ₀ →
      SharedVariance D X ς τ
  /-- SharedVariance-MutBorrow-Exists -/
  | mutBorrowExists : ∀ {ς : SvState} {τ : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      ς ∈ ({.exLe, .ex} : Set SvState) →
      SharedVariance D X (if ς = .exLe ∧ LftOptIn α X then .exLe else .strict) τ_c →
      SharedVariance D X ς τ
  /-- SharedVariance-MutBorrow-Strict -/
  | mutBorrowStrict : ∀ {ς : SvState} {τ : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      ς = .strict →
      X ∩ τ_p.allLifetimes = ∅ →
      SharedVariance D X .strict τ_c →
      SharedVariance D X ς τ
  /-- SharedVariance-MutLoan -/
  | mutLoan : ∀ {ς : SvState} {τ : Value} {α : Option Lifetime} {τ₀ : Value},
      τ = .mutLoan α τ₀ →
      ς = .exLe ∨ LftOptNotIn α X →
      SharedVariance D X .strict τ₀ →
      SharedVariance D X ς τ
  /-- SharedVariance-SharedLoan -/
  | shrLoan : ∀ {ς : SvState} {τ : Value} {α : Option Lifetime} {τ₀ : Value},
      τ = .shrLoan α τ₀ →
      SharedVariance D X ς τ₀ →
      SharedVariance D X ς τ
  /-- SharedVariance-Adt -/
  | adt : ∀ {ς : SvState} {τ : Value} {U : String} {U_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value},
      τ = .adt U (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl U U_d →
      U_d.lifetimes.length = αs.length →
      U_d.typeVars.length = τs.length →
      (∀ i (hi : i < αs.length), LftOptNotIn αs[i] X) →
      (∀ j (hj : j < τs.length),
        U_d.tyVarVariance j = .covariant ∧ ¬ U_d.callable[j]? = some true →
          SharedVariance D X .strict τs[j]) →
      (∀ j (hj : j < τs.length),
        ¬ (U_d.tyVarVariance j = .covariant ∧ ¬ U_d.callable[j]? = some true) →
          X ∩ τs[j].allLifetimes = ∅) →
      SharedVariance D X ς τ

attribute [docRule "Free"] SharedVariance.free
attribute [docRule "Tuple"] SharedVariance.tuple
attribute [docRule "Box"] SharedVariance.box
attribute [docRule "IfThenElse"] SharedVariance.ifThenElse
attribute [docRule "Cons"] SharedVariance.cons
attribute [docRule "SharedBorrow"] SharedVariance.shrBorrow
attribute [docRule "MutBorrow-Exists"] SharedVariance.mutBorrowExists
attribute [docRule "MutBorrow-Strict"] SharedVariance.mutBorrowStrict
attribute [docRule "MutLoan"] SharedVariance.mutLoan
attribute [docRule "SharedLoan"] SharedVariance.shrLoan
attribute [docRule "Adt"] SharedVariance.adt

/-- `exists_shared_covariant(𝒟, T_d, n) ::= ∀ k. sv(𝒟, {T_d.C_n.exists}, E⁺, T_d.C_n.fields[k])`:
    the existential lifetimes of the `n`-th constructor of `T_d` are shared-covariant. -/
@[typst "pexsharedcov" [true, true, true] false]
def TypeDecl.ExistsSharedCovariant (D : DeclCtx) (T_d : TypeDecl) (n : Nat) : Prop :=
  ∀ k (hk : k < (T_d.ctor n).fields.length),
    SharedVariance D (T_d.ctorExists n).toFinset .exLe (T_d.ctor n).fields[k]

end BorrowCheck.BC
