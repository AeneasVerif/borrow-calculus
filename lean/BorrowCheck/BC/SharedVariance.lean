/-
  BorrowCheck.BC.SharedVariance — Shared-covariant existential lifetimes

  See `doc/BC/15-adt.typ`, § Shared-covariant existential lifetimes, for the canonical
  definitions: the mode states, the shared variance judgement `sv(𝒟, Α, m, τ)` and the
  predicate `exists_shared_covariant(𝒟, T_d, n)`, required of every constructor
  by the well-formedness of type declarations (`TypeDecl.WfSharedCovariant`).
-/
module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- The mode states `m ∈ {E⁺, E, S}` of the shared variance judgement, which abstract the
    mode: `E⁺` stands for `shared-exists(μ)` with `μ ≤ ρ^?`, `E` for `shared-exists(μ)` for
    an unknown `μ`, and `S` for `shared-strict`. -/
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

/-- `α^? ∈ Α`: the optional lifetime `α^?` belongs to the set of lifetimes `Α` (`∅` never
    does). -/
@[typst "plftoptin" [true, true] false]
def LftOptIn (α : Option Lifetime) (Α : Finset Lifetime) : Prop :=
  ∃ a, α = some a ∧ a ∈ Α

/-- `α^? ∉ Α`: the optional lifetime `α^?` does not belong to the set of lifetimes `Α`
    (`∅` never does). -/
@[typst "plftoptnotin" [true, true] false]
def LftOptNotIn (α : Option Lifetime) (Α : Finset Lifetime) : Prop :=
  ∀ a, α = some a → a ∉ Α

open Classical in
/-- The shared variance judgement `sv(𝒟, Α, m, τ)`: the lifetimes `Α` are used
    shared-covariantly in the declared field type `τ`, in the mode state `m`.

    The premise `∀ j. if c_j then sv(𝒟, Α, S, τ_j) else Α ∩ lifetimes(τ_j) = ∅` of
    SharedVariance-Adt is stated as the two premises `∀ j. c_j → sv(𝒟, Α, S, τ_j)` and
    `∀ j. ¬ c_j → Α ∩ lifetimes(τ_j) = ∅`: Lean rejects the occurrence of the judgement
    being defined under an `if` (and under a conjunction), and the `if` cannot be split
    into one constructor per branch since it is under the quantifier `∀ j`. -/
@[rules "Shared variance rules", "SharedVariance",
  typst "psv" [true, true, true, true]]
inductive SharedVariance (D : DeclCtx) (Α : Finset Lifetime) : SvState → Value → Prop where
  /-- SharedVariance-Free -/
  | free : ∀ {m : SvState} {τ : Value},
      Α ∩ τ.allLifetimes = ∅ →
      SharedVariance D Α m τ
  /-- SharedVariance-Literal -/
  | lit : ∀ {m : SvState} {τ : Value} {τ_lit : Literal.Ty},
      τ = .lit τ_lit →
      SharedVariance D Α m τ
  /-- SharedVariance-Var -/
  | var : ∀ {m : SvState} {τ : Value} {a : String},
      τ = .var a →
      SharedVariance D Α m τ
  /-- SharedVariance-Tuple -/
  | tuple : ∀ {m : SvState} {τ : Value} {τs : List Value},
      τ = .tuple τs →
      (∀ i (hi : i < τs.length), SharedVariance D Α m τs[i]) →
      SharedVariance D Α m τ
  /-- SharedVariance-Box -/
  | box : ∀ {m : SvState} {v τ : Value},
      v = .box τ →
      SharedVariance D Α m τ →
      SharedVariance D Α m v
  /-- SharedVariance-Bot -/
  | bot : ∀ {m : SvState} {v τ : Value},
      v = .bot τ →
      SharedVariance D Α m v
  /-- SharedVariance-Cons -/
  | cons : ∀ {m : SvState} {τ : Value} {U : String} {n : Nat} {τs υs : List Value},
      τ = .cons U n τs υs →
      (∀ k (hk : k < υs.length), SharedVariance D Α m υs[k]) →
      SharedVariance D Α m τ
  /-- SharedVariance-SharedBorrow -/
  | shrBorrow : ∀ {m : SvState} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrBorrow α τ →
      SharedVariance D Α (if LftOptIn α Α then .exLe else .ex) τ →
      SharedVariance D Α m v
  /-- SharedVariance-MutBorrow-Exists -/
  | mutBorrowExists : ∀ {m : SvState} {τ : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      m ∈ ({.exLe, .ex} : Set SvState) →
      SharedVariance D Α (if m = .exLe ∧ LftOptIn α Α then .exLe else .strict) τ_c →
      SharedVariance D Α m τ
  /-- SharedVariance-MutBorrow-Strict -/
  | mutBorrowStrict : ∀ {m : SvState} {τ : Value} {α : Option Lifetime} {τ_p τ_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      m = .strict →
      Α ∩ τ_p.allLifetimes = ∅ →
      SharedVariance D Α .strict τ_c →
      SharedVariance D Α m τ
  /-- SharedVariance-SharedLoan -/
  | shrLoan : ∀ {m : SvState} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .shrLoan α τ →
      SharedVariance D Α m τ →
      SharedVariance D Α m v
  /-- SharedVariance-MutLoan -/
  | mutLoan : ∀ {m : SvState} {v : Value} {α : Option Lifetime} {τ : Value},
      v = .mutLoan α τ →
      m = .exLe ∨ LftOptNotIn α Α →
      SharedVariance D Α .strict τ →
      SharedVariance D Α m v
  /-- SharedVariance-ReservedBorrow -/
  | resBorrow : ∀ {m : SvState} {τ : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      τ = .resBorrow α τ_p β τ_f →
      LftOptNotIn α Α →
      SharedVariance D Α .strict τ_p →
      Α ∩ τ_f.allLifetimes = ∅ →
      SharedVariance D Α m τ
  /-- SharedVariance-ReservedBorrow-Exists -/
  | resBorrowExists : ∀ {m : SvState} {τ : Value} {α β : Option Lifetime} {τ_p τ_f : Value},
      τ = .resBorrow α τ_p β τ_f →
      m = .exLe →
      LftOptIn α Α →
      SharedVariance D Α m τ
  /-- SharedVariance-ReservedLoan -/
  | resLoan : ∀ {m : SvState} {τ : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      τ = .resLoan α τ_p τ_c β τ_f →
      LftOptNotIn β Α →
      SharedVariance D Α .strict τ_c →
      SharedVariance D Α .strict τ_f →
      SharedVariance D Α m τ
  /-- SharedVariance-ReservedLoan-Exists -/
  | resLoanExists : ∀ {m : SvState} {τ : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value},
      τ = .resLoan α τ_p τ_c β τ_f →
      m = .exLe →
      LftOptIn β Α →
      SharedVariance D Α (if LftOptIn α Α then .exLe else .strict) τ_c →
      SharedVariance D Α .strict τ_f →
      SharedVariance D Α m τ
  /-- SharedVariance-Adt -/
  | adt : ∀ {m : SvState} {τ : Value} {U : String} {U_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value},
      τ = .adt U (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl U U_d →
      U_d.lifetimes.length = αs.length →
      U_d.typeVars.length = τs.length →
      (∀ i (hi : i < αs.length), LftOptNotIn αs[i] Α) →
      (∀ j (hj : j < τs.length),
        U_d.tyVarVariance j = .covariant ∧ ¬ U_d.callable[j]? = some true →
          SharedVariance D Α .strict τs[j]) →
      (∀ j (hj : j < τs.length),
        ¬ (U_d.tyVarVariance j = .covariant ∧ ¬ U_d.callable[j]? = some true) →
          Α ∩ τs[j].allLifetimes = ∅) →
      SharedVariance D Α m τ
  /-- SharedVariance-FnPtr -/
  | fnPtr : ∀ {m : SvState} {v : Value} {n : Nat} {C : List LftVarConstraint}
      {τs : List Value} {τ : Value},
      v = .fnPtr n C τs τ →
      Α ∩ (Value.fnPtr n C τs τ).allLifetimes = ∅ →
      SharedVariance D Α m v

attribute [docRule "Free"] SharedVariance.free
attribute [docRule "Literal"] SharedVariance.lit
attribute [docRule "Var"] SharedVariance.var
attribute [docRule "Tuple"] SharedVariance.tuple
attribute [docRule "Box"] SharedVariance.box
attribute [docRule "Bot"] SharedVariance.bot
attribute [docRule "Cons"] SharedVariance.cons
attribute [docRule "SharedBorrow"] SharedVariance.shrBorrow
attribute [docRule "MutBorrow-Exists"] SharedVariance.mutBorrowExists
attribute [docRule "MutBorrow-Strict"] SharedVariance.mutBorrowStrict
attribute [docRule "SharedLoan"] SharedVariance.shrLoan
attribute [docRule "MutLoan"] SharedVariance.mutLoan
attribute [docRule "ReservedBorrow"] SharedVariance.resBorrow
attribute [docRule "ReservedBorrow-Exists"] SharedVariance.resBorrowExists
attribute [docRule "ReservedLoan"] SharedVariance.resLoan
attribute [docRule "ReservedLoan-Exists"] SharedVariance.resLoanExists
attribute [docRule "Adt"] SharedVariance.adt
attribute [docRule "FnPtr"] SharedVariance.fnPtr

/-- `exists_shared_covariant(𝒟, T_d, n) ::= ∀ k. sv(𝒟, {T_d.C_n.exists}, E⁺, T_d.C_n.fields[k])`:
    the existential lifetimes of the `n`-th constructor of `T_d` are shared-covariant. -/
@[typst "pexsharedcov" [true, true, true] false]
def TypeDecl.ExistsSharedCovariant (D : DeclCtx) (T_d : TypeDecl) (n : Nat) : Prop :=
  ∀ k (hk : k < (T_d.ctor n).fields.length),
    SharedVariance D (T_d.ctorExists n).toFinset .exLe (T_d.ctor n).fields[k]

end BorrowCheck.BC
