import BorrowCheck.BC.Declarations
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

/-- Compatibility: checks that two types have the same memory layout, ignoring lifetimes.
    This is a symmetric relation. -/
@[rules "Compatibility rules", "Compat", typst "jcompat" [true, true, true]]
inductive Compat : DeclCtx → Value → Value → Prop where
  /-- Compat-Refl -/
  | refl : ∀ {D : DeclCtx} {τ : Value}, Compat D τ τ
  /-- Compat-Var -/
  | var : ∀ {D : DeclCtx} {v₀ v₁ : Value} {name : String},
      v₀ = .var name →
      v₁ = .var name →
      Compat D v₀ v₁
  /-- Compat-Symm -/
  | symm : ∀ {D : DeclCtx} {τ τ' : Value}, Compat D τ' τ → Compat D τ τ'
  /-- Compat-Tuple -/
  | tuple : ∀ {D : DeclCtx} {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        Compat D τs[i] τs'[i]) →
      Compat D v₀ v₁
  /-- Compat-MutableBorrow -/
  | mutBorrow : ∀ {D : DeclCtx} {v₀ v₁ : Value} {α β : Option Lifetime}
      {τ₁ τ'₁ τ₂ τ'₂ : Value},
      v₀ = .mutBorrow α τ₁ τ₂ →
      v₁ = .mutBorrow β τ'₁ τ'₂ →
      Compat D τ₁ τ'₁ →
      Compat D τ₂ τ'₂ →
      Compat D v₀ v₁
  /-- Compat-SharedBorrow -/
  | shrBorrow : ∀ {D : DeclCtx} {v₀ v₁ : Value} {α β : Option Lifetime}
      {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      Compat D τ τ' →
      Compat D v₀ v₁
  /-- Compat-Box -/
  | box : ∀ {D : DeclCtx} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      Compat D τ τ' →
      Compat D v₀ v₁
  /-- Compat-MutableLoan: a mutable loan is compatible with its inner type -/
  | mutLoan : ∀ {D : DeclCtx} {v₀ τ' : Value} {α : Option Lifetime} {τ : Value},
      v₀ = .mutLoan α τ →
      Compat D τ τ' →
      Compat D v₀ τ'
  /-- Compat-SharedLoan: a shared loan is compatible with its inner type -/
  | shrLoan : ∀ {D : DeclCtx} {v₀ τ' : Value} {α : Option Lifetime} {τ : Value},
      v₀ = .shrLoan α τ →
      Compat D τ τ' →
      Compat D v₀ τ'
  /-- Compat-Adt -/
  | adt : ∀ {D : DeclCtx} {v₀ v₁ : Value} {T : String}
      {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      v₀ = .adt T αs τs →
      v₁ = .adt T αs' τs' →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      Compat D v₀ v₁
  /-- Compat-Cons: two constructor applications of the same ADT are compatible, even for
      different constructors, which may carry different numbers of fields: a tagged union
      has a single memory layout, shared by all its variants. This is forced by
      `Compat-Cons-Adt`, which makes every constructor application compatible with the
      folded ADT, together with `Compat-Symm` and transitivity.

      Like `Compat-Adt`, the rule constrains only the type arguments and does not consult
      `D`: whether the fields match the types declared for the constructor is a
      well-formedness question, checked by `Value.WellFormed`. -/
  | cons : ∀ {D : DeclCtx} {v₀ v₁ : Value} {T : String} {n m : Nat}
      {αs αs' : List (Option Lifetime)} {τs τs' υs υs' : List Value},
      v₀ = .cons T n αs τs υs →
      v₁ = .cons T m αs' τs' υs' →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      Compat D v₀ v₁
  /-- Compat-Cons-Adt: a constructor application is compatible with the folded ADT -/
  | consAdt : ∀ {D : DeclCtx} {v₀ v₁ : Value} {T : String} {n : Nat}
      {αs αs' : List (Option Lifetime)} {τs τs' υs : List Value},
      v₀ = .cons T n αs τs υs →
      v₁ = .adt T αs' τs' →
      (hlen : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) →
      Compat D v₀ v₁
  /-- Compat-Bot: a bottom value is compatible with any type compatible with its inner type -/
  | bot : ∀ {D : DeclCtx} {v₀ τ' : Value} {τ : Value},
      v₀ = .bot τ →
      Compat D τ τ' →
      Compat D v₀ τ'

/-! ### DocGen annotations -/
attribute [docRule "Refl"] Compat.refl
attribute [docRule "Var"] Compat.var
attribute [docRule "Symm"] Compat.symm
attribute [docRule "Tuple"] Compat.tuple
attribute [docRule "MutableBorrow"] Compat.mutBorrow
attribute [docRule "SharedBorrow"] Compat.shrBorrow
attribute [docRule "Box"] Compat.box
attribute [docRule "MutableLoan"] Compat.mutLoan
attribute [docRule "SharedLoan"] Compat.shrLoan
attribute [docRule "Adt"] Compat.adt
attribute [docRule "Cons"] Compat.cons
attribute [docRule "Cons-Adt"] Compat.consAdt
attribute [docRule "Bot"] Compat.bot

end BorrowCheck.BC
