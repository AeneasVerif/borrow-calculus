import BorrowCheck.BC.TypeVariable
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

/-- Compatibility: checks that two types have the same memory layout, ignoring lifetimes.
    This is a symmetric relation. -/
@[rules "Compatibility rules", "Compat", typst "jcompat" [true, true]]
inductive Compat : Value → Value → Prop where
  /-- Compat-Refl -/
  | refl : ∀ {τ : Value}, Compat τ τ
  /-- Compat-Var -/
  | var : ∀ {v₀ v₁ : Value} {name : String},
      v₀ = .var name →
      v₁ = .var name →
      Compat v₀ v₁
  /-- Compat-Symm -/
  | symm : ∀ {τ τ' : Value}, Compat τ' τ → Compat τ τ'
  /-- Compat-Tuple -/
  | tuple : ∀ {v₀ v₁ : Value} {τs τs' : List Value},
      v₀ = .tuple τs →
      v₁ = .tuple τs' →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length),
        Compat τs[i] τs'[i]) →
      Compat v₀ v₁
  /-- Compat-MutableBorrow -/
  | mutBorrow : ∀ {v₀ v₁ : Value} {α β : Option Lifetime}
      {τ₁ τ'₁ τ₂ τ'₂ : Value},
      v₀ = .mutBorrow α τ₁ τ₂ →
      v₁ = .mutBorrow β τ'₁ τ'₂ →
      Compat τ₁ τ'₁ →
      Compat τ₂ τ'₂ →
      Compat v₀ v₁
  /-- Compat-SharedBorrow -/
  | shrBorrow : ∀ {v₀ v₁ : Value} {α β : Option Lifetime}
      {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      Compat τ τ' →
      Compat v₀ v₁
  /-- Compat-Box -/
  | box : ∀ {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      Compat τ τ' →
      Compat v₀ v₁
  /-- Compat-MutableLoan: a mutable loan is compatible with its inner type -/
  | mutLoan : ∀ {v₀ τ' : Value} {α : Option Lifetime} {τ : Value},
      v₀ = .mutLoan α τ →
      Compat τ τ' →
      Compat v₀ τ'
  /-- Compat-SharedLoan: a shared loan is compatible with its inner type -/
  | shrLoan : ∀ {v₀ τ' : Value} {α : Option Lifetime} {τ : Value},
      v₀ = .shrLoan α τ →
      Compat τ τ' →
      Compat v₀ τ'
  /-- Compat-Bot: a bottom value is compatible with any type compatible with its inner type -/
  | bot : ∀ {v₀ τ' : Value} {τ : Value},
      v₀ = .bot τ →
      Compat τ τ' →
      Compat v₀ τ'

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
attribute [docRule "Bot"] Compat.bot

end BorrowCheck.BC
