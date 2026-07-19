import BorrowCheck.BC.Env
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

/-- Compatibility: checks that two types have the same memory layout, ignoring lifetimes.
    This is a symmetric relation. -/
@[rules "Compatibility rules", "Compat"]
inductive Compat : Value → Value → Prop where
  /-- Compat-Refl -/
  | refl : ∀ {τ : Value}, Compat τ τ
  /-- Compat-Symm -/
  | symm : ∀ {τ τ' : Value}, Compat τ' τ → Compat τ τ'
  /-- Compat-Pair -/
  | pair : ∀ {v₀ v₁ τ₁ τ₂ τ'₁ τ'₂ : Value},
      v₀ = .pair τ₁ τ₂ →
      v₁ = .pair τ'₁ τ'₂ →
      Compat τ₁ τ'₁ →
      Compat τ₂ τ'₂ →
      Compat v₀ v₁
  /-- Compat-MutableBorrow: checks current types (NOT promise types) -/
  | mutBorrow : ∀ {v₀ v₁ : Value} {α β : Lifetime} {τ₁ τ'₁ τ₂ τ'₂ : Value},
      v₀ = .mutBorrow α τ₁ τ₂ →
      v₁ = .mutBorrow β τ'₁ τ'₂ →
      Compat τ₂ τ'₂ →
      Compat v₀ v₁
  /-- Compat-MutableSharedBorrow: a mutable borrow is compatible with a shared borrow when
      the mutable borrow's current type is compatible with the shared borrow's type -/
  | mutShrBorrow : ∀ {v₀ v₁ : Value} {α β : Lifetime} {τ₁ τ₂ τ' : Value},
      v₀ = .mutBorrow α τ₁ τ₂ →
      v₁ = .shrBorrow β τ' →
      Compat τ₂ τ' →
      Compat v₀ v₁
  /-- Compat-SharedBorrow -/
  | shrBorrow : ∀ {v₀ v₁ : Value} {α β : Lifetime} {τ τ' : Value},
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
  | mutLoan : ∀ {v₀ τ' : Value} {α : Lifetime} {τ : Value},
      v₀ = .mutLoan α τ →
      Compat τ τ' →
      Compat v₀ τ'
  /-- Compat-SharedLoan: a shared loan is compatible with its inner type -/
  | shrLoan : ∀ {v₀ τ' : Value} {α : Lifetime} {τ : Value},
      v₀ = .shrLoan α τ →
      Compat τ τ' →
      Compat v₀ τ'
  /-- Compat-Bot: a bottom value is compatible with any type compatible with its inner type -/
  | bot : ∀ {v₀ τ' : Value} {τ : Value},
      v₀ = .bot τ →
      Compat τ τ' →
      Compat v₀ τ'

end BorrowCheck.BC
