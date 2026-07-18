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
  | pair : ∀ {v₀ v₁ τ₁ τ₂ τ₁' τ₂' : Value},
      v₀ = .pair τ₁ τ₂ →
      v₁ = .pair τ₁' τ₂' →
      Compat τ₁ τ₁' →
      Compat τ₂ τ₂' →
      Compat v₀ v₁
  /-- Compat-MutableBorrow: checks current types (NOT promise types) -/
  | mutBorrow : ∀ {v₀ v₁ : Value} {α β : Lifetime} {τ_p τ_p' τ_cur τ_cur' : Value},
      v₀ = .mutBorrow α τ_p τ_cur →
      v₁ = .mutBorrow β τ_p' τ_cur' →
      Compat τ_cur τ_cur' →
      Compat v₀ v₁
  /-- Compat-MutableSharedBorrow: a mutable borrow is compatible with a shared borrow when
      the mutable borrow's current type is compatible with the shared borrow's type -/
  | mutShrBorrow : ∀ {v₀ v₁ : Value} {α β : Lifetime} {τ_p τ_cur τ' : Value},
      v₀ = .mutBorrow α τ_p τ_cur →
      v₁ = .shrBorrow β τ' →
      Compat τ_cur τ' →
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
