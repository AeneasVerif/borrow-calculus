import BorrowCheck.BC.Env

namespace BorrowCheck.BC

/-- Compatibility: checks that two types have the same memory layout, ignoring lifetimes.
    This is a symmetric relation. -/
inductive Compat : Value → Value → Prop where
  /-- Compat-Refl -/
  | refl : ∀ {v : Value}, Compat v v
  /-- Compat-Symm -/
  | symm : ∀ {v₀ v₁ : Value}, Compat v₁ v₀ → Compat v₀ v₁
  /-- Compat-Pair -/
  | pair : ∀ {v₀ v₁ τ₀₁ τ₀₂ τ₁₁ τ₁₂ : Value},
      v₀ = .pair τ₀₁ τ₀₂ →
      v₁ = .pair τ₁₁ τ₁₂ →
      Compat τ₀₁ τ₁₁ →
      Compat τ₀₂ τ₁₂ →
      Compat v₀ v₁
  /-- Compat-MutableBorrow: only checks promise types, NOT current types -/
  | mutBorrow : ∀ {v₀ v₁ : Value} {α β : Lifetime} {τp τp' τc τc' : Value},
      v₀ = .mutBorrow α τp τc →
      v₁ = .mutBorrow β τp' τc' →
      Compat τp τp' →
      Compat v₀ v₁
  /-- Compat-SharedBorrow: only checks promise types, NOT current types -/
  | shrBorrow : ∀ {v₀ v₁ : Value} {α β : Lifetime} {τp τp' τc τc' : Value},
      v₀ = .shrBorrow α τp τc →
      v₁ = .shrBorrow β τp' τc' →
      Compat τp τp' →
      Compat v₀ v₁
  /-- Compat-Box -/
  | box : ∀ {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      Compat τ τ' →
      Compat v₀ v₁
  /-- Compat-MutableLoan: a mutable loan is compatible with its inner type -/
  | mutLoan : ∀ {v₀ v₁ : Value} {α : Lifetime} {τ : Value},
      v₀ = .mutLoan α τ →
      Compat τ v₁ →
      Compat v₀ v₁
  /-- Compat-SharedLoan: a shared loan is compatible with its inner type -/
  | shrLoan : ∀ {v₀ v₁ : Value} {α : Lifetime} {τ : Value},
      v₀ = .shrLoan α τ →
      Compat τ v₁ →
      Compat v₀ v₁
  /-- Compat-Bot: a bottom value is compatible with any type compatible with its inner type -/
  | bot : ∀ {v₀ v₁ τ : Value},
      v₀ = .bot τ →
      Compat τ v₁ →
      Compat v₀ v₁

end BorrowCheck.BC
