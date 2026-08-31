module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

def Env.NoHardShrBorrow
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {π : Path} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value},
    EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
    α₀ ∉ Alpha

private theorem Env.hardShrBorrow_or_noHard
    {Alpha : Finset Lifetime} {Ω : Env} :
    (∃ (π : Path) (ℓ : LoanId) (P : Projs)
      (α₀ : Lifetime) (τ₀ : BC.Value)
      (α : Option Lifetime) (τ : BC.Value),
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) ∧
      α₀ ∈ Alpha) ∨
    Ω.NoHardShrBorrow Alpha := by
  classical
  by_cases h : ∃ (π : Path) (ℓ : LoanId) (P : Projs)
      (α₀ : Lifetime) (τ₀ : BC.Value)
      (α : Option Lifetime) (τ : BC.Value),
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) ∧
      α₀ ∈ Alpha
  · exact Or.inl h
  · apply Or.inr
    intro π ℓ P α₀ τ₀ α τ hread hmem
    exact h ⟨π, ℓ, P, α₀, τ₀, α, τ, hread, hmem⟩

end BorrowCheck.LLBCA

end
