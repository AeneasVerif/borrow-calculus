module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

def Env.NoHardShrBorrow
    (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ {π : Path} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value},
    EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
    BC.LftLive Γ α₀

private theorem Env.hardShrBorrow_or_noHard
    {Γ : BC.LftCtx} {Ω : Env} :
    (∃ (π : Path) (ℓ : LoanId) (P : Projs)
      (α₀ : Lifetime) (τ₀ : BC.Value)
      (α : Option Lifetime) (τ : BC.Value),
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) ∧
      ¬ BC.LftLive Γ α₀) ∨
    Ω.NoHardShrBorrow Γ := by
  classical
  by_cases h : ∃ (π : Path) (ℓ : LoanId) (P : Projs)
      (α₀ : Lifetime) (τ₀ : BC.Value)
      (α : Option Lifetime) (τ : BC.Value),
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) ∧
      ¬ BC.LftLive Γ α₀
  · exact Or.inl h
  · apply Or.inr
    intro π ℓ P α₀ τ₀ α τ hread
    by_contra hmem
    exact h ⟨π, ℓ, P, α₀, τ₀, α, τ, hread, hmem⟩

end BorrowCheck.LLBCA

end
