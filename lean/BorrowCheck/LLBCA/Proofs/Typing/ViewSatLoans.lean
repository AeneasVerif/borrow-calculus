/-
  BorrowCheck.LLBCA.Proofs.Typing.ViewSatLoans — the views up to saturation hold in a saturated
  context (Lean-only).
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedHiddenConstraints
public import BorrowCheck.LLBCA.Proofs.Typing.ViewSat

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The contents of the shared loans of a saturated environment satisfy the hypothesis of the
    views up to saturation (`SharedSubtypeVT.UpToSat`) in `shared-exists(α₀)` for every `α₀`
    below the loan's lifetime: at a saturated context these views hold in the context itself
    (`SharedSubtypeVT.UpToSat.here`). -/
theorem Env.LoansHiddenSat.satBelow {Γ : LftCtx} {Ω : Env} (h : Env.LoansHiddenSat Γ Ω)
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {ρ_ℓ : Option Lifetime} {v_l : Value}
    {α₀ : Lifetime} (hl : EnvRead Ω π_l (.shrLoan vis ℓ ρ_ℓ v_l))
    (hα : BC.LftLe Γ (some α₀) ρ_ℓ) :
    Value.SatBelow Γ Γ.hidden (.sharedExists (some α₀)) v_l := by
  intro α₀' ρ hm hρ hle lam η P hlam hadt hP _
  have hα₀ : α₀' = α₀ := by
    injection hm with h₁
    injection h₁ with h₂
    exact h₂.symm
  subst hα₀
  obtain ⟨T, n, cons, αs?, τs, vs, ηs, hr, hη⟩ := hadt
  exact h hl (hle.trans hα) hρ lam η _ hlam (.read hr hP) ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩

end BorrowCheck.LLBCA

end
