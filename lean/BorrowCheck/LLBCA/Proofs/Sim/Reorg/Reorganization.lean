module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **Reorganization simulates**, with an injective output namespace
interpreting the actual result exactly as the checked result. -/
theorem reorganization_sim {Δ : TyVarCtx} {Γ : LftCtx} {Γ'_r : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hseal : Γ.sealed = false)
    (hbc : BC.Reorg D Δ.toBC Γ.toBC Ω.toBC Γ'_r Ω_r')
    (hD : D.WellFormed) :
    ∃ (Γ' : LftCtx) (Ω' : Env),
      Γ'.toBC = Γ'_r ∧ Γ'.sealed = false ∧
      Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      (∃ ν : SymbolId → SymbolId, Function.Injective ν ∧
        Ω'.toBCWithSymbols ν = Ω_r') :=
  reorganization_steps_sim hinv hseal rfl hbc hD

end BorrowCheck.LLBCA

end
