module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **Reorganization simulates**, with an injective output namespace
interpreting the actual result exactly as the checked result, and an LLBC^α
lifetime context whose BC view is the checked one. -/
theorem reorganization_sim {Δ : TyVarCtx} {Γ : LftCtx} {Γ'_bc : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : BC.Reorg D Δ.toBC Γ.toBC Ω.toBC Γ'_bc Ω_r')
    (hD : D.WellFormed) :
    ∃ Γ' Ω',
      Γ'.toBC = Γ'_bc ∧
      Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      (∃ ν : SymbolId → SymbolId, Function.Injective ν ∧
        Ω'.toBCWithSymbols ν = Ω_r') :=
  reorganization_steps_sim hinv rfl hbc hD

end BorrowCheck.LLBCA

end
