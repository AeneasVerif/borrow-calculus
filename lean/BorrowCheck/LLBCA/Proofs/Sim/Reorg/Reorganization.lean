module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **Reorganization simulates**, with an injective output namespace
interpreting the actual result exactly as the checked result. -/
theorem reorganization_sim {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Γ' : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : BC.Reorg D Δ.toBC Γ Ω.toBC Γ' Ω_r')
    (hD : D.WellFormed) :
    ∃ (Γ'' : LLBCA.LftCtx) (Ω' : Env), Γ''.toLftCtx = Γ' ∧
      Reorg D Δ Γ Ω Γ'' Ω' ∧
      Env.SimInvariant D Δ Γ'' [] Ω' ∧
      (∃ ν : SymbolId → SymbolId, Function.Injective ν ∧
        Ω'.toBCWithSymbols ν = Ω_r') :=
  reorganization_steps_sim hinv rfl hbc hD

end BorrowCheck.LLBCA

end
