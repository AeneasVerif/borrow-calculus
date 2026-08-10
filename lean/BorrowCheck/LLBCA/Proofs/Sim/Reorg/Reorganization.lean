import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

namespace BorrowCheck.LLBCA

theorem reorganization_sim {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Δ Γ [] Ω)
    (hbc : BC.Reorg Δ.toBC Γ Ω.toBC Γ' Ω_r') :
    ∃ Ω',
      Reorg Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant Δ Γ' [] Ω' ∧
      Ω'.toBC = Ω_r' :=
  reorganization_steps_sim hinv rfl hbc

end BorrowCheck.LLBCA
