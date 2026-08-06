import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

namespace BorrowCheck.LLBCA

theorem reorganization_sim {Γ Γ' : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hbc : BC.Reorg Γ Ω.toBC Γ' Ω_r') :
    ∃ Ω',
      Reorg Γ Ω Γ' Ω' ∧
      Env.SimInvariant Γ' [] Ω' ∧
      Ω'.toBC = Ω_r' :=
  reorganization_steps_sim hinv rfl hbc

end BorrowCheck.LLBCA
