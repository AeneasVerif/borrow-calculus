import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

namespace BorrowCheck.LLBCA

variable {Ξ : TyVarCtx}

theorem reorganization_sim {Γ Γ' : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant Ξ Γ [] Ω)
    (hbc : BC.Reorg Ξ.toBC Γ Ω.toBC Γ' Ω_r') :
    ∃ Ω',
      Reorg Ξ Γ Ω Γ' Ω' ∧
      Env.SimInvariant Ξ Γ' [] Ω' ∧
      Ω'.toBC = Ω_r' :=
  reorganization_steps_sim hinv rfl hbc

end BorrowCheck.LLBCA
