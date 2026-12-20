module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **Reorganization simulates**, with decoupled conservative lifetime contexts and an injective
output namespace interpreting the actual result exactly as the checked result. -/
theorem reorganization_sim {Δ : TyVarCtx} {Γ_bc Γ'_bc Γ_l : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ_l [] Ω)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hfrz : Γ_l.frozen = Γ_bc.frozen)
    (hiso : Env.UpIsolated Γ_bc Γ_l Ω)
    (hvalid_bc : BC.Env.ValidLifetimes Γ_bc Ω.toBC)
    (hbc : BC.Reorg D Δ.toBC Γ_bc Ω.toBC Γ'_bc Ω_r')
    (hD : D.WellFormed) :
    ∃ Γ'_l Ω',
      Reorg D Δ Γ_l Ω Γ'_l Ω' ∧
      Env.SimInvariant D Δ Γ'_l [] Ω' ∧
      BC.LftCtx.ConservativeExt Γ'_bc Γ'_l ∧
      Γ'_l.frozen = Γ'_bc.frozen ∧
      Env.UpIsolated Γ'_bc Γ'_l Ω' ∧
      BC.Env.ValidLifetimes Γ'_bc Ω_r' ∧
      (∃ ν : SymbolicId → SymbolicId, Function.Injective ν ∧
        Ω'.toBCWithSymbolicIds ν = Ω_r') :=
  reorganization_steps_sim hinv hcons hfrz hiso hvalid_bc rfl hbc hD

end BorrowCheck.LLBCA

end
