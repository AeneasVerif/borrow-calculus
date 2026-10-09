module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The `endable_dying` premise of `Reorg-EndLifetimes`**, at the entry of the
    lifetime-ending phase (regular case). -/
theorem Env.ReorgInvariant.endableDying {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    Env.EndableDying D Δ (Γ.killSet Alpha) Ω := by
  sorry

end BorrowCheck.LLBCA

end
