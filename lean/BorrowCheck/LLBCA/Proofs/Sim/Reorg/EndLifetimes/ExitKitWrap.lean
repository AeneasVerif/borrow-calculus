module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitPhase

/-!
# The End-exit kit across the terminal WRAP of a live step (KI-d)

The terminal WRAP (`Env.ExitWrapStep`) writes `⊥(some c)` over a forgettable, well-formed `c` at
a named binding (`Env.ExitWrapStep.facts`). The kit is kept as by a step of the post-phase wrap
walk (`Env.ExitKitRest.botWrite`). Proof-side.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The terminal WRAP keeps the End-exit kit** (`Env.ExitKitRest.botWrite`). -/
theorem Env.ExitKit.exitWrapStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitKit D Δ Γ Ω) (hs : Env.ExitWrapStep D Δ Γ Ω Ω') : Env.ExitKit D Δ Γ Ω' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, π, -, -, c, τ_b, -, -, hr, hw, -, -, -, -⟩ :=
    hs.facts hinv hpre
  have hrest : Env.ExitKitRest D Δ Γ Ω := ⟨h.pmbAnchorsHidden, h.phiFoldExists⟩
  exact (hrest.botWrite hr hw).toExitKit

end BorrowCheck.LLBCA

end
