module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkCovCarry463
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.TrigCov466

/-!
# The trigger cover across every ordered walk step (round m466B; round m471B)

`reports/bc3-wB-m466.md`, `reports/bc3-wB-m471.md`. Round m471B: an ordered step
(`Env.OrdStep_m466B`) is a walk step keeping the trigger cover, so the carry along ordered steps is
the definition. The per-kind carry (round m466B's anchor and AWc lemmas, with the crossing of a
failing subject excluded by the step) is restated upstream of the dispatcher in
`Cleanup/TrigCovKit471.lean` (`Env.TrigCov_m466B.memberBack_m471B` and the per-kind
`Env.MemberBack_m471B` lemmas), where the dispatcher proves every step it takes ordered.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The trigger cover is kept by every ORDERED post-phase walk step** (round m466B; round m471B:
    by definition of an ordered step). -/
theorem Env.TrigCov_m466B.ordStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
    (h : Env.TrigCov_m466B D Δ Γ Ω) (hs : Env.OrdStep_m466B D Δ Γ Tr Ω Ω') :
    Env.TrigCov_m466B D Δ Γ Ω' :=
  hs.2 h

end BorrowCheck.LLBCA

end
