module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXRename

/-!
# The exposure pull-back across a lifetime substitution, closed (round m258B)

`Env.ExposedSubstBack_m258B` (`Reorg/Substitution.lean`) is the hypothesis the substitution steps
(`Env.SimInvariant.substLifetimes*`, `reveal_normalize`) take to carry the stored conjunct
`outer_unexposed` (`Env.MembersUnexposed_m210C.substLifetimes_m258B`); the node-wise map kit that
proves it sits above `Substitution.lean`. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The exposure pulls back across every lifetime substitution
    (`Value.ExposedMB.of_substLifetimes_m23`). -/
theorem Env.exposedSubstBack_m258B {D : BC.DeclCtx} : Env.ExposedSubstBack_m258B D :=
  fun σ _ _ h => Value.ExposedMB.of_substLifetimes_m23 σ h

end BorrowCheck.LLBCA

end
