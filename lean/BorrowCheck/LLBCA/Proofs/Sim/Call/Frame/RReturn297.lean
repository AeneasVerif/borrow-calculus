module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarry297
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContextRestoration

/-!
# The return's classes (a) and (a′) from the reach-tracked forms (round m297A)

At the return state `E` (callee context `Γ`, caller context `Γ'`), the subjects of classes (a)
(`Env.RestoreClassA_m209C`) and (a′) (`Env.RestoreClassAH_m287A`) have their initial lifetime
reached from `Γ.frozen \ Γ'.frozen` (`Env.mem_reach_sdiff_m297A`); the reach-tracked forms at
`S = reach_E(Γ.frozen \ Γ'.frozen)`, `H = hidden(E)`, in the caller's context, give:
- class (a): at a non-hidden view the kill-step at `α₀`; at a hidden view the kill-step at the
  view, which is below `α₀` (`viewLe`), hence the one at `α₀` (`Env.estPair_of_killStep_m107B`);
- class (a′): the view is hidden: the kill-step at the view.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/- Round m342B: `Env.restoreClassA_of_rForms_m297A` and `Env.restoreClassAH_of_rForms_m297A` moved
   (same names) to `Call/Frame/ContextRestoration.lean`, where the return
   (`Call.simInvariant_restore_held`) reads them. -/

end BorrowCheck.LLBCA

end
