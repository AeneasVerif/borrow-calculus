module

public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.ToLLBC
public import BorrowCheck.Tactics.TypesClosed

@[expose] public section

namespace BorrowCheck.LLBC

/-- The initial and execution-boundary invariant: compatible weak views and
    structural links, with every cyclic loan inside its matching borrow. -/
abbrev SimInv (D : BC.DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : BC.LftCtx)
    (Ω : LLBCA.Env) : Prop :=
  LLBCA.Env.WeakWellFormed D Δ Γ Ω ∧ Ω.ClosedCycles

/- `types_closed` also reads `Δ.TypesClosed` off a weakly well-formed environment or
   the simulation invariant in the context. -/
macro_rules
  | `(tactic| types_closed) =>
    `(tactic| first
      | exact (BorrowCheck.LLBCA.Env.WeakWellFormed.tyVarsWf (by assumption)).typesClosed
      | exact (BorrowCheck.LLBCA.Env.WeakWellFormed.tyVarsWf
          (And.left (by assumption))).typesClosed)

end BorrowCheck.LLBC

end
