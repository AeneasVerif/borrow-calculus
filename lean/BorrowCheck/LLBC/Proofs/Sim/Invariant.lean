module

public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.ToLLBC

@[expose] public section

namespace BorrowCheck.LLBC

/-- The initial and execution-boundary invariant: compatible weak views and
    structural links, with every cyclic loan inside its matching borrow. -/
abbrev SimInv (D : BC.DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : BC.LftCtx)
    (Ω : LLBCA.Env) : Prop :=
  LLBCA.Env.WeakWellFormed D Δ Γ Ω ∧ Ω.ClosedCycles

end BorrowCheck.LLBC

end
