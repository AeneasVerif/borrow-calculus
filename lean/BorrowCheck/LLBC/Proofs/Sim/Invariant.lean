module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.ToLLBC

@[expose] public section

namespace BorrowCheck.LLBC

/-- The initial simulation invariant, with no additional conditions beyond
    LLBCα environment well-formedness and lifetime validity. -/
@[typst "llbcSimInv" [true, true, true, true] false]
abbrev SimInv (D : BC.DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : BC.LftCtx)
    (Ω : LLBCA.Env) : Prop :=
  LLBCA.Env.WellFormedAndLive D Δ Γ Ω

end BorrowCheck.LLBC

end
