module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableNative

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Forgettable.inside_empty {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable₀ D Δ (.ext Γ) Α inside v) :
    Forgettable₀ D Δ (.ext Γ) ∅ true v :=
  h.inside_true_empty

end BorrowCheck.LLBCA

end
