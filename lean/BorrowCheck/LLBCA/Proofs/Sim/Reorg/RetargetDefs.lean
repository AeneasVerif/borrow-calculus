module

public import BorrowCheck.LLBCA.Proofs.Retarget
public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward

@[expose] public section

namespace BorrowCheck.LLBCA

/-- One binding retargeted by `Reorg-Subtype`. The subtyping step and the facts about the target
    are stated in `Env.hctx Γ Ω`, where the environment subtyping and the simulation
    invariant run, as is droppability of an anonymous binding. The subtyping keeps the contained
    fold anchors. -/
def BindingRetargets (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (source target : Binder × Value) : Prop :=
  source.1 = target.1 ∧
  /- An anonymous binding must stay droppable. The obligation is stated as a
     *transport* rather than as an equation because a retargeting step may
     legitimately change an anonymous binding: the drop of the hidden shared
     loans at `∅` (`Sim/Reorg/EndLifetimes/Cleanup/DropHidden.lean`) reaches every
     binding, anonymous ones included. -/
  (source.1 = .anon →
    Forgettable D Δ (Env.hctx Γ Ω) ∅ false source.2 →
    Forgettable D Δ (Env.hctx Γ Ω) ∅ false target.2) ∧
  Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet source.2 target.2 ∧
  Value.AllValidLifetimes (Env.hctx Γ Ω) target.2 ∧
  Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ target.2 ∧
  target.2.MutLoanLinked D Δ (Env.hctx Γ Ω) ∧
  target.2.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω ∧
  target.2.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω ∧
  /- The subtyping keeps the contained fold anchors: not every subtyping derivation does
     (`Subtype.anchors`), the transport's do (`Value.ACKept`). -/
  source.2.ACKept target.2

inductive RetargetedBindings (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Finset LoanId →
    List (Binder × Value) →
    List (Binder × Value) → Prop where
  | nil {Λ : Finset LoanId} :
      RetargetedBindings D Δ Γ Ω Λ [] []
  /-- One retargeted binding, anonymous or named alike: the loan set threaded
      through the tail accumulates the *target*'s loans, which is what
      `sharedLoanUnique` needs to tell an origin apart from a fresh loan. -/
  | cons {Λ : Finset LoanId}
      {source target : Binder × Value}
      {sourceTail targetTail : List (Binder × Value)} :
      BindingRetargets D Δ Γ Ω source target →
      Subtype D Δ (Env.hctx Γ Ω) ∅ Λ source.2 target.2 →
      RetargetedBindings D Δ Γ Ω (Λ ∪ target.2.loanSet)
        sourceTail targetTail →
      RetargetedBindings D Δ Γ Ω Λ
        (source :: sourceTail) (target :: targetTail)

end BorrowCheck.LLBCA

end
