module

public import BorrowCheck.LLBCA.Proofs.Retarget

@[expose] public section

namespace BorrowCheck.LLBCA

/-- One binding retargeted by `Reorg-Subtype`. The subtyping step and the facts about the target
    are stated in `Γ ∪ {hidden(Ω), ∅}`, where the environment subtyping and the simulation
    invariant run; droppability of an anonymous binding stays in `Γ`, as in the invariant. -/
def BindingRetargets (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (source target : Binder × Value) : Prop :=
  source.1 = target.1 ∧
  /- An anonymous binding must stay droppable. The obligation is stated as a
     *transport* rather than as an equation because a retargeting step may
     legitimately change an anonymous binding: the drop of the hidden shared
     loans at `∅` (`Sim/Reorg/EndLifetimes/Cleanup/DropHidden.lean`) reaches every
     binding, anonymous ones included. -/
  (source.1 = .anon →
    Forgettable D Δ (Γ.extend Ω.hidden []) ∅ false source.2 →
    Forgettable D Δ (Γ.extend Ω.hidden []) ∅ false target.2) ∧
  Subtype D Δ (Γ.extend Ω.hidden []) ∅ Ω.loanSet source.2 target.2 ∧
  Value.AllValidLifetimes (Γ.extend Ω.hidden []) target.2 ∧
  Value.WellFormed D Δ (Γ.extend Ω.hidden []) ∅ target.2 ∧
  target.2.MutLoanLinked D Δ (Γ.extend Ω.hidden []) ∧
  target.2.MutBorrowLinked D Δ (Γ.extend Ω.hidden []) Ω ∧
  target.2.SharedBorrowLinked D Δ (Γ.extend Ω.hidden []) Ω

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
      Subtype D Δ (Γ.extend Ω.hidden []) ∅ Λ source.2 target.2 →
      RetargetedBindings D Δ Γ Ω (Λ ∪ target.2.loanSet)
        sourceTail targetTail →
      RetargetedBindings D Δ Γ Ω Λ
        (source :: sourceTail) (target :: targetTail)

end BorrowCheck.LLBCA

end
