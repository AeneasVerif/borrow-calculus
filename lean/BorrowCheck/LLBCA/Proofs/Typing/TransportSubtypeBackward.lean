module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.Typing.TransportMeasures

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem transportSubtypeSequenceBackward {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Α : BC.LftSet} {Λ₀ Λ : Finset LoanId} {allowDead : Bool}
    {v : Value} {τ : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hΛ₀ : Λ₀ ⊆ Λ)
    (hΛ : v.loanSet ⊆ Λ)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hto : (v.toBC = τ))
    (hvalid : v.AllValidLifetimes Γ')
    (hallτs : ∀ σ ∈ τs, BC.Value.AllValidLifetimes Γ' σ)
    (hseq : subtypeSequence D Δ Γ Α τ τs) :
    ∃ v', subtypedValSequence D Δ Γ Α Λ₀ v τs v' ∧
      (v'.toBC = (latestFuture τ τs)) ∧
      v'.WellFormed D Δ Γ Α true ∧
      v'.AllValidLifetimes Γ' ∧
      (∀ (Alpha : Finset Lifetime),
        (∀ α ∈ Alpha, BC.LftDead Γ (some α)) →
        v'.hardCount Alpha ≤ v.hardCount Alpha) := by
  /- TODO(pending-reservation-materialization): the independent RL visibility
     flag repairs hiding a dead mutable-loan BC view while retaining the RL.
     The local contract still fails when BC activates a pending RB to a live
     MB view: annotated Subtype preserves the pending RB head.
     This remains an actual ending-input obstruction in the two-flag model.
     Two external RL/RB pairs can each have res=true and vis=true, with an
     exposed Node current holding the other RB. The initial lifetime is dead,
     the future lifetime is live, and each first promise is an exposed Node
     requiring a live MB field. Both currents are well formed, originally
     lifetime-valid and typed at their promises, but neither local sequence
     can materialize its first promised image, at any loan set.
     Full source SimInvariant, BC endability/ending and ReorgInvariant hold.
     Neither pair is locally cyclic and no DirectReorgEnd step applies.
     The new hiding case does not help: the selected currents contain RBs,
     not RLs, and the surrounding loans' current future lifetime remains live.
     Thus deeper pair ordering does not establish the current individual-
     ending strict-progress contract. This does not establish impossibility
     of unrestricted Reorg or program reachability of the example.
     Same-checking-context lifetime validity is available to live retargeting
     callers, but not to these ending callers; replacing Γ by Γ' loses their
     required subtype derivation. No main hypothesis or rule is changed. -/
  sorry

end BorrowCheck.LLBCA

end
