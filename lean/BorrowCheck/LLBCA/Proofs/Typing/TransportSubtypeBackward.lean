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
  /- TODO(pending-reservation-materialization): the unchanged local contract
     is false before physical reservation activation. In the empty checking
     context, the well-formed value
       RL false 0 a none (tuple []) (tuple []) a a (tuple []) []
     has BC image ML (some a) (tuple []), which BC can drop to tuple [].
     Its real lifetimes remain valid in the original context containing a.
     No local annotated Subtype at any loan set can produce that tuple image:
     a pending reserved head survives every available subtype rule.
     This also occurs in a fully initialized ending environment: an ordinary
     MB holds the pending RL, its paired ML expects tuple [], and the RL's
     RB is present. That MB can be the only hard ordinary borrow, so the
     existing hard-MB-first selector supplies no normalized-current witness.
     Nested reserved activation has the same issue: activating the outer
     pair itself asks this helper to materialize the inner pending current.
     Activating the inner pair first produces an ordinary ML, which can be
     hidden and materialized with the existing rules, preserving the full
     reorganization invariant and decreasing hardCount. A general repair
     must construct and thread that paired normalization, rather than assume
     local visibility or shared-view preparation already performs it.
     Same-checking-context lifetime validity is available to live retargeting
     callers, but not to these ending callers; replacing Γ by Γ' loses their
     required subtype derivation. No main hypothesis or rule is changed. -/
  sorry

end BorrowCheck.LLBCA

end
