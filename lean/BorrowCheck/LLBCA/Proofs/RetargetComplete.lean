/- Completeness of LLBCα value retargeting through exact materialization,
   mode-correct cleanup, and independently proved physical linkage transport. -/
module

public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.LLBCA.Proofs.Retarget
public import BorrowCheck.LLBCA.Proofs.Sim.Core.TypeInversion
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.Typing.Strictify
public import BorrowCheck.LLBCA.Proofs.Typing.LinkedSubtype

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Retargeting preserves the original WF mode and ordinary/shared borrow
    linkage. Exact materialization uses source and target validity in the same
    checking context; it does not depend on generic ending transport. -/
theorem BC.Subtype.retargetValue {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {τ τ' : BC.Value}
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    ∀ {Ω : Env} {Λ : Finset LoanId} {v : Value},
      Env.WellFormedAndLive D Δ Γ Ω →
      (v.toBC = τ) →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ Α v allowDead →
      v.MutBorrowLinked D Δ Γ Ω →
      v.SharedBorrowLinked D Δ Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllValidLifetimes Γ τ' →
      D.WellFormed →
      ∃ target : Value,
        Subtype D Δ (.ext Γ) Α Λ v target ∧
        target.toBC = τ' ∧
        Value.AllValidLifetimes Γ target ∧
        Value.WellFormed D Δ Γ Α target allowDead ∧
        target.MutLoanLinked D Δ Γ ∧
        target.MutBorrowLinked D Δ Γ Ω ∧
        target.SharedBorrowLinked D Δ Γ Ω ∧
        Value.CyclicContentsKept D Δ Γ v target := by
  intro Ω Λ v hwf hto hal hwt hmutb hshared hvalid hal' hD
  have hseq : subtypeSequence D Δ (.ext Γ) Α τ [τ'] :=
    ⟨by rw [BC.ExtLftCtx.seal_ext]; exact hsub.toExt, trivial⟩
  have htargets : ∀ σ ∈ [τ'], BC.Value.AllValidLifetimes Γ σ := by
    intro σ hσ
    simp only [List.mem_singleton] at hσ
    exact hσ ▸ hal'
  have hhidden : (∀ σ ∈ τ :: [τ'], Disjoint σ.lifetimes v.hiddenAdt) ∧ v.HiddenDistinct := by
    -- TODO(exadt-w3): the BC types of the transport (source type and targets) are free of
    -- the hidden lifetimes of the transported value, whose hidden lists are pairwise
    -- distinct (`hidden_wf`: hidden lifetimes are invisible to BC; not recorded by the
    -- invariants available here).
    exact sorry
  obtain ⟨w, hsteps, he, hw, hl, hcount⟩ :=
    transportLiveSubtypeSequenceBackward hD (Finset.Subset.refl Λ) hvalid hwt hto hal htargets hseq
      hhidden.1 hhidden.2
  obtain ⟨u, hsu, heu, -, htail⟩ := hsteps
  change u = w at htail
  subst u
  have hkeep : Value.CyclicContentsKept D Δ Γ v w := by
    -- TODO(exadt-w3): the transported value keeps the retained values of the cyclic families
    -- (`Value.CyclicContentsKept v w`): `transportLiveSubtypeSequenceBackward` (via
    -- `transportSubtypeBackwardCoreH`) mirrors Subtype-CyclicMutableBorrow /
    -- -CyclicReservedLoan in place with an identity content step; it should record it.
    exact sorry
  cases allowDead with
  | true =>
      obtain ⟨hmb, hsb⟩ := hsu.linked hmutb hshared
      exact ⟨w, hsu, heu, hl, hw, hw.mutLoanLinked, hmb, hsb, hkeep⟩
  | false =>
      have hislands := hsu.strictIslands hD hwt.strictIslands
      obtain ⟨hstrict, hcleanup⟩ := w.strictify hD hw hl hislands
      have hcombined : Subtype D Δ (.ext Γ) Α Λ v w.strictView :=
        .transRule hsu (hcleanup (Λ ∪ v.loanSet))
      obtain ⟨hmb, hsb⟩ := hcombined.linked hmutb hshared
      exact ⟨w.strictView, hcombined, w.strictView_toBC.trans heu, Value.strictView_allLive hl,
        hstrict, hstrict.mutLoanLinked, hmb, hsb, by
          -- TODO(exadt-w3): `Value.strictView` leaves the cyclic values (and their retained
          -- values) unchanged and only erases hidden shared loans of `∅` above them, so every
          -- cyclic mutable borrow / cyclic reserved loan read in `w.strictView` is read in `w`
          -- (a `Read` reflection for `strictView`, as `Read.dropDeadHidden_reflect`); compose
          -- with `hkeep`.
          exact sorry⟩

end BorrowCheck.LLBCA

end
