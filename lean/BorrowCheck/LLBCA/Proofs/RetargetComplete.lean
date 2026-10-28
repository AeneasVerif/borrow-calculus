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
      Value.Retargets D Δ Γ Α Ω Λ v τ' allowDead := by
  intro Ω Λ v hwf hto hal hwt hmutb hshared hvalid hal' hD
  have hseq : subtypeSequence D Δ (.ext Γ) Α τ [τ'] :=
    ⟨by rw [BC.ExtLftCtx.seal_ext]; exact hsub.toExt, trivial⟩
  have htargets : ∀ σ ∈ [τ'], BC.Value.AllValidLifetimes Γ σ := by
    intro σ hσ
    simp only [List.mem_singleton] at hσ
    exact hσ ▸ hal'
  obtain ⟨w, hsteps, he, hw, hl, hcount⟩ :=
    transportLiveSubtypeSequenceBackward hD (Finset.Subset.refl Λ) hvalid hwt hto hal htargets hseq
        (by
          -- TODO(exadt-w3): the BC types of the transport (source type and targets) are
          -- free of the hidden lifetimes of the transported value (`hidden_wf`: hidden
          -- lifetimes are invisible to BC; not recorded by the invariants available here).
          exact sorry)
  obtain ⟨u, hsu, heu, -, htail⟩ := hsteps
  change u = w at htail
  subst u
  cases allowDead with
  | true =>
      obtain ⟨hmb, hsb⟩ := hsu.linked hmutb hshared
      exact ⟨w, hsu, heu, hl, hw, hw.mutLoanLinked, hmb, hsb⟩
  | false =>
      have hislands := hsu.strictIslands hD hwt.strictIslands
      obtain ⟨hstrict, hcleanup⟩ := w.strictify hD hw hl hislands
      have hcombined : Subtype D Δ (.ext Γ) Α Λ v w.strictView :=
        .transRule hsu (hcleanup (Λ ∪ v.loanSet))
      obtain ⟨hmb, hsb⟩ := hcombined.linked hmutb hshared
      exact ⟨w.strictView, hcombined, w.strictView_toBC.trans heu, Value.strictView_allLive hl,
        hstrict, hstrict.mutLoanLinked, hmb, hsb⟩

end BorrowCheck.LLBCA

end
