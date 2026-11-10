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
public import BorrowCheck.LLBCA.Proofs.Typing.ResKept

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
      (v.toBC = τ) →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ Α v allowDead →
      v.MutBorrowLinked D Δ Γ Ω →
      v.SharedBorrowLinked D Δ Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllValidLifetimes Γ τ' →
      D.WellFormed → v.HiddenLive Γ → v.AnchorsDead Γ →
      Value.Retargets D Δ Γ Α Ω Λ v τ' allowDead := by
  intro Ω Λ v hto hal hwt hmutb hshared hvalid hal' hD hHL hAD
  have hseq : subtypeSequence D Δ Γ Α τ [τ'] := ⟨hsub, trivial⟩
  have htargets : ∀ σ ∈ [τ'], BC.Value.AllValidLifetimes Γ σ := by
    intro σ hσ
    simp only [List.mem_singleton] at hσ
    exact hσ ▸ hal'
  obtain ⟨w, hsteps, he, hw, hl, hcount⟩ :=
    transportLiveSubtypeSequenceBackward hD (Finset.Subset.refl Λ) hvalid hwt hto hal htargets hseq
      hHL hAD
  obtain ⟨u, hsu, heu, -, htail⟩ := hsteps
  change u = w at htail
  subst u
  cases allowDead with
  | true =>
      obtain ⟨hmb, hsb⟩ := hsu.linked hmutb hshared
      exact ⟨w, hsu, heu, hl, hw, hw.mutLoanLinked, hmb, hsb⟩
  | false =>
      have hislands := hsu.strictIslands hwt.strictIslands
      obtain ⟨hstrict, hcleanup⟩ := w.strictify hD hw hl hislands
      have hcombined : Subtype D Δ Γ Α Λ v w.strictView :=
        .transRule hsu (hcleanup (Λ ∪ v.loanSet))
      obtain ⟨hmb, hsb⟩ := hcombined.linked hmutb hshared
      exact ⟨w.strictView, hcombined, w.strictView_toBC.trans heu, Value.strictView_allLive hl,
        hstrict, hstrict.mutLoanLinked, hmb, hsb⟩

/-- `BC.Subtype.retargetValue`, with the unreserved reserved loans of the source kept in the
    target (`Value.ResKept`): the transport never reserves again an unreserved loan, and the
    strict view keeps them; with the contained fold anchors kept (`Value.ACKept`); and with the
    fields of the folded values hiding a lifetime kept, up to their strict view
    (`Value.FoldFieldsKept`, `reports/bc3-hcs-design-v17.md` R19.1). -/
theorem BC.Subtype.retargetValueResFfk {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {τ τ' : BC.Value}
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    ∀ {Ω : Env} {Λ : Finset LoanId} {v : Value},
      (v.toBC = τ) →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ Α v allowDead →
      v.MutBorrowLinked D Δ Γ Ω →
      v.SharedBorrowLinked D Δ Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllValidLifetimes Γ τ' →
      D.WellFormed → v.HiddenLive Γ → v.AnchorsDead Γ →
      ∃ target : Value,
        Subtype D Δ Γ Α Λ v target ∧
        target.toBC = τ' ∧
        Value.AllValidLifetimes Γ target ∧
        Value.WellFormed D Δ Γ Α target allowDead ∧
        target.MutLoanLinked D Δ Γ ∧
        target.MutBorrowLinked D Δ Γ Ω ∧
        target.SharedBorrowLinked D Δ Γ Ω ∧
        v.ResKept target ∧ v.ACKept target ∧ v.FoldFieldsKept target := by
  intro Ω Λ v hto hal hwt hmutb hshared hvalid hal' hD hHL hAD
  have hseq : subtypeSequence D Δ Γ Α τ [τ'] := ⟨hsub, trivial⟩
  have htargets : ∀ σ ∈ [τ'], BC.Value.AllValidLifetimes Γ σ := by
    intro σ hσ
    simp only [List.mem_singleton] at hσ
    exact hσ ▸ hal'
  obtain ⟨w, hsteps, he, hw, hl, hcount, hres, hac, hff⟩ :=
    transportLiveSubtypeSequenceBackwardRes hD (Finset.Subset.refl Λ) hvalid hwt hto hal
      htargets hseq hHL hAD
  obtain ⟨u, hsu, heu, -, htail⟩ := hsteps
  change u = w at htail
  subst u
  cases allowDead with
  | true =>
      obtain ⟨hmb, hsb⟩ := hsu.linked hmutb hshared
      exact ⟨w, hsu, heu, hl, hw, hw.mutLoanLinked, hmb, hsb, hres, hac, hff.toFoldFieldsKept⟩
  | false =>
      have hislands := hsu.strictIslands hwt.strictIslands
      obtain ⟨hstrict, hcleanup⟩ := w.strictify hD hw hl hislands
      have hcombined : Subtype D Δ Γ Α Λ v w.strictView :=
        .transRule hsu (hcleanup (Λ ∪ v.loanSet))
      obtain ⟨hmb, hsb⟩ := hcombined.linked hmutb hshared
      exact ⟨w.strictView, hcombined, w.strictView_toBC.trans heu, Value.strictView_allLive hl,
        hstrict, hstrict.mutLoanLinked, hmb, hsb, hres.trans w.resKept_strictView,
        hac.trans w.acKept_strictView, hff.strictView⟩

/-- `BC.Subtype.retargetValueResFfk` without the fold fields. -/
theorem BC.Subtype.retargetValueResAnchors {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {τ τ' : BC.Value}
    (hsub : BC.Subtype D Δ.toBC Γ Α τ τ') :
    ∀ {Ω : Env} {Λ : Finset LoanId} {v : Value},
      (v.toBC = τ) →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ Α v allowDead →
      v.MutBorrowLinked D Δ Γ Ω →
      v.SharedBorrowLinked D Δ Γ Ω →
      v.loanSet ⊆ Λ →
      BC.Value.AllValidLifetimes Γ τ' →
      D.WellFormed → v.HiddenLive Γ → v.AnchorsDead Γ →
      ∃ target : Value,
        Subtype D Δ Γ Α Λ v target ∧
        target.toBC = τ' ∧
        Value.AllValidLifetimes Γ target ∧
        Value.WellFormed D Δ Γ Α target allowDead ∧
        target.MutLoanLinked D Δ Γ ∧
        target.MutBorrowLinked D Δ Γ Ω ∧
        target.SharedBorrowLinked D Δ Γ Ω ∧
        v.ResKept target ∧ v.ACKept target := by
  intro Ω Λ v hto hal hwt hmutb hshared hvalid hal' hD hHL hAD
  obtain ⟨target, hs, ht, hl, hw, hml, hmb, hsb, hres, hac, -⟩ :=
    BC.Subtype.retargetValueResFfk hsub hto hal hwt hmutb hshared hvalid hal' hD hHL hAD
  exact ⟨target, hs, ht, hl, hw, hml, hmb, hsb, hres, hac⟩

end BorrowCheck.LLBCA

end
