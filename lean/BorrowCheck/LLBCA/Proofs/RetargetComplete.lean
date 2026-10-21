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

mutual
/-- `strictView` only drops hidden empty shared wrappers: the retained values of the cyclic
    mutable borrows are kept. -/
theorem Value.cyclicLinks_strictView : ∀ v : Value, v.CyclicLinks v.strictView
  | .tuple vs => by
      obtain ⟨hlen, h⟩ := Values.cyclicLinks_strictView vs
      simp only [Value.strictView]
      exact Value.CyclicLinks.keepTuple hlen.symm h
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.strictView]
      exact Value.CyclicLinks.keepWrap (e := .deref) (Value.cyclicLinks_strictView v)
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.strictView]
      exact Value.CyclicLinks.keepWrap (e := .loan) (Value.cyclicLinks_strictView v)
  | .fakeMutLoan _ v => by
      simp only [Value.strictView]
      exact Value.CyclicLinks.keepWrap (e := .loan) (Value.cyclicLinks_strictView v)
  | .shrLoan false _ none v => by
      simp only [Value.strictView]
      exact Value.CyclicLinks.keepWrapLeft (e := .loan) (Value.cyclicLinks_strictView v)
  | .shrLoan false _ (some _) v => by
      simp only [Value.strictView]
      exact Value.CyclicLinks.keepWrap (e := .loan) (Value.cyclicLinks_strictView v)
  | .shrLoan true _ _ v => by
      simp only [Value.strictView]
      exact Value.CyclicLinks.keepWrap (e := .loan) (Value.cyclicLinks_strictView v)
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.strictView]
      exact Value.CyclicLinks.keepWrap (e := .loan) (Value.cyclicLinks_strictView v)
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.strictView]
      exact Value.CyclicLinks.keepWrap (e := .loan) (Value.cyclicLinks_strictView v)
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.strictView]
      exact Value.CyclicLinks.keepWrap (e := .loan) (Value.cyclicLinks_strictView v)
  | .box v => by
      simp only [Value.strictView]
      exact Value.CyclicLinks.keepWrap (e := .deref) (Value.cyclicLinks_strictView v)
  | .adt _ _ _ _ _ vs => by
      obtain ⟨hlen, h⟩ := Values.cyclicLinks_strictView vs
      simp only [Value.strictView]
      exact Value.CyclicLinks.keepAdt hlen.symm h
  | .bot (some v) _ => by
      simp only [Value.strictView]
      exact Value.CyclicLinks.keepWrap (e := .bot) (Value.cyclicLinks_strictView v)
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.strictView]
      exact Value.CyclicLinks.keepWrap (e := .ifThenElse) (Value.cyclicLinks_strictView v)
  | .lit _ _ | .var _ _ | .mutLoan _ _ _ _ _ _ | .deadMutBorrow _ _ _ _ _
  | .cyclicMutLoan _ _ _ _ _ _ | .cyclicMutBorrow _ _ _ _ _ _ _ _ | .shrBorrow _ _ _ _ _
  | .deadShrBorrow _ _ _ | .resBorrow _ _ _ _ _ _ _ _ _ _ | .cyclicResBorrow _ _ _ _ _ _ _ _
  | .cyclicResLoan _ _ _ _ _ _ _ _ | .bot none _ | .fnPtr _ _ _ _ => by
      simp only [Value.strictView]
      exact Value.CyclicLinks.refl

theorem Values.cyclicLinks_strictView : ∀ vs : List Value,
    (Values.strictView vs).length = vs.length ∧
      ∀ i (hi : i < vs.length) (ho : i < (Values.strictView vs).length),
        vs[i].CyclicLinks (Values.strictView vs)[i]
  | [] => ⟨by simp [Values.strictView], fun _ hi => absurd hi (by simp)⟩
  | v :: vs => by
      obtain ⟨hlen, h⟩ := Values.cyclicLinks_strictView vs
      have hv := Value.cyclicLinks_strictView v
      refine ⟨by simp [Values.strictView, hlen], ?_⟩
      intro i hi ho
      cases i with
      | zero => simpa [Values.strictView] using hv
      | succ i =>
          simpa [Values.strictView] using
            h i (by simpa using hi) (by simpa [Values.strictView] using ho)
end

/-- Retargeting preserves the original WF mode and ordinary/shared borrow
    linkage. Exact materialization uses source and target validity in the same
    checking context; it does not depend on generic ending transport. The comparison
    `τ ≤ τ'` is a link (read at `±Γ`): the retargeted value is written back at `τ'`. -/
theorem BC.Subtype.retargetValue {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {τ τ' : BC.Value}
    (hsub : SubtypeGhostPol D Δ Γ (.pm Γ) Α τ τ') :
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
  have hseq : subtypeSequence D Δ Γ Α τ [τ'] := ⟨hsub, trivial⟩
  have htargets : ∀ σ ∈ [τ'], BC.Value.AllValidLifetimes Γ σ := by
    intro σ hσ
    simp only [List.mem_singleton] at hσ
    exact hσ ▸ hal'
  obtain ⟨w, hsteps, he, hw, hl, -, hkeep⟩ :=
    transportLiveSubtypeSequenceBackward hD (Finset.Subset.refl Λ) hvalid hwt hto hal htargets hseq
  obtain ⟨u, hsu, heu, -, htail⟩ := hsteps
  change u = w at htail
  subst u
  cases allowDead with
  | true =>
      obtain ⟨hmb, hsb⟩ := hsu.linked hmutb hshared
      exact ⟨w, hsu, heu, hl, hw, hw.mutLoanLinked, hmb, hsb, hkeep⟩
  | false =>
      have hislands := hsu.strictIslands hwt.strictIslands
      obtain ⟨hstrict, hcleanup⟩ := w.strictify hD hw hl hislands
      have hcombined : Subtype D Δ Γ Α Λ v w.strictView :=
        .transRule hsu (hcleanup (Λ ∪ v.loanSet))
      obtain ⟨hmb, hsb⟩ := hcombined.linked hmutb hshared
      exact ⟨w.strictView, hcombined, w.strictView_toBC.trans heu, Value.strictView_allLive hl,
        hstrict, hstrict.mutLoanLinked, hmb, hsb,
        Value.CyclicLinks.keepTrans hkeep (Value.cyclicLinks_strictView w)⟩

end BorrowCheck.LLBCA

end
