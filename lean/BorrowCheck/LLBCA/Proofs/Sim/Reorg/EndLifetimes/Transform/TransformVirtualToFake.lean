module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SequenceLinksBorrowEdge
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SubtypeStepsPreservation

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Read.fakeMutLoan_inner_vtf
    {α : Option Lifetime} {v : Value}
    {Q : PathElems} {r : Value}
    (hread : Read (.fakeMutLoan α v) Q r)
    (hroot : r ≠ .fakeMutLoan α v) :
    ∃ R, Q = .loan :: R ∧ Read v R r := by
  cases Q with
  | nil =>
      have heq := Read.det hread (.base rfl rfl)
      exact (hroot heq).elim
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ :=
        Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨R, rfl, hinner⟩
      | bot => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild
      | field i | ifThenElse => simp [Value.childAt] at hchild

private theorem Value.virtualMutLoan_fakeMutLoan_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {α₀ α : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.fakeMutLoan β target).WellFormed D Δ Γ Α true)
    (hseq :
      subtypedValSequence D Δ Γ.seal Α Λ source (τ_f :: τs) target)
    (hto : target.toBC = latestFuture τ_f τs) :
    ∀ {Γ' : LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ'
        (.virtualMutLoan α₀ α source τ_f τs) τ →
      SharedSubtypeVT D Δ Γ' (.fakeMutLoan β target) τ := by
  intro Γ' τ hΓΓ' hview
  have hsteps := hseq.subtypeSteps
  have htargetInnerWf : target.WellFormed D Δ Γ Α true := by
    exact htargetWf
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D
        (Value.virtualMutLoan α₀ α source τ_f τs) σ →
      CompatType D (Value.fakeMutLoan β target) σ := by
    intro σ hcompat
    have hshape :
        (Value.fakeMutLoan β target).toBC.shape = σ.shape := by
      calc
        (Value.fakeMutLoan β target).toBC.shape =
            (Value.virtualMutLoan α₀ α source τ_f τs).toBC.shape := by
              simp only [Value.toBC]
              rw [hto]
              simp [BC.Value.shape]
        _ = σ.shape := BC.Compat.toShape hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
      hcompat.wellFormedL_target hD hsourceWf
    exact BC.Compat.ofShapeRec
        (by
          simp only [Value.toBC]
          exact BC.Value.WellFormedL.mutLoan_iff.mpr
            htargetInnerWf.toBC)
        hwfσ
        (by
          simp only [Value.toBC]
          exact ⟨by simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.LC_ofOpt],
            (htargetInnerWf.weak hD).toBC_closed⟩)
        ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed) hshape
  cases hview with
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (Value.virtualMutLoan_fakeMutLoan_sharedView
          hD hsourceWf htargetWf hseq hto hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl
        (Value.virtualMutLoan_fakeMutLoan_sharedView
          hD hsourceWf htargetWf hseq hto hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv => cases hv
  | var hv hτ hcontains => cases hv
  | virtualMutLoan hsource hle hmem hview =>
      injection hsource
      subst_vars
      obtain ⟨vl, hlen, hfirst, hlast, hsubs, hseals, htos⟩ :=
        subtypedValSequence.exists_chain_seal_unseal hseq
      have hsharedInner :=
        SharedSubtypeVT.chain_from_stored_view hD
          hlen hfirst hlast hsubs htos
          (fun i hi _ hwf hshared =>
            SharedSubtypeVT.subtype_of_le hD hΓΓ' (BC.Ctx.Le.refl Γ) rfl hΓΓ' hwf hshared
              (hseals i hi))
          (BC.Ctx.Le.refl Γ) rfl hsourceWf.1 hmem
          (fun hwf hto => by
            have hexact := hwf.shared_toBC hD
            rw [hto] at hexact
            exact SharedSubtypeVT.trans hD hwf
              (.mutLoanRight rfl
                (hexact.mono (BC.Ctx.Le.trans hΓΓ'
                  (LftCtx.ctxLe_kill_self Γ' _))))
              hview)
      exact .fakeMutLoanSkip rfl hsharedInner
  | virtualMutLoanSkip hsource hinner =>
      injection hsource
      subst_vars
      exact .fakeMutLoanSkip rfl
        (hsteps.sharedSubtype_of_le hD hΓΓ' (BC.Ctx.Le.refl Γ) rfl hΓΓ' ⟨Α, hsourceWf.1⟩ hinner)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.virtualMutLoan_fakeMutLoan_sharedView
          hD hsourceWf htargetWf hseq hto
          (hΓΓ'.trans (LftCtx.ctxLe_kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (Value.virtualMutLoan_fakeMutLoan_sharedView
          hD hsourceWf htargetWf hseq hto hΓΓ' hinner)
  | lit hv hτ => cases hv
  | tuple hv hτ hlen hcomponents => cases hv
  | mutBorrow hv hτ hle hp hinner => cases hv
  | deadMutBorrow hv hτ hle hp hc => cases hv
  | shrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrow hv hτ hle hshared => cases hv
  | adt hv hτ hshared => cases hv
  | adtExists hv => cases hv
  | cons hv hτ hshared hlen hfields => cases hv
  | mutLoan hv hle hmem hshared => cases hv
  | fakeMutLoan hv hτ hle hinner => cases hv
  | fakeMutLoanSkip hv hinner => cases hv
  | shrLoan hv hτ hinner => cases hv
  | box hv hτ hinner => cases hv
  | botBot hv hτ hc => cases hv
  | botEnter hv hinner => cases hv
  | cyclicMutBorrow hv hτ hle hp hc => cases hv
  | cyclicMutLoan hv hmem hshared => cases hv
  | shrLoanLeft hv hinner => cases hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv => cases hv
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.EndTransform.virtualMutLoan_fakeMutLoan_general {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {α₀ α : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.fakeMutLoan β target).WellFormed D Δ Γ Α true)
    (hseq :
      subtypedValSequence D Δ Γ.seal Α Λ source (τ_f :: τs) target)
    (hto : target.toBC = latestFuture τ_f τs)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (hβ : BC.LftLe Γ β (some α)) :
    Value.EndTransform D Δ Γ Α Λ
      (.virtualMutLoan α₀ α source τ_f τs)
      (.fakeMutLoan β target) := by
  have hsteps := hseq.subtypeSteps
  have hstepsU : SubtypeSteps D Δ Γ source target := hsteps.unseal
  have hwholeLinks :=
    hlinks.virtualMutLoan_fakeMutLoan α₀ α β τ_f τs
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := by
      simp only [Value.toBC]
      rw [hto]
      exact .mutLoan rfl rfl hβ (.refl rfl)
    sharedView :=
      Value.virtualMutLoan_fakeMutLoan_sharedView
        hD hsourceWf htargetWf hseq hto
    placeEval := ?_
    mutLoanTargets := hwholeLinks.mutLoanTargets
    mutLoanOrigins := hwholeLinks.mutLoanOrigins
    mutBorrowTargets := ?_
    mutBorrowOrigins := hwholeLinks.mutBorrowOrigins
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh :=
      hwholeLinks.sharedLoanOriginsOrFresh
    sharedBorrowOrigins := hwholeLinks.sharedBorrowOrigins
    cyclicLinks := Value.CyclicLinksR.wrap (e := PathElem.loan)
      (by
        intro e' u hc
        cases e' with
        | var => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp_all [Value.childAt]
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | field i | ifThenElse => simp [Value.childAt] at hc)
      (by
        intro e' u hc
        cases e' with
        | var => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp_all [Value.childAt]
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | field i | ifThenElse => simp [Value.childAt] at hc)
      rfl rfl trivial trivial (hstepsU.cyclicLinks.toR (fun _ => .refl))
    cmbGhostOrigins := Value.CmbGhostOrigins.wrap (e := PathElem.loan)
      (by
        intro e' u hc
        cases e' with
        | var => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp_all [Value.childAt]
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | field i | ifThenElse => simp [Value.childAt] at hc)
      (by
        intro e' u hc
        cases e' with
        | var => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp_all [Value.childAt]
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | field i | ifThenElse => simp [Value.childAt] at hc)
      rfl rfl trivial trivial (hsteps.cmbGhostOrigins rfl)
    sharedLoanUnique := ?_
    reservedRecords := hstepsU.reservedRecords.wrap rfl rfl
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.fakeMutLoan β target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hview =>
              Value.virtualMutLoan_fakeMutLoan_sharedView
                hD hsourceWf htargetWf hseq hto
                (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterVirtualMutLoan hv hallow hinner =>
        injection hv
        subst_vars
        obtain ⟨out', π', hinner', hstepsOut⟩ :=
          hsteps.placeEval_sameEnv
            (PlaceEval.mono (Γ := Γ) (Γ' := Γ.seal) (BC.Ctx.Le.refl _) hinner) hcap _
        exact ⟨out', π',
          .enterFakeMutLoan rfl (PlaceEval.mono (Γ := Γ.seal) (Γ' := Γ) (BC.Ctx.Le.refl _) hinner'),
          fun hwf => ⟨(hstepsOut.wellFormed hD ⟨_, (Value.WellFormed.seal_iff hD).mpr hwf⟩).imp
              (fun _ h => (Value.WellFormed.seal_iff hD).mp h),
            fun hview => hstepsOut.sharedSubtype hD ⟨_, hwf⟩ hview⟩⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | cyclicMutLoan hv hborrow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
  · constructor
    intro Q ℓ γ₀ γ σ_p_0 σ_p current hread
    obtain ⟨Q', δ, σ'_p, current', htarget,
        htrace, hle, hpromise, hcurrent⟩ :=
      hwholeLinks.mutBorrowTargets.read hread
    exact ⟨Q', δ, σ'_p, current', htarget,
      htrace, hle, hpromise⟩
  · constructor
    intro Q vis ℓ γ inner hread husable
    obtain ⟨Q', vis', δ, inner', htarget, hbranches,
        hle, hinnerSteps⟩ :=
      hwholeLinks.sharedLoanTargets.read hread husable
    have hinnerWf :=
      hsourceWf.read
        (hread.append
          (.shrLoan rfl rfl (.base rfl rfl)))
    exact ⟨Q', vis', δ, inner', htarget, hbranches, hle,
      fun hview => hinnerSteps.sharedSubtype hD hinnerWf hview,
      fun hpe hcap => by
        obtain ⟨out', π', hpe', hstepsOut⟩ :=
          hinnerSteps.placeEval_sameEnv
            (PlaceEval.mono (Γ := Γ) (Γ' := Γ.seal) (BC.Ctx.Le.refl _) hpe) hcap _
        exact ⟨out', π', PlaceEval.mono (Γ := Γ.seal) (Γ' := Γ) (BC.Ctx.Le.refl _) hpe',
          fun hwf => ⟨(hstepsOut.wellFormed hD ⟨_, (Value.WellFormed.seal_iff hD).mpr hwf⟩).imp
              (fun _ h => (Value.WellFormed.seal_iff hD).mp h),
            fun hview => hstepsOut.sharedSubtype hD ⟨_, hwf⟩ hview⟩⟩⟩
  · intro huniq
    have hsourceInnerUnique : source.SharedLoanUnique := by
      intro Q Q' vis₁ vis₂ ℓ γ γ' inner inner' hread hread'
      have hpath := huniq
        (.virtualMutLoan rfl rfl hread)
        (.virtualMutLoan rfl rfl hread')
      injection hpath
    have htargetInnerUnique : target.SharedLoanUnique :=
      hseq.sharedLoanUnique hsourceInnerUnique
    intro Q Q' vis₁ vis₂ ℓ γ γ' inner inner' hread hread'
    obtain ⟨R, rfl, hinner⟩ :=
      hread.fakeMutLoan_inner_vtf (by simp)
    obtain ⟨R', rfl, hinner'⟩ :=
      hread'.fakeMutLoan_inner_vtf (by simp)
    exact congrArg (fun S => .loan :: S)
      (htargetInnerUnique hinner hinner')
  · intro huniq ℓ ℓ' hedge
    exact hwholeLinks.borrowEdgeOrigin hD hsourceWf huniq hedge

end BorrowCheck.LLBCA

end
