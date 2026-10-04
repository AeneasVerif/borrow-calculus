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
    {Γ : BC.LftCtx} {S : SymbolFacts} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {α₀ α : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.fakeMutLoan β target).WellFormed D Δ Γ S Α true)
    (hseq :
      subtypedValSequence D Δ Γ Α Λ S source (τ_f :: τs) target)
    (hto : target.toBC = latestFuture τ_f τs)
    (hguard : Value.GuardsKnown S (.virtualMutLoan α₀ α source τ_f τs)) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S
        (.virtualMutLoan α₀ α source τ_f τs) τ →
      SharedSubtypeVT D Δ Γ' S (.fakeMutLoan β target) τ := by
  intro Γ' τ hΓΓ' hview
  have hsteps := hseq.subtypeSteps
  have htargetInnerWf : target.WellFormed D Δ Γ S Α true := by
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
    have hwfσ : BC.Value.WellFormed D Δ.toBC σ :=
      CompatType.wellFormed_target hD hsourceWf hcompat
    exact BC.Compat.ofShape
        (by
          simp only [Value.toBC]
          exact BC.Value.WellFormed.mutLoan_iff.mpr
            htargetInnerWf.toBC)
        hwfσ hshape
  cases hview with
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (Value.virtualMutLoan_fakeMutLoan_sharedView
          hD hsourceWf htargetWf hseq hto hguard hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl
        (Value.virtualMutLoan_fakeMutLoan_sharedView
          hD hsourceWf htargetWf hseq hto hguard hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv => cases hv
  | var hv hτ hcontains => cases hv
  | virtualMutLoan hsource hle hmem hview hwt =>
      injection hsource
      subst_vars
      obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ :=
        subtypedValSequence.exists_chain hseq
      have hsharedInner :=
        SharedSubtypeVT.chain_from_stored_view hD
          hlen hfirst hlast hsubs htos
          (fun i hi hwf hgi hshared =>
            hshared.subtype_of_le hD hΓΓ' (BC.Ctx.Le.refl Γ)
              hΓΓ' hwf hgi (hsubs i hi))
          (BC.Ctx.Le.refl Γ) hsourceWf.1
          (Value.GuardsKnown.child (e := .loan) hguard rfl) hmem
          (fun hwf hgw hto => by
            have hexact := hwf.shared_toBC hD
            rw [hto] at hexact
            exact SharedSubtypeVT.trans_resolved hD hwf hgw
              (.mutLoanRight rfl
                (hexact.mono (BC.Ctx.Le.trans hΓΓ'
                  (BC.Ctx.Le.kill_self Γ' _))))
              hview hwt)
      exact .fakeMutLoanSkip rfl hsharedInner
  | virtualMutLoanSkip hsource hinner =>
      injection hsource
      subst_vars
      exact .fakeMutLoanSkip rfl
        (hsteps.sharedSubtype_of_le hD hΓΓ'
          (BC.Ctx.Le.refl Γ) hΓΓ' ⟨_, hsourceWf.1⟩
          (hguard.child (e := .loan) rfl) hinner)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.virtualMutLoan_fakeMutLoan_sharedView
          hD hsourceWf htargetWf hseq hto hguard
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (Value.virtualMutLoan_fakeMutLoan_sharedView
          hD hsourceWf htargetWf hseq hto hguard hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | lit hv hτ => cases hv
  | tuple hv hτ hlen hcomponents => cases hv
  | mutBorrow hv hτ hle hp hinner => cases hv
  | deadMutBorrow hv hτ hle hp hc => cases hv
  | deadMutBorrowSkip hv hinner => cases hv
  | shrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrowSkip hv hinner => cases hv
  | adt hv hτ hshared => cases hv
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
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | ifThenElseKnownIntroTrue ht hg hi hc hw =>
      subst ht
      exact .ifThenElseKnownIntroTrue rfl hg
        (Value.virtualMutLoan_fakeMutLoan_sharedView
          hD hsourceWf htargetWf hseq hto hguard hΓΓ' hi) hc hw
  | ifThenElseKnownIntroFalse ht hg hi hc hw =>
      subst ht
      exact .ifThenElseKnownIntroFalse rfl hg
        (Value.virtualMutLoan_fakeMutLoan_sharedView
          hD hsourceWf htargetWf hseq hto hguard hΓΓ' hi) hc hw
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.EndTransform.virtualMutLoan_fakeMutLoan_general {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {α₀ α : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.fakeMutLoan β target).WellFormed D Δ Γ S Α true)
    (hseq :
      subtypedValSequence D Δ Γ Α Λ S source (τ_f :: τs) target)
    (hto : target.toBC = latestFuture τ_f τs)
    (hlinks : SequenceLinks D Δ Γ S Λ source target)
    (hβ : BC.LftLe Γ β (some α))
    (hguard : Value.GuardsKnown S (.virtualMutLoan α₀ α source τ_f τs)) :
    Value.EndTransform D Δ Γ S Α Λ
      (.virtualMutLoan α₀ α source τ_f τs)
      (.fakeMutLoan β target) := by
  have hsteps := hseq.subtypeSteps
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
        hD hsourceWf htargetWf hseq hto hguard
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
      rfl rfl trivial trivial (hsteps.cyclicLinks.toR (fun _ => .refl))
    sharedLoanUnique := ?_
    reservedRecords := hsteps.reservedRecords.wrap rfl rfl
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
                hD hsourceWf htargetWf hseq hto hguard
                (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterVirtualMutLoan hv hallow hinner =>
        injection hv
        subst_vars
        obtain ⟨out', π', hinner', hstepsOut, horigin⟩ :=
          hsteps.placeEval_sameEnv_guarded hinner hcap _
        exact ⟨out', π',
          .enterFakeMutLoan rfl hinner',
          fun hwf => ⟨hstepsOut.wellFormed hD ⟨_, hwf⟩,
            fun hview => hstepsOut.sharedSubtype_of_origin hD ⟨_, hwf⟩
              (hguard.child (e := .loan) rfl) horigin hview⟩⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hPk hallow hinner => cases hv
    | enterDeadMutBorrow hv hallow hinner => cases hv
    | enterDeadShrBorrow hv hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | cyclicMutLoan hv hborrow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
  · constructor
    intro Q ℓ γ₀ γ σ_p current hread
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
    have hinnerGuard : Value.GuardsKnown S inner :=
      hguard.read (hread.append (.shrLoan rfl rfl (.base rfl rfl)))
    exact ⟨Q', vis', δ, inner', htarget, hbranches, hle,
      fun hview => hinnerSteps.sharedSubtype hD hinnerWf hinnerGuard hview,
      fun hpe hcap => by
        obtain ⟨out', π', hpe', hstepsOut, horigin⟩ :=
          hinnerSteps.placeEval_sameEnv_guarded hpe hcap _
        exact ⟨out', π', hpe',
          fun hwf => ⟨hstepsOut.wellFormed hD ⟨_, hwf⟩,
            fun hview => hstepsOut.sharedSubtype_of_origin hD ⟨_, hwf⟩
              hinnerGuard horigin hview⟩⟩⟩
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
