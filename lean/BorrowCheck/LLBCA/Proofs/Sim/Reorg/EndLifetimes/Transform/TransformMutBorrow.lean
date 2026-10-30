module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Read.mutBorrow_root_or_inner
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {current r : Value} {Q : PathElems}
    (hread : Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p current) Q r) :
    (Q = [] ∧ r = .mutBorrow ℓ α₀ α τ_p_0 τ_p current) ∨
    ∃ R, Q = .deref :: R ∧ Read current R r := by
  cases Q with
  | nil =>
      exact Or.inl ⟨rfl,
        Read.det hread (.base rfl rfl)⟩
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ :=
        Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact Or.inr ⟨R, rfl, hinner⟩
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild
      | field i | ifThenElse => simp [Value.childAt] at hchild

private theorem Value.EndTransform.mutBorrow_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Value) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      Value.SatBelowModeB Γ' U m
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p source) →
      SharedSubtypeVTB D Δ U Γ' m
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p source) τ →
      SharedSubtypeVTB D Δ U Γ' m
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p target) τ := by
  intro U Γ' m τ hm hΓΓ' hsat hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p source) σ →
      CompatType D
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p target) σ := by
    intro σ hsourceCompat
    have hsubCompat :
        BC.Compat D
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p target).toBC
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p source).toBC := by
      simpa only [Value.toBC] using
        BC.Compat.mutBorrow (D := D) rfl rfl (BC.Compat.refl rfl)
          (h.subtypeBack.toCompatRec hD h.targetWf.toBC h.targetWf.toBC_closed)
    exact BC.Compat.trans hsubCompat hsourceCompat
  generalize hsrc : Value.mutBorrow ℓ α₀ α τ_p_0 τ_p source = w at hview
  induction hview with
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (ih hm hΓΓ' hsat hsrc)
  | resBorrowRight ht hi ih =>
      subst ht
      exact .resBorrowRight rfl (ih hm hΓΓ' hsat hsrc)
  | bot hτ hcompat =>
      subst hsrc
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner ih =>
      exact .mutLoanRight hτ (ih BC.ExtSubtypeMode.isShared_sharedStrict
        (by rw [LftCtx.kill_toLftCtx]; exact hΓΓ'.trans (BC.Ctx.Le.kill_self _ _))
        Value.SatBelowModeB.sharedStrict hsrc)
  | shrLoanRight hτ hinner ih =>
      exact .shrLoanRight hτ (ih hm hΓΓ' hsat hsrc)
  | mutLoanRightExists hτ hmρ hinner hsub ih =>
      exact .mutLoanRightExists hτ hmρ (ih hm hΓΓ' hsat hsrc) hsub
  | resBorrowRightExists hτ hmρ hinner hsub ih =>
      exact .resBorrowRightExists hτ hmρ (ih hm hΓΓ' hsat hsrc) hsub
  | lower hmρ hle hU hinner ih =>
      exact .lower hmρ hle hU (ih (BC.ExtSubtypeMode.isShared_sharedExists _) hΓΓ'
        (hsat.lower hmρ hU) hsrc)
  | mutBorrow hv hτ hle hpromise hinner =>
      subst hv
      injection hsrc
      subst_vars
      exact .mutBorrow rfl rfl hle hpromise (h.sharedView hm.strict_isShared hΓΓ'
        Value.SatBelowModeB.modeStrict hinner)
  | mutBorrowExists hv hτ hmρ hγ hβ hcompat hinner hsub =>
      subst hv
      injection hsrc
      subst_vars
      exact .mutBorrowExists rfl rfl rfl hγ hβ hcompat
        (h.sharedView (hm.cross_isShared _ _) hΓΓ' (hsat.crossMutBorrow rfl hγ) hinner) hsub
  | lit hv | var hv | cyclicMutBorrow hv | cyclicMutBorrowExists hv | deadMutBorrow hv
  | deadMutBorrowExists hv | shrBorrow hv | deadShrBorrow hv | mutLoan hv | mutLoanExists hv
  | virtualMutLoan hv | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv
  | fakeMutLoanExists hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | resBorrow hv | resBorrowExists hv | cyclicResBorrow hv | cyclicResBorrowExists hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv
  | cyclicResLoan hv | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv
  | box hv | tuple hv | fnPtr hv | botBot hv | botEnter hv | shrLoanLeft hv | adt hv
  | adtView hv | cons hv | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ghost hv =>
      subst hv
      cases hsrc


theorem Value.EndTransform.mutBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (h : Value.EndTransform D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) Λ source target)
    (τ_p_0 τ_p : BC.Value)
    (hsourceWf :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p source).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p target).WellFormed D Δ Γ Α true) :
    Value.EndTransform D Δ Γ Α Λ
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p source)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p target) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    /- `subtypeBack` is pinned at `∅`, so the contents' step back holds at BC's
       filter `filterLe Γ α ∅` as well as at LLBCα's `filterLe Γ (some α₀) ∅`. -/
    subtypeBack := by
      simpa only [Value.toBC] using
        BC.SubtypeM.mutBorrow rfl rfl (BC.LftLe.refl rfl) (.refl rfl)
          h.subtypeBack.of_empty_alpha
    hiddenGrows := .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
      (by simp only [Value.retained]) (by simp only [Value.retained]) h.hiddenGrows
    sharedView := h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p
    shcRev := h.shcRev.mutBorrow ℓ α₀ α τ_p_0 τ_p α τ_p_0 τ_p
    placeEval := ?_
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    cyclicLinks := Value.CyclicLinksR.wrap (e := PathElem.deref)
      (by
        intro e' u hc
        cases e' with
        | var => simp [Value.childAt] at hc
        | deref => simp_all [Value.childAt]
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | field i | ifThenElse => simp [Value.childAt] at hc)
      (by
        intro e' u hc
        cases e' with
        | var => simp [Value.childAt] at hc
        | deref => simp_all [Value.childAt]
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | field i | ifThenElse => simp [Value.childAt] at hc)
      rfl rfl trivial trivial h.cyclicLinks
    sharedLoanUnique := ?_
    reservedRecords := h.reservedRecords.wrap rfl rfl
    segLive := h.segLive.mutBorrow
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.mutBorrow ℓ α₀ α τ_p_0 τ_p target, π,
          .base hP rfl, fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview => h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p hm
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefMutBorrow hv hP hallow hinner =>
        injection hv
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeEval hinner hcap
        exact ⟨out', π',
          .derefMutBorrow rfl rfl hallow hinner', hpres⟩
    | derefMutBorrowDerefCapa hv hP hk hle hinner =>
        injection hv
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeEval hinner hcap
        exact ⟨out', π',
          .derefMutBorrowDerefCapa rfl rfl rfl hle hinner',
          hpres⟩
    | derefBox hv hP hinner => cases hv
    | derefShrBorrow hv hloan hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | cyclicMutLoan hv hborrow hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
  · constructor
    intro Q vis k β₀ β τ_f τs hread
    rcases hread.mutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R', vis', γ, τs', htarget, hbranches, hle, hsub⟩ :=
        h.mutLoanTargets.read hinner
      exact ⟨.deref :: R', vis', γ, τs',
        .derefMutBorrow rfl rfl htarget,
        by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q vis k β₀ β τ_f τs hread
    rcases hread.mutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R₀, vis₀, γ, τs₀, hsource, hbranches, hle, hsub⟩ :=
        h.mutLoanOrigins.read hinner
      exact ⟨.deref :: R₀, vis₀, γ, τs₀,
        .derefMutBorrow rfl rfl hsource,
        by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q k β₀ β σ_p_0 σ_p current hread
    rcases hread.mutBorrow_root_or_inner with
      ⟨rfl, hroot⟩ | ⟨R, rfl, hinner⟩
    · injection hroot
      subst_vars
      exact ⟨[], _, _, target, .base rfl rfl,
        rfl, .refl rfl, BC.ExtSubtype.refl_ext _⟩
    · obtain ⟨R', γ, σ'_p, current', htarget,
          htrace, hle, hpromise⟩ :=
        h.mutBorrowTargets.read hinner
      exact ⟨.deref :: R', γ, σ'_p, current',
        .derefMutBorrow rfl rfl htarget,
        by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q k β₀ β σ_p_0 σ_p current hread
    rcases hread.mutBorrow_root_or_inner with
      ⟨rfl, hroot⟩ | ⟨R, rfl, hinner⟩
    · injection hroot
      subst_vars
      exact ⟨[], _, _, _, source, .base rfl rfl, rfl⟩
    · obtain ⟨R₀, γ₀, γ, σ'_p, current',
          hsource, htrace⟩ :=
        h.mutBorrowOrigins.read hinner
      exact ⟨.deref :: R₀, γ₀, γ, σ'_p, current',
        .derefMutBorrow rfl rfl hsource,
        by simpa using htrace⟩
  · constructor
    intro Q visR k β inner hread husable
    rcases hread.mutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R', visT, γ, inner', htarget, hbranches,
          hle, hview, hplace⟩ :=
        h.sharedLoanTargets.read hinner husable
      exact ⟨.deref :: R', visT, γ, inner',
        .derefMutBorrow rfl rfl htarget,
        by simpa using hbranches, hle, hview, hplace⟩
  · constructor
    intro Q visR k β inner hread
    rcases hread.mutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · rcases h.sharedLoanOriginsOrFresh.read hinner with
        ⟨R₀, vis₀, γ, sourceInner, hsource, hbranches⟩ | hfresh
      · exact Or.inl ⟨.deref :: R₀, vis₀, γ, sourceInner,
          .derefMutBorrow rfl rfl hsource,
          by simpa using hbranches⟩
      · exact Or.inr hfresh
  · constructor
    intro Q k β₀ τ₀ β τ hread
    rcases hread.mutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R₀, γ, σ, hsource, hbranches, hle, hsub⟩ :=
        h.sharedBorrowOrigins.read hinner
      exact ⟨.deref :: R₀, γ, σ,
        .derefMutBorrow rfl rfl hsource,
        by simpa using hbranches, hle, hsub⟩
  · intro huniq Q Q' visR visR' k β β' inner inner' hread hread'
    rcases hread.mutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · rcases hread'.mutBorrow_root_or_inner with
        ⟨hQ', hroot'⟩ | ⟨R', rfl, hinner'⟩
      · subst Q'
        simp at hroot'
      · have hsourceUnique : source.SharedLoanUnique := by
          intro S S' visS visS' j γ γ' v v' hs hs'
          have hpath := huniq
            (.derefMutBorrow rfl rfl hs)
            (.derefMutBorrow rfl rfl hs')
          injection hpath
        have htargetUnique : target.SharedLoanUnique :=
          h.sharedLoanUnique hsourceUnique
        exact congrArg (fun S => .deref :: S)
          (htargetUnique hinner hinner')
  · intro huniq sourceId targetId hedge
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k β₀ β'₀ β β' σ_p_0 σ'_p_0 σ_p σ'_p
          current current' hread hread'
      have hpath := huniq
        (.derefMutBorrow rfl rfl hread)
        (.derefMutBorrow rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis β₀ β σ_p_0 σ_p current
        γ₀ γ σ_f σs houter hinner =>
        rcases houter.mutBorrow_root_or_inner with
          ⟨rfl, hroot⟩ | ⟨S, rfl, houterInner⟩
        · injection hroot
          subst_vars
          obtain ⟨R₀, vis₀, δ, θs, hsourceInner,
              hbranches, hle, hsub⟩ :=
            h.mutLoanOrigins.read hinner
          exact .mutLoan (.base rfl rfl) hsourceInner
        · have hedgeInner : target.BorrowEdge sourceId targetId :=
            .mutLoan houterInner hinner
          cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
          | @mutLoan S T vis_s δ₀ δ θ_p_0 θ_p sourceCurrent
              ε₀ ε θ_f θs hsourceOuter hsourceInner =>
              exact .mutLoan
                (.derefMutBorrow rfl rfl hsourceOuter)
                hsourceInner
          | @mutBorrow S T δ₀ ε₀ δ ε θ_p_0 ρ_p_0 θ_p ρ_p
              sourceCurrent sourceInner hsourceOuter hsourceInner =>
              exact .mutBorrow
                (.derefMutBorrow rfl rfl hsourceOuter)
                hsourceInner
    | @mutBorrow Q R β₀ γ₀ β γ σ_p_0 σ'_p_0 σ_p σ'_p
        current inner houter hinner =>
        rcases houter.mutBorrow_root_or_inner with
          ⟨rfl, hroot⟩ | ⟨S, rfl, houterInner⟩
        · injection hroot
          subst_vars
          obtain ⟨R₀, δ₀, δ, θ_p, sourceInner,
              hsourceInner, htrace⟩ :=
            h.mutBorrowOrigins.read hinner
          exact .mutBorrow (.base rfl rfl) hsourceInner
        · have hedgeInner : target.BorrowEdge sourceId targetId :=
            .mutBorrow houterInner hinner
          cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
          | @mutLoan S T vis_s δ₀ δ θ_p_0 θ_p sourceCurrent
              ε₀ ε θ_f θs hsourceOuter hsourceInner =>
              exact .mutLoan
                (.derefMutBorrow rfl rfl hsourceOuter)
                hsourceInner
          | @mutBorrow S T δ₀ ε₀ δ ε θ_p_0 ρ_p_0 θ_p ρ_p
              sourceCurrent sourceInner hsourceOuter hsourceInner =>
              exact .mutBorrow
                (.derefMutBorrow rfl rfl hsourceOuter)
                hsourceInner

end BorrowCheck.LLBCA

end
