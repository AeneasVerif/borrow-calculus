module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Read.shrLoan_root_or_inner
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {inner r : Value}
    {Q : PathElems}
    (hread : Read (.shrLoan vis ℓ α inner) Q r) :
    (Q = [] ∧ r = .shrLoan vis ℓ α inner) ∨
    ∃ R, Q = .loan :: R ∧ Read inner R r := by
  cases Q with
  | nil =>
      exact Or.inl ⟨rfl, Read.det hread (.base rfl rfl)⟩
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ := Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact Or.inr ⟨R, rfl, hinner⟩
      | bot => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild
      | field i | ifThenElse => simp [Value.childAt] at hchild

private theorem Value.EndTransform.shrLoan_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      Value.SatBelowModeB Γ' U m (.shrLoan vis ℓ α source) →
      SharedSubtypeVTB D Δ U Γ' m (.shrLoan vis ℓ α source) τ →
      SharedSubtypeVTB D Δ U Γ' m (.shrLoan vis ℓ α target) τ := by
  intro U Γ' m τ hm hΓΓ' hsat hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.shrLoan vis ℓ α source) σ →
      CompatType D (Value.shrLoan vis ℓ α target) σ := by
    intro σ hsourceCompat
    have hsub :
        BC.Subtype D Δ.toBC Γ' ∅
          (Value.shrLoan vis ℓ α target).toBC
          (Value.shrLoan vis ℓ α source).toBC := by
      cases vis with
      | false =>
          simpa only [Value.toBC] using h.subtypeBack.mono hΓΓ'
      | true =>
          simpa only [Value.toBC] using
            BC.SubtypeM.shrLoan rfl rfl (.refl rfl)
              (h.subtypeBack.mono hΓΓ').of_empty_alpha
    exact BC.Compat.trans
        (hsub.toCompatRec hD (by
          cases vis with
          | false => simpa only [Value.toBC] using h.targetWf.toBC
          | true =>
              simpa only [Value.toBC] using
                BC.Value.WellFormedL.shrLoan_iff.mpr h.targetWf.toBC)
          (by
            have := h.targetWf.toBC_closed
            cases vis with
            | false => simpa only [Value.toBC] using this
            | true =>
                simp only [Value.toBC]
                lcv_close))
        hsourceCompat
  generalize hsrc : Value.shrLoan vis ℓ α source = w at hview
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
  | shrLoan hv hτ hinner =>
      subst hv
      injection hsrc
      subst_vars
      exact .shrLoan rfl rfl (h.sharedView hm hΓΓ'
        (hsat.child (fun _ => by simp [Value.sharedHiddenConstraints])) hinner)
  | shrLoanLeft hv hinner =>
      subst hv
      injection hsrc
      subst_vars
      exact .shrLoanLeft rfl (h.sharedView hm hΓΓ'
        (hsat.child (fun _ => by simp [Value.sharedHiddenConstraints])) hinner)
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | mutLoanExists hv | virtualMutLoan hv
  | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resBorrow hv | resBorrowExists hv
  | cyclicResBorrow hv | cyclicResBorrowExists hv | activatedResBorrow hv
  | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv | cyclicResLoan hv
  | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv | box hv | tuple hv
  | fnPtr hv | botBot hv | botEnter hv | adt hv | adtView hv | cons hv | symbolicElim hv
  | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv | ghost hv =>
      subst hv
      cases hsrc


theorem Value.EndTransform.shrLoan {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (vis : Bool) (ℓ : LoanId) (α : Option Lifetime)
    (h : Value.EndTransform D Δ Γ (if vis then insert α Α else Α) Λ
      source target)
    (hℓ : ℓ ∈ Λ)
    (hsourceWf : (Value.shrLoan vis ℓ α source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.shrLoan vis ℓ α target).WellFormed D Δ Γ Α true) :
    Value.EndTransform D Δ Γ Α Λ
      (.shrLoan vis ℓ α source) (.shrLoan vis ℓ α target) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := by
      have hb := h.subtypeBack
      cases vis with
      | false => simpa only [Value.toBC] using hb
      | true =>
          simpa only [Value.toBC] using
            BC.SubtypeM.shrLoan rfl rfl (.refl rfl) hb.of_empty_alpha
    hiddenGrows := .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
      (by simp only [Value.retained]) (by simp only [Value.retained]) h.hiddenGrows
    sharedView := h.shrLoan_sharedView hD vis ℓ α
    shcRev := h.shcRev.transparent (fun _ _ => Value.sharedHiddenConstraints_shrLoan _ _ _)
      (fun _ _ => Value.sharedHiddenConstraints_shrLoan _ _ _)
    placeEval := ?_
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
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
      rfl rfl trivial trivial h.cyclicLinks
    sharedLoanUnique := ?_
    reservedRecords := h.reservedRecords.wrap rfl rfl
    segLive := h.segLive.shrLoan (.refl rfl)
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.shrLoan vis ℓ α target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview => h.shrLoan_sharedView hD vis ℓ α hm
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterSharedLoan hv hk hinner =>
        injection hv
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeEval hinner hcap
        exact ⟨out', π',
          .enterSharedLoan rfl hk hinner', hpres⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hallow hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | cyclicMutLoan hv hborrow hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
  · constructor
    intro Q vis k β₀ β τ_f τs hread
    rcases hread.shrLoan_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R', vis', γ, τs', htarget, hbranches, hle, hsub⟩ :=
        h.mutLoanTargets.read hinner
      exact ⟨.loan :: R', vis', γ, τs',
        .shrLoan rfl rfl htarget,
        by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q vis k β₀ β τ_f τs hread
    rcases hread.shrLoan_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R₀, vis₀, γ, τs₀, hsource, hbranches, hle, hsub⟩ :=
        h.mutLoanOrigins.read hinner
      exact ⟨.loan :: R₀, vis₀, γ, τs₀,
        .shrLoan rfl rfl hsource,
        by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q k β₀ β τ_p_0 τ_p current hread
    rcases hread.shrLoan_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R', γ, τ'_p, current', htarget,
          htrace, hle, hpromise⟩ :=
        h.mutBorrowTargets.read hinner
      exact ⟨.loan :: R', γ, τ'_p, current',
        .shrLoan rfl rfl htarget,
        by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q k β₀ β τ_p_0 τ_p current hread
    rcases hread.shrLoan_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R₀, γ₀, γ, σ_p, sourceCurrent,
          hsource, htrace⟩ :=
        h.mutBorrowOrigins.read hinner
      exact ⟨.loan :: R₀, γ₀, γ, σ_p, sourceCurrent,
        .shrLoan rfl rfl hsource, by simpa using htrace⟩
  · constructor
    intro Q visR k β inner hread husable
    rcases hread.shrLoan_root_or_inner with
      ⟨rfl, hroot⟩ | ⟨R, rfl, hinner⟩
    · injection hroot
      subst_vars
      exact ⟨[], _, _, target, .base rfl rfl, rfl,
        .refl rfl, ⟨fun hm hle hsat hview => h.sharedView hm hle hsat hview,
          fun hle hs => h.satBelow_rev hle hs, h.segLive⟩,
        h.placeEval⟩
    · obtain ⟨R', visT, γ, inner', htarget, hbranches,
          hle, hview, hplace⟩ :=
        h.sharedLoanTargets.read hinner husable
      exact ⟨.loan :: R', visT, γ, inner',
        .shrLoan rfl rfl htarget,
        by simpa using hbranches, hle, hview, hplace⟩
  · constructor
    intro Q visR k β inner hread
    rcases hread.shrLoan_root_or_inner with
      ⟨rfl, hroot⟩ | ⟨R, rfl, hinner⟩
    · injection hroot
      subst_vars
      exact Or.inl ⟨[], _, _, source, .base rfl rfl, rfl⟩
    · rcases h.sharedLoanOriginsOrFresh.read hinner with
        ⟨R₀, vis₀, γ, sourceInner, hsource, hbranches⟩ | hfresh
      · exact Or.inl ⟨.loan :: R₀, vis₀, γ, sourceInner,
          .shrLoan rfl rfl hsource, by simpa using hbranches⟩
      · exact Or.inr hfresh
  · constructor
    intro Q k β₀ τ₀ β τ hread
    rcases hread.shrLoan_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R₀, γ, σ, hsource, hbranches, hle, hsub⟩ :=
        h.sharedBorrowOrigins.read hinner
      exact ⟨.loan :: R₀, γ, σ, .shrLoan rfl rfl hsource,
        by simpa using hbranches, hle, hsub⟩
  · intro huniq Q Q' visR visR' k β β' inner inner' hread hread'
    have hsourceUnique : source.SharedLoanUnique := by
      intro S S' visS visS' j γ γ' v v' hs hs'
      have hpath := huniq
        (.shrLoan rfl rfl hs) (.shrLoan rfl rfl hs')
      injection hpath
    have htargetUnique : target.SharedLoanUnique :=
      h.sharedLoanUnique hsourceUnique
    rcases hread.shrLoan_root_or_inner with
      ⟨rfl, hroot⟩ | ⟨R, rfl, hinner⟩
    · rcases hread'.shrLoan_root_or_inner with
        ⟨rfl, hroot'⟩ | ⟨R', rfl, hinner'⟩
      · rfl
      · injection hroot
        subst_vars
        rcases h.sharedLoanOriginsOrFresh.read hinner' with
          ⟨S, visS, γ, w, hsource, hbranches⟩ | hfresh
        · have hpath := huniq (.base rfl rfl)
            (.shrLoan rfl rfl hsource)
          simp at hpath
        · exact (hfresh hℓ).elim
    · rcases hread'.shrLoan_root_or_inner with
        ⟨rfl, hroot'⟩ | ⟨R', rfl, hinner'⟩
      · injection hroot'
        subst_vars
        rcases h.sharedLoanOriginsOrFresh.read hinner with
          ⟨S, visS, γ, w, hsource, hbranches⟩ | hfresh
        · have hpath := huniq (.shrLoan rfl rfl hsource)
            (.base rfl rfl)
          simp at hpath
        · exact (hfresh hℓ).elim
      · exact congrArg (fun S => .loan :: S)
          (htargetUnique hinner hinner')
  · intro huniq sourceId targetId hedge
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k β₀ β'₀ β β' τ_p_0 τ'_p_0 τ_p τ'_p
          current current' hread hread'
      have hpath := huniq
        (.shrLoan rfl rfl hread) (.shrLoan rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis β₀ β τ_p_0 τ_p current γ₀ γ τ_f τs houter hinner =>
        rcases houter.shrLoan_root_or_inner with
          ⟨hQ, hroot⟩ | ⟨S, rfl, houterInner⟩
        · subst Q
          simp at hroot
        · have hedgeInner : target.BorrowEdge sourceId targetId :=
            .mutLoan houterInner hinner
          cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
          | @mutLoan S T vis_s δ₀ δ σ_p_0 σ_p sourceCurrent
              ε₀ ε σ_f σs hsourceOuter hsourceInner =>
              exact .mutLoan (.shrLoan rfl rfl hsourceOuter)
                hsourceInner
          | @mutBorrow S T δ₀ ε₀ δ ε σ_p_0 θ_p_0 σ_p θ_p
              sourceCurrent sourceInner hsourceOuter hsourceInner =>
              exact .mutBorrow (.shrLoan rfl rfl hsourceOuter)
                hsourceInner
    | @mutBorrow Q R β₀ γ₀ β γ τ_p_0 τ'_p_0 τ_p τ'_p
        current inner houter hinner =>
        rcases houter.shrLoan_root_or_inner with
          ⟨hQ, hroot⟩ | ⟨S, rfl, houterInner⟩
        · subst Q
          simp at hroot
        · have hedgeInner : target.BorrowEdge sourceId targetId :=
            .mutBorrow houterInner hinner
          cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
          | @mutLoan S T vis_s δ₀ δ σ_p_0 σ_p sourceCurrent
              ε₀ ε σ_f σs hsourceOuter hsourceInner =>
              exact .mutLoan (.shrLoan rfl rfl hsourceOuter)
                hsourceInner
          | @mutBorrow S T δ₀ ε₀ δ ε σ_p_0 θ_p_0 σ_p θ_p
              sourceCurrent sourceInner hsourceOuter hsourceInner =>
              exact .mutBorrow (.shrLoan rfl rfl hsourceOuter)
                hsourceInner

end BorrowCheck.LLBCA

end
