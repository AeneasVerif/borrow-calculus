module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Read.mutBorrow_root_or_inner
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {current r : Value} {Q : PathElems}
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
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ'
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p source) τ →
      SharedSubtypeVT D Δ Γ'
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Ty},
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
        BC.Compat.mutBorrow (D := D) rfl rfl (BC.Compat.refl)
          (h.subtypeBack.toCompatRec hD h.targetWf.toBC h.targetWf.toBC_closed)
    exact BC.Compat.trans hsubCompat hsourceCompat
  cases hview with
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl
        (h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv => cases hv
  | var hv hτ hcontains => cases hv
  | mutBorrow hv hτ hle hpromise hinner =>
      injection hv
      subst_vars
      exact .mutBorrow rfl rfl hle hpromise
        (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdeadR hcompat =>
      exact .mutBorrowDeadRight hτ hdeadR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdeadR hcompat =>
      exact .shrBorrowDeadRight hτ hdeadR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p hΓΓ' hinner)
  | lit hv hτ => cases hv
  | tuple hv hτ hlen hcomponents => cases hv
  | deadMutBorrow hv hτ hle hp hc => cases hv
  | shrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrow hv hτ hle hshared => cases hv
  | adt hv hτ hshared => cases hv
  | cons hv hτ hshared hlen hfields => cases hv
  | mutLoan hv hle hmem hshared => cases hv
  | virtualMutLoan hv hle hmem hshared => cases hv
  | fakeMutLoan hv hτ hle hinner => cases hv
  | virtualMutLoanSkip hv hinner => cases hv
  | fakeMutLoanSkip hv hinner => cases hv
  | shrLoan hv hτ hinner => cases hv
  | box hv hτ hinner => cases hv
  | botBot hv hτ hc => cases hv
  | botEnter hv hinner => cases hv
  | deadMutBorrowEnter hv hinner => cases hv
  | deadShrBorrowEnter hv hinner => cases hv
  | cyclicMutBorrow hv hτ hle hp hc => cases hv
  | pinnedMutBorrow hv => cases hv
  | folded hv => cases hv
  | cyclicMutLoan hv hmem hshared => cases hv
  | shrLoanLeft hv hinner => cases hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | variants hv | consVariants hv | variantsAdt hv | variantsCons hv => cases hv
termination_by Γ' τ _ _ => sizeOf τ

theorem Value.EndTransform.mutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (h : Value.EndTransform D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) Λ source target)
    (τ_p_0 τ_p : BC.Ty)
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
    hiddenLive := h.hiddenLive
    /- `subtypeBack` is pinned at `∅`, so the contents' step back holds at BC's
       filter `filterLe Γ α ∅` as well as at LLBCα's `filterLe Γ (some α₀) ∅`. -/
    subtypeBack := by
      simpa only [Value.toBC] using
        BC.SubtypeM.mutBorrow rfl rfl (BC.LftLe.refl) (.refl)
          h.subtypeBack.of_empty_alpha
    sharedView := h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p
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
    pinnedMutBorrowTargets := Value.PinnedMutBorrowTargets.wrap (e := PathElem.deref)
      (by intro e'; cases e' with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      rfl (by intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]) h.pinnedMutBorrowTargets
    pinnedMutBorrowOrigins := Value.PinnedMutBorrowOrigins.wrap (e := PathElem.deref) rfl
      (by intro e'; cases e' with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true]) h.pinnedMutBorrowOrigins
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.mutBorrow ℓ α₀ α τ_p_0 τ_p target, π,
          .base hP rfl, fun hwf hHL => ⟨⟨Α, htargetWf⟩, h.hiddenLive hHL,
            fun hview => h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p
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
    | derefPinnedMutBorrow hv => cases hv
    | derefShrBorrow hv hloan hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | cyclicMutLoan hv hborrow hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | enterDeadMutBorrow hv hinner => cases hv
    | enterDeadShrBorrow hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
    | fieldVariants hv => cases hv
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
        rfl, .refl, .refl⟩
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

private theorem Read.pinnedMutBorrow_root_or_inner
    {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {current r : Value} {Q : PathElems}
    (hread : Read (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current) Q r) :
    (Q = [] ∧ r = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current) ∨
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

private theorem Value.EndTransform.pinnedMutBorrow_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p τ_c : BC.Ty) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ'
        (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c source) τ →
      SharedSubtypeVT D Δ Γ'
        (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D
        (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c source) σ →
      CompatType D
        (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c target) σ := by
    intro σ hsourceCompat
    simpa only [CompatType, Value.toBC] using hsourceCompat
  cases hview with
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (h.pinnedMutBorrow_sharedView ℓ α₀ τ_p_0 τ_p τ_c hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl
        (h.pinnedMutBorrow_sharedView ℓ α₀ τ_p_0 τ_p τ_c hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv => cases hv
  | var hv hτ hcontains => cases hv
  | pinnedMutBorrow hv hτ hle hpromise hinner =>
      injection hv
      subst_vars
      exact .pinnedMutBorrow rfl rfl hle hpromise
        (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.pinnedMutBorrow_sharedView ℓ α₀ τ_p_0 τ_p τ_c
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.pinnedMutBorrow_sharedView ℓ α₀ τ_p_0 τ_p τ_c hΓΓ' hinner)
  | lit hv hτ => cases hv
  | tuple hv hτ hlen hcomponents => cases hv
  | mutBorrow hv => cases hv
  | deadMutBorrow hv hτ hle hp hc => cases hv
  | shrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrow hv hτ hle hshared => cases hv
  | adt hv hτ hshared => cases hv
  | cons hv hτ hshared hlen hfields => cases hv
  | variants hv | consVariants hv | variantsAdt hv | variantsCons hv => cases hv
  | mutLoan hv hle hmem hshared => cases hv
  | virtualMutLoan hv hle hmem hshared => cases hv
  | fakeMutLoan hv hτ hle hinner => cases hv
  | virtualMutLoanSkip hv hinner => cases hv
  | fakeMutLoanSkip hv hinner => cases hv
  | shrLoan hv hτ hinner => cases hv
  | box hv hτ hinner => cases hv
  | botBot hv hτ hc => cases hv
  | botEnter hv hinner => cases hv
  | deadMutBorrowEnter hv hinner => cases hv
  | deadShrBorrowEnter hv hinner => cases hv
  | mutBorrowDeadRight hτ hd hcompat => exact .mutBorrowDeadRight hτ hd (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hd hcompat => exact .shrBorrowDeadRight hτ hd (hcompatTarget hcompat)
  | cyclicMutBorrow hv hτ hle hp hc => cases hv
  | folded hv => cases hv
  | cyclicMutLoan hv hmem hshared => cases hv
  | shrLoanLeft hv hinner => cases hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv => cases hv
termination_by Γ' τ _ _ => sizeOf τ

/-- An end-transform of the content of a pinned mutable borrow is an
    end-transform of the whole borrow. BC sees only `mut_borrow τ_p τ_c`, so
    `subtypeBack` is reflexivity; reads enter the content through `deref`, and
    a pinned borrow is never itself a mutable-borrow target or origin. -/
theorem Value.EndTransform.pinnedMutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (ℓ : LoanId) (α₀ : Lifetime)
    (h : Value.EndTransform D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) Λ source target)
    (τ_p_0 τ_p τ_c : BC.Ty)
    (hsourceWf :
      (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c source).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c target).WellFormed D Δ Γ Α true) :
    Value.EndTransform D Δ Γ Α Λ
      (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c source)
      (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c target) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    hiddenLive := h.hiddenLive
    subtypeBack := .reflOld (by simp [Value.toBC])
    sharedView := h.pinnedMutBorrow_sharedView ℓ α₀ τ_p_0 τ_p τ_c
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
    pinnedMutBorrowTargets :=
      Value.PinnedMutBorrowTargets.pinnedMutBorrow h.pinnedMutBorrowTargets h.subtypeBack
    pinnedMutBorrowOrigins := Value.PinnedMutBorrowOrigins.pinnedMutBorrow h.pinnedMutBorrowOrigins
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c target, π,
          .base hP rfl, fun hwf hHL => ⟨⟨Α, htargetWf⟩, h.hiddenLive hHL,
            fun hview => h.pinnedMutBorrow_sharedView ℓ α₀ τ_p_0 τ_p τ_c
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefPinnedMutBorrow hv hP hallow hinner =>
        injection hv
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeEval hinner hcap
        exact ⟨out', π',
          .derefPinnedMutBorrow rfl rfl hallow hinner', hpres⟩
    | derefMutBorrow hv => cases hv
    | derefMutBorrowDerefCapa hv => cases hv
    | derefBox hv hP hinner => cases hv
    | derefShrBorrow hv hloan hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | cyclicMutLoan hv hborrow hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | enterDeadMutBorrow hv hinner => cases hv
    | enterDeadShrBorrow hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
    | fieldVariants hv => cases hv
  · constructor
    intro Q vis k β₀ β τ_f τs hread
    rcases hread.pinnedMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R', vis', γ, τs', htarget, hbranches, hle, hsub⟩ :=
        h.mutLoanTargets.read hinner
      exact ⟨.deref :: R', vis', γ, τs',
        .pinnedMutBorrow rfl rfl htarget,
        by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q vis k β₀ β τ_f τs hread
    rcases hread.pinnedMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R₀, vis₀, γ, τs₀, hsource, hbranches, hle, hsub⟩ :=
        h.mutLoanOrigins.read hinner
      exact ⟨.deref :: R₀, vis₀, γ, τs₀,
        .pinnedMutBorrow rfl rfl hsource,
        by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q k β₀ β σ_p_0 σ_p current hread
    rcases hread.pinnedMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R', γ, σ'_p, current', htarget,
          htrace, hle, hpromise⟩ :=
        h.mutBorrowTargets.read hinner
      exact ⟨.deref :: R', γ, σ'_p, current',
        .pinnedMutBorrow rfl rfl htarget,
        by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q k β₀ β σ_p_0 σ_p current hread
    rcases hread.pinnedMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R₀, γ₀, γ, σ'_p, current',
          hsource, htrace⟩ :=
        h.mutBorrowOrigins.read hinner
      exact ⟨.deref :: R₀, γ₀, γ, σ'_p, current',
        .pinnedMutBorrow rfl rfl hsource,
        by simpa using htrace⟩
  · constructor
    intro Q visR k β inner hread husable
    rcases hread.pinnedMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R', visT, γ, inner', htarget, hbranches,
          hle, hview, hplace⟩ :=
        h.sharedLoanTargets.read hinner husable
      exact ⟨.deref :: R', visT, γ, inner',
        .pinnedMutBorrow rfl rfl htarget,
        by simpa using hbranches, hle, hview, hplace⟩
  · constructor
    intro Q visR k β inner hread
    rcases hread.pinnedMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · rcases h.sharedLoanOriginsOrFresh.read hinner with
        ⟨R₀, vis₀, γ, sourceInner, hsource, hbranches⟩ | hfresh
      · exact Or.inl ⟨.deref :: R₀, vis₀, γ, sourceInner,
          .pinnedMutBorrow rfl rfl hsource,
          by simpa using hbranches⟩
      · exact Or.inr hfresh
  · constructor
    intro Q k β₀ τ₀ β τ hread
    rcases hread.pinnedMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R₀, γ, σ, hsource, hbranches, hle, hsub⟩ :=
        h.sharedBorrowOrigins.read hinner
      exact ⟨.deref :: R₀, γ, σ,
        .pinnedMutBorrow rfl rfl hsource,
        by simpa using hbranches, hle, hsub⟩
  · intro huniq Q Q' visR visR' k β β' inner inner' hread hread'
    rcases hread.pinnedMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · rcases hread'.pinnedMutBorrow_root_or_inner with
        ⟨hQ', hroot'⟩ | ⟨R', rfl, hinner'⟩
      · subst Q'
        simp at hroot'
      · have hsourceUnique : source.SharedLoanUnique := by
          intro S S' visS visS' j γ γ' v v' hs hs'
          have hpath := huniq
            (.pinnedMutBorrow rfl rfl hs)
            (.pinnedMutBorrow rfl rfl hs')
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
        (.pinnedMutBorrow rfl rfl hread)
        (.pinnedMutBorrow rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis β₀ β σ_p_0 σ_p current
        γ₀ γ σ_f σs houter hinner =>
        rcases houter.pinnedMutBorrow_root_or_inner with
          ⟨rfl, hroot⟩ | ⟨S, rfl, houterInner⟩
        · simp at hroot
        · have hedgeInner : target.BorrowEdge sourceId targetId :=
            .mutLoan houterInner hinner
          cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
          | @mutLoan S T vis_s δ₀ δ θ_p_0 θ_p sourceCurrent
              ε₀ ε θ_f θs hsourceOuter hsourceInner =>
              exact .mutLoan
                (.pinnedMutBorrow rfl rfl hsourceOuter)
                hsourceInner
          | @mutBorrow S T δ₀ ε₀ δ ε θ_p_0 ρ_p_0 θ_p ρ_p
              sourceCurrent sourceInner hsourceOuter hsourceInner =>
              exact .mutBorrow
                (.pinnedMutBorrow rfl rfl hsourceOuter)
                hsourceInner
    | @mutBorrow Q R β₀ γ₀ β γ σ_p_0 σ'_p_0 σ_p σ'_p
        current inner houter hinner =>
        rcases houter.pinnedMutBorrow_root_or_inner with
          ⟨rfl, hroot⟩ | ⟨S, rfl, houterInner⟩
        · simp at hroot
        · have hedgeInner : target.BorrowEdge sourceId targetId :=
            .mutBorrow houterInner hinner
          cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
          | @mutLoan S T vis_s δ₀ δ θ_p_0 θ_p sourceCurrent
              ε₀ ε θ_f θs hsourceOuter hsourceInner =>
              exact .mutLoan
                (.pinnedMutBorrow rfl rfl hsourceOuter)
                hsourceInner
          | @mutBorrow S T δ₀ ε₀ δ ε θ_p_0 ρ_p_0 θ_p ρ_p
              sourceCurrent sourceInner hsourceOuter hsourceInner =>
              exact .mutBorrow
                (.pinnedMutBorrow rfl rfl hsourceOuter)
                hsourceInner

end BorrowCheck.LLBCA

end
