module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformMutBorrow
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformPair
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformSharedLoan
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackSharedWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.ReservedEndShell

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Read.box_inner
    {v : Value} {Q : PathElems} {r : Value}
    (hread : Read (.box v) Q r)
    (hroot : r ≠ .box v) :
    ∃ R, Q = .deref :: R ∧ Read v R r := by
  cases Q with
  | nil =>
      have heq := Read.det hread (.base rfl rfl)
      exact (hroot heq).elim
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ :=
        Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨R, rfl, hinner⟩
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
      | ifThenElse => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild

private theorem Value.EndTransform.box_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ S Α Λ source target) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (Value.box source) τ →
      SharedSubtypeVT D Δ Γ' S (Value.box target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.box source) σ →
      CompatType D (Value.box target) σ := by
    intro σ hsourceCompat
    have hsub :
        BC.Subtype D Δ.toBC Γ' Α (Value.box target).toBC
          (Value.box source).toBC := by
      simpa only [Value.toBC] using
        BC.Subtype.box rfl rfl (h.subtypeBack.mono hΓΓ')
    exact BC.Compat.trans
      (hsub.toCompat hD (by
        simpa only [Value.toBC] using
          BC.Value.WellFormed.box_iff.mpr h.targetWf.toBC)) hsourceCompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.box_sharedView hD hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.box_sharedView hD hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.box_sharedView hD hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.box_sharedView hD hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv => cases hv
  | cyclicMutBorrow hv hτ hle hp hc => cases hv
  | cyclicMutLoan hv hmem hshared => cases hv
  | var hv hτ hcontains => cases hv
  | box hv hτ hinner =>
      injection hv
      subst_vars
      exact .box rfl rfl (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.box_sharedView hD
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.box_sharedView hD hΓΓ' hinner)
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
  | virtualMutLoan hv hle hmem hshared => cases hv
  | fakeMutLoan hv hτ hle hinner => cases hv
  | virtualMutLoanSkip hv hinner => cases hv
  | fakeMutLoanSkip hv hinner => cases hv
  | shrLoan hv hτ hinner => cases hv
  | botBot hv hτ hc => cases hv
  | botEnter hv hinner => cases hv
  | shrLoanLeft hv hinner => cases hv
termination_by Γ' τ _ _ => sizeOf τ
private theorem Value.EndTransform.box {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ S Α Λ source target)
    (hsourceWf : (Value.box source).WellFormed D Δ Γ S Α true)
    (htargetWf : (Value.box target).WellFormed D Δ Γ S Α true) :
    Value.EndTransform D Δ Γ S Α Λ (.box source) (.box target) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := by
      simpa only [Value.toBC] using
        BC.Subtype.box rfl rfl h.subtypeBack
    sharedView := h.box_sharedView hD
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
        | field i => simp [Value.childAt] at hc
        | ifThenElse => simp [Value.childAt] at hc)
      (by
        intro e' u hc
        cases e' with
        | var => simp [Value.childAt] at hc
        | deref => simp_all [Value.childAt]
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | field i => simp [Value.childAt] at hc
        | ifThenElse => simp [Value.childAt] at hc)
      rfl rfl trivial trivial h.cyclicLinks
    reservedRecords := h.reservedRecords.wrap rfl rfl
    sharedLoanUnique := ?_
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | cyclicMutLoan hv hcyc hinner => cases hv
    | base hP hout =>
        subst out
        exact ⟨.box target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hview =>
              h.box_sharedView hD (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefBox hv hP hinner =>
        injection hv
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeEval hinner hcap
        exact ⟨out', π', .derefBox rfl rfl hinner', hpres⟩
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hPk hallow hinner => cases hv
    | enterDeadMutBorrow hv hallow hinner => cases hv
    | enterDeadShrBorrow hv hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
  · constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    obtain ⟨R, rfl, hinner⟩ := hread.box_inner (by simp)
    obtain ⟨R', vis', β, τs', htarget, hbranches, hle, hsub⟩ :=
      h.mutLoanTargets.read hinner
    exact ⟨.deref :: R', vis', β, τs',
      .derefBox rfl rfl htarget,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    obtain ⟨R, rfl, hinner⟩ := hread.box_inner (by simp)
    obtain ⟨R₀, vis₀, β, τs₀, hsource, hbranches, hle, hsub⟩ :=
      h.mutLoanOrigins.read hinner
    exact ⟨.deref :: R₀, vis₀, β, τs₀,
      .derefBox rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q ℓ α₀ α τ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.box_inner (by simp)
    obtain ⟨R', β, τ'_p, current', htarget,
        htrace, hle, hpromise⟩ :=
      h.mutBorrowTargets.read hinner
    exact ⟨.deref :: R', β, τ'_p, current',
      .derefBox rfl rfl htarget,
      by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ α₀ α τ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.box_inner (by simp)
    obtain ⟨R₀, β₀, β, σ_p, sourceCurrent,
        hsource, htrace⟩ :=
      h.mutBorrowOrigins.read hinner
    exact ⟨.deref :: R₀, β₀, β, σ_p, sourceCurrent,
      .derefBox rfl rfl hsource, by simpa using htrace⟩
  · constructor
    intro Q visIn ℓ α inner hread husable
    obtain ⟨R, rfl, hinner⟩ := hread.box_inner (by simp)
    obtain ⟨R', visT, β, inner', htarget, hbranches,
        hle, hview, hplace⟩ :=
      h.sharedLoanTargets.read hinner husable
    exact ⟨.deref :: R', visT, β, inner',
      .derefBox rfl rfl htarget,
      by simpa using hbranches, hle, hview, hplace⟩
  · constructor
    intro Q visIn ℓ α inner hread
    obtain ⟨R, rfl, hinner⟩ := hread.box_inner (by simp)
    rcases h.sharedLoanOriginsOrFresh.read hinner with
      ⟨R₀, visO, β, sourceInner, hsource, hbranches⟩ | hfresh
    · exact Or.inl ⟨.deref :: R₀, visO, β, sourceInner,
        .derefBox rfl rfl hsource, by simpa using hbranches⟩
    · exact Or.inr hfresh
  · constructor
    intro Q ℓ P α₀ τ₀ α τ hread
    obtain ⟨R, rfl, hinner⟩ := hread.box_inner (by simp)
    obtain ⟨R₀, β, σ, hsource, hbranches, hle, hsub⟩ :=
      h.sharedBorrowOrigins.read hinner
    exact ⟨.deref :: R₀, β, σ,
      .derefBox rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · intro huniq Q Q' visU visU' ℓ α α' inner inner' hread hread'
    obtain ⟨R, rfl, hinner⟩ := hread.box_inner (by simp)
    obtain ⟨R', rfl, hinner'⟩ := hread'.box_inner (by simp)
    have hsourceUnique : source.SharedLoanUnique := by
      intro S S' visS visS' k β β' v v' hs hs'
      have hpath := huniq
        (.derefBox rfl rfl hs) (.derefBox rfl rfl hs')
      injection hpath
    have htargetUnique : target.SharedLoanUnique :=
      h.sharedLoanUnique hsourceUnique
    exact congrArg (fun S => .deref :: S)
      (htargetUnique hinner hinner')
  · intro huniq ℓ ℓ' hedge
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k α₀ α'₀ α α' τ_p τ'_p
          current current' hread hread'
      have hpath := huniq
        (.derefBox rfl rfl hread)
        (.derefBox rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis α₀ α τ_p current
        β₀ β τ_f τs houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.box_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutLoan houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s γ₀ γ σ_p sourceCurrent
            δ₀ δ σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan (.derefBox rfl rfl hsourceOuter)
              hsourceInner
        | @mutBorrow S T γ₀ δ₀ γ δ σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow (.derefBox rfl rfl hsourceOuter)
              hsourceInner
    | @mutBorrow Q R α₀ β₀ α β τ_p τ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.box_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutBorrow houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s γ₀ γ σ_p sourceCurrent
            δ₀ δ σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan (.derefBox rfl rfl hsourceOuter)
              hsourceInner
        | @mutBorrow S T γ₀ δ₀ γ δ σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow (.derefBox rfl rfl hsourceOuter)
              hsourceInner

private theorem Read.deadShrBorrow_inner
    {α : Option Lifetime} {τ : BC.Value}
    {v : Value} {Q : PathElems} {r : Value}
    (hread : Read (.deadShrBorrow α τ (some v)) Q r)
    (hroot : r ≠ .deadShrBorrow α τ (some v)) :
    ∃ R, Q = .bot :: R ∧ Read v R r := by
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
      | loan => simp [Value.childAt] at hchild
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨R, rfl, hinner⟩
      | field i => simp [Value.childAt] at hchild
      | ifThenElse => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild

private theorem Value.EndTransform.deadShrBorrow_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ S Α Λ source target)
    (α : Option Lifetime) (τ_b : BC.Value) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S
        (Value.deadShrBorrow α τ_b (some source)) τ →
      SharedSubtypeVT D Δ Γ' S
        (Value.deadShrBorrow α τ_b (some target)) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D
        (Value.deadShrBorrow α τ_b (some source)) σ →
      CompatType D
        (Value.deadShrBorrow α τ_b (some target)) σ := by
    intro σ hsourceCompat
    simpa only [CompatType, Value.toBC] using hsourceCompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.deadShrBorrow_sharedView α τ_b hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.deadShrBorrow_sharedView α τ_b hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.deadShrBorrow_sharedView α τ_b hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.deadShrBorrow_sharedView α τ_b hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv => cases hv
  | cyclicMutBorrow hv hτ hle hp hc => cases hv
  | cyclicMutLoan hv hmem hshared => cases hv
  | var hv hτ hcontains => cases hv
  | deadShrBorrow hv hτ hle hshared hw =>
      injection hv
      subst_vars
      exact .deadShrBorrow rfl rfl hle hshared hw
  | deadShrBorrowSkip hv hinner =>
      rename_i α' τ' source'
      injection hv with hα hτ hsome
      injection hsome with hsource
      subst α'
      subst τ'
      subst source'
      exact .deadShrBorrowSkip rfl
        (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.deadShrBorrow_sharedView α τ_b
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.deadShrBorrow_sharedView α τ_b hΓΓ' hinner)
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
  | mutLoan hv hle hmem hshared => cases hv
  | virtualMutLoan hv hle hmem hshared => cases hv
  | fakeMutLoan hv hτ hle hinner => cases hv
  | virtualMutLoanSkip hv hinner => cases hv
  | fakeMutLoanSkip hv hinner => cases hv
  | shrLoan hv hτ hinner => cases hv
  | box hv hτ hinner => cases hv
  | botBot hv hτ hc => cases hv
  | botEnter hv hinner => cases hv
  | shrLoanLeft hv hinner => cases hv
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
private theorem Value.EndTransform.deadShrBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ S Α Λ source target)
    (α : Option Lifetime) (τ : BC.Value)
    (hsourceWf :
      (Value.deadShrBorrow α τ (some source)).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.deadShrBorrow α τ (some target)).WellFormed D Δ Γ S Α true) :
    Value.EndTransform D Δ Γ S Α Λ
      (.deadShrBorrow α τ (some source))
      (.deadShrBorrow α τ (some target)) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := .refl (by simp [Value.toBC])
    sharedView := h.deadShrBorrow_sharedView α τ
    placeEval := ?_
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    cyclicLinks := Value.CyclicLinksR.wrap (e := PathElem.bot)
      (by
        intro e' u hc
        cases e' with
        | var => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp_all [Value.childAt]
        | cycle => simp [Value.childAt] at hc
        | field i => simp [Value.childAt] at hc
        | ifThenElse => simp [Value.childAt] at hc)
      (by
        intro e' u hc
        cases e' with
        | var => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp_all [Value.childAt]
        | cycle => simp [Value.childAt] at hc
        | field i => simp [Value.childAt] at hc
        | ifThenElse => simp [Value.childAt] at hc)
      rfl rfl trivial trivial h.cyclicLinks
    reservedRecords := h.reservedRecords.wrap rfl rfl
    sharedLoanUnique := ?_
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | cyclicMutLoan hv hcyc hinner => cases hv
    | base hP hout =>
        subst out
        exact ⟨.deadShrBorrow α τ (some target), π,
          .base hP rfl, fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hview => h.deadShrBorrow_sharedView α τ
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterDeadShrBorrow hv hallow hinner =>
        rename_i α' τ' source'
        injection hv with hα hτ hsome
        injection hsome with hsource
        subst α'
        subst τ'
        subst source'
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeEval hinner hcap
        exact ⟨out', π',
          .enterDeadShrBorrow rfl hallow hinner', hpres⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hPk hallow hinner => cases hv
    | enterDeadMutBorrow hv hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
  · constructor
    intro Q vis ℓ α₀ β τ_f τs hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadShrBorrow_inner (by simp)
    obtain ⟨R', vis', γ, τs', htarget, hbranches, hle, hsub⟩ :=
      h.mutLoanTargets.read hinner
    exact ⟨.bot :: R', vis', γ, τs',
      .deadShrBorrow rfl rfl htarget,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q vis ℓ α₀ β τ_f τs hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadShrBorrow_inner (by simp)
    obtain ⟨R₀, vis₀, γ, τs₀, hsource, hbranches, hle, hsub⟩ :=
      h.mutLoanOrigins.read hinner
    exact ⟨.bot :: R₀, vis₀, γ, τs₀,
      .deadShrBorrow rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q ℓ α₀ β τ_p current hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadShrBorrow_inner (by simp)
    obtain ⟨R', γ, τ'_p, current', htarget,
        htrace, hle, hpromise⟩ :=
      h.mutBorrowTargets.read hinner
    exact ⟨.bot :: R', γ, τ'_p, current',
      .deadShrBorrow rfl rfl htarget,
      by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ α₀ β τ_p current hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadShrBorrow_inner (by simp)
    obtain ⟨R₀, γ₀, γ, σ_p, sourceCurrent,
        hsource, htrace⟩ :=
      h.mutBorrowOrigins.read hinner
    exact ⟨.bot :: R₀, γ₀, γ, σ_p, sourceCurrent,
      .deadShrBorrow rfl rfl hsource,
      by simpa using htrace⟩
  · constructor
    intro Q visIn ℓ β inner hread husable
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadShrBorrow_inner (by simp)
    obtain ⟨R', visT, γ, inner', htarget, hbranches,
        hle, hview, hplace⟩ :=
      h.sharedLoanTargets.read hinner husable
    exact ⟨.bot :: R', visT, γ, inner',
      .deadShrBorrow rfl rfl htarget,
      by simpa using hbranches, hle, hview, hplace⟩
  · constructor
    intro Q visIn ℓ β inner hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadShrBorrow_inner (by simp)
    rcases h.sharedLoanOriginsOrFresh.read hinner with
      ⟨R₀, visO, γ, sourceInner, hsource, hbranches⟩ | hfresh
    · exact Or.inl ⟨.bot :: R₀, visO, γ, sourceInner,
        .deadShrBorrow rfl rfl hsource,
        by simpa using hbranches⟩
    · exact Or.inr hfresh
  · constructor
    intro Q ℓ P α₀ τ₀ β τ' hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadShrBorrow_inner (by simp)
    obtain ⟨R₀, γ, σ, hsource, hbranches, hle, hsub⟩ :=
      h.sharedBorrowOrigins.read hinner
    exact ⟨.bot :: R₀, γ, σ,
      .deadShrBorrow rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · intro huniq Q Q' visU visU' ℓ β β' inner inner' hread hread'
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadShrBorrow_inner (by simp)
    obtain ⟨R', rfl, hinner'⟩ :=
      hread'.deadShrBorrow_inner (by simp)
    have hsourceUnique : source.SharedLoanUnique := by
      intro S S' visS visS' k γ γ' v v' hs hs'
      have hpath := huniq
        (.deadShrBorrow rfl rfl hs)
        (.deadShrBorrow rfl rfl hs')
      injection hpath
    have htargetUnique : target.SharedLoanUnique :=
      h.sharedLoanUnique hsourceUnique
    exact congrArg (fun S => .bot :: S)
      (htargetUnique hinner hinner')
  · intro huniq ℓ ℓ' hedge
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k α₀ α'₀ β β' τ_p τ'_p
          current current' hread hread'
      have hpath := huniq
        (.deadShrBorrow rfl rfl hread)
        (.deadShrBorrow rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis α₀ β τ_p current
        γ₀ γ τ_f τs houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.deadShrBorrow_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutLoan houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ σ_p sourceCurrent
            ε₀ ε σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.deadShrBorrow rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow
              (.deadShrBorrow rfl rfl hsourceOuter) hsourceInner
    | @mutBorrow Q R α₀ β₀ β γ τ_p τ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.deadShrBorrow_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutBorrow houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ σ_p sourceCurrent
            ε₀ ε σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.deadShrBorrow rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow
              (.deadShrBorrow rfl rfl hsourceOuter) hsourceInner

private theorem Read.fakeMutLoan_inner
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
      | field i => simp [Value.childAt] at hchild
      | ifThenElse => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild

private theorem Value.EndTransform.fakeMutLoan_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ S Α Λ source target)
    (α : Option Lifetime) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (Value.fakeMutLoan α source) τ →
      SharedSubtypeVT D Δ Γ' S (Value.fakeMutLoan α target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.fakeMutLoan α source) σ →
      CompatType D (Value.fakeMutLoan α target) σ := by
    intro σ hsourceCompat
    have hsub :
        BC.Subtype D Δ.toBC Γ' Α (Value.fakeMutLoan α target).toBC
          (Value.fakeMutLoan α source).toBC := by
      simpa only [Value.toBC] using
        BC.Subtype.mutLoan rfl rfl (.refl rfl)
          (h.subtypeBack.mono hΓΓ')
    exact BC.Compat.trans
      (hsub.toCompat hD (by
        simpa only [Value.toBC] using
          BC.Value.WellFormed.mutLoan_iff.mpr h.targetWf.toBC)) hsourceCompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.fakeMutLoan_sharedView hD α hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.fakeMutLoan_sharedView hD α hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.fakeMutLoan_sharedView hD α hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.fakeMutLoan_sharedView hD α hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv => cases hv
  | cyclicMutBorrow hv hτ hle hp hc => cases hv
  | cyclicMutLoan hv hmem hshared => cases hv
  | var hv hτ hcontains => cases hv
  | fakeMutLoan hv hτ hle hinner =>
      injection hv
      subst_vars
      exact .fakeMutLoan rfl rfl hle
        (h.sharedView hΓΓ' hinner)
  | fakeMutLoanSkip hv hinner =>
      injection hv
      subst_vars
      exact .fakeMutLoanSkip rfl
        (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.fakeMutLoan_sharedView hD α
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.fakeMutLoan_sharedView hD α hΓΓ' hinner)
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
  | virtualMutLoan hv hle hmem hshared => cases hv
  | virtualMutLoanSkip hv hinner => cases hv
  | shrLoan hv hτ hinner => cases hv
  | box hv hτ hinner => cases hv
  | botBot hv hτ hc => cases hv
  | botEnter hv hinner => cases hv
  | shrLoanLeft hv hinner => cases hv
termination_by Γ' τ _ _ => sizeOf τ
private theorem Value.EndTransform.fakeMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ S Α Λ source target)
    (α : Option Lifetime)
    (hsourceWf : (Value.fakeMutLoan α source).WellFormed D Δ Γ S Α true)
    (htargetWf : (Value.fakeMutLoan α target).WellFormed D Δ Γ S Α true) :
    Value.EndTransform D Δ Γ S Α Λ
      (.fakeMutLoan α source) (.fakeMutLoan α target) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := by
      simpa only [Value.toBC] using
        BC.Subtype.mutLoan rfl rfl (.refl rfl) h.subtypeBack
    sharedView := h.fakeMutLoan_sharedView hD α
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
        | field i => simp [Value.childAt] at hc
        | ifThenElse => simp [Value.childAt] at hc)
      (by
        intro e' u hc
        cases e' with
        | var => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp_all [Value.childAt]
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | field i => simp [Value.childAt] at hc
        | ifThenElse => simp [Value.childAt] at hc)
      rfl rfl trivial trivial h.cyclicLinks
    reservedRecords := h.reservedRecords.wrap rfl rfl
    sharedLoanUnique := ?_
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | cyclicMutLoan hv hcyc hinner => cases hv
    | base hP hout =>
        subst out
        exact ⟨.fakeMutLoan α target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hview => h.fakeMutLoan_sharedView hD α
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterFakeMutLoan hv hinner =>
        injection hv
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeEval hinner hcap
        exact ⟨out', π', .enterFakeMutLoan rfl hinner', hpres⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hPk hallow hinner => cases hv
    | enterDeadMutBorrow hv hallow hinner => cases hv
    | enterDeadShrBorrow hv hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
  · constructor
    intro Q vis ℓ α₀ β τ_f τs hread
    obtain ⟨R, rfl, hinner⟩ := hread.fakeMutLoan_inner (by simp)
    obtain ⟨R', vis', γ, τs', htarget, hbranches, hle, hsub⟩ :=
      h.mutLoanTargets.read hinner
    exact ⟨.loan :: R', vis', γ, τs',
      .fakeMutLoan rfl rfl htarget,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q vis ℓ α₀ β τ_f τs hread
    obtain ⟨R, rfl, hinner⟩ := hread.fakeMutLoan_inner (by simp)
    obtain ⟨R₀, vis₀, γ, τs₀, hsource, hbranches, hle, hsub⟩ :=
      h.mutLoanOrigins.read hinner
    exact ⟨.loan :: R₀, vis₀, γ, τs₀,
      .fakeMutLoan rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q ℓ α₀ β τ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.fakeMutLoan_inner (by simp)
    obtain ⟨R', γ, τ'_p, current', htarget,
        htrace, hle, hpromise⟩ :=
      h.mutBorrowTargets.read hinner
    exact ⟨.loan :: R', γ, τ'_p, current',
      .fakeMutLoan rfl rfl htarget,
      by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ α₀ β τ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.fakeMutLoan_inner (by simp)
    obtain ⟨R₀, γ₀, γ, σ_p, sourceCurrent,
        hsource, htrace⟩ :=
      h.mutBorrowOrigins.read hinner
    exact ⟨.loan :: R₀, γ₀, γ, σ_p, sourceCurrent,
      .fakeMutLoan rfl rfl hsource, by simpa using htrace⟩
  · constructor
    intro Q visIn ℓ β inner hread husable
    obtain ⟨R, rfl, hinner⟩ := hread.fakeMutLoan_inner (by simp)
    obtain ⟨R', visT, γ, inner', htarget, hbranches,
        hle, hview, hplace⟩ :=
      h.sharedLoanTargets.read hinner husable
    exact ⟨.loan :: R', visT, γ, inner',
      .fakeMutLoan rfl rfl htarget,
      by simpa using hbranches, hle, hview, hplace⟩
  · constructor
    intro Q visIn ℓ β inner hread
    obtain ⟨R, rfl, hinner⟩ := hread.fakeMutLoan_inner (by simp)
    rcases h.sharedLoanOriginsOrFresh.read hinner with
      ⟨R₀, visO, γ, sourceInner, hsource, hbranches⟩ | hfresh
    · exact Or.inl ⟨.loan :: R₀, visO, γ, sourceInner,
        .fakeMutLoan rfl rfl hsource, by simpa using hbranches⟩
    · exact Or.inr hfresh
  · constructor
    intro Q ℓ P α₀ τ₀ β τ hread
    obtain ⟨R, rfl, hinner⟩ := hread.fakeMutLoan_inner (by simp)
    obtain ⟨R₀, γ, σ, hsource, hbranches, hle, hsub⟩ :=
      h.sharedBorrowOrigins.read hinner
    exact ⟨.loan :: R₀, γ, σ,
      .fakeMutLoan rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · intro huniq Q Q' visU visU' ℓ β β' inner inner' hread hread'
    obtain ⟨R, rfl, hinner⟩ := hread.fakeMutLoan_inner (by simp)
    obtain ⟨R', rfl, hinner'⟩ := hread'.fakeMutLoan_inner (by simp)
    have hsourceUnique : source.SharedLoanUnique := by
      intro S S' visS visS' k γ γ' v v' hs hs'
      have hpath := huniq
        (.fakeMutLoan rfl rfl hs)
        (.fakeMutLoan rfl rfl hs')
      injection hpath
    have htargetUnique : target.SharedLoanUnique :=
      h.sharedLoanUnique hsourceUnique
    exact congrArg (fun S => .loan :: S)
      (htargetUnique hinner hinner')
  · intro huniq ℓ ℓ' hedge
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k α₀ α'₀ β β' τ_p τ'_p
          current current' hread hread'
      have hpath := huniq
        (.fakeMutLoan rfl rfl hread)
        (.fakeMutLoan rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis α₀ β τ_p current
        γ₀ γ τ_f τs houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.fakeMutLoan_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutLoan houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ σ_p sourceCurrent
            ε₀ ε σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.fakeMutLoan rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow
              (.fakeMutLoan rfl rfl hsourceOuter) hsourceInner
    | @mutBorrow Q R α₀ β₀ β γ τ_p τ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.fakeMutLoan_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutBorrow houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ σ_p sourceCurrent
            ε₀ ε σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.fakeMutLoan rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow
              (.fakeMutLoan rfl rfl hsourceOuter) hsourceInner

private theorem Read.virtualMutLoan_inner
    {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    {Q : PathElems} {r : Value}
    (hread : Read (.virtualMutLoan α₀ α v τ_f τs) Q r)
    (hroot : r ≠ .virtualMutLoan α₀ α v τ_f τs) :
    ∃ R, Q = .loan :: R ∧ Read v R r := by
  cases Q with
  | nil =>
      have heq := Read.det hread (.base rfl rfl)
      exact (hroot heq).elim
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ := Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨R, rfl, hinner⟩
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
      | ifThenElse => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild

private theorem Value.EndTransform.virtualMutLoan_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ S Α Λ source target)
    (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S
        (.virtualMutLoan α₀ α source τ_f τs) τ →
      SharedSubtypeVT D Δ Γ' S
        (.virtualMutLoan α₀ α target τ_f τs) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D
        (Value.virtualMutLoan α₀ α source τ_f τs) σ →
      CompatType D
        (Value.virtualMutLoan α₀ α target τ_f τs) σ := by
    intro σ hsourceCompat
    simpa only [CompatType, Value.toBC] using hsourceCompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.virtualMutLoan_sharedView α₀ α τ_f τs hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.virtualMutLoan_sharedView α₀ α τ_f τs hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.virtualMutLoan_sharedView α₀ α τ_f τs hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.virtualMutLoan_sharedView α₀ α τ_f τs hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv => cases hv
  | cyclicMutBorrow hv hτ hle hp hc => cases hv
  | cyclicMutLoan hv hmem hshared => cases hv
  | var hv hτ hcontains => cases hv
  | virtualMutLoan hv hle hmem hshared hw =>
      injection hv
      subst_vars
      exact .virtualMutLoan rfl hle hmem hshared hw
  | virtualMutLoanSkip hv hinner =>
      injection hv
      subst_vars
      exact .virtualMutLoanSkip rfl
        (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.virtualMutLoan_sharedView α₀ α τ_f τs
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.virtualMutLoan_sharedView α₀ α τ_f τs hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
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
  | shrLoanLeft hv hinner => cases hv
termination_by Γ' τ _ _ => sizeOf τ
private theorem Value.EndTransform.virtualMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ S Α Λ source target)
    (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.virtualMutLoan α₀ α target τ_f τs).WellFormed D Δ Γ S Α true) :
    Value.EndTransform D Δ Γ S Α Λ
      (.virtualMutLoan α₀ α source τ_f τs)
      (.virtualMutLoan α₀ α target τ_f τs) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := .refl (by simp [Value.toBC])
    sharedView := h.virtualMutLoan_sharedView α₀ α τ_f τs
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
        | field i => simp [Value.childAt] at hc
        | ifThenElse => simp [Value.childAt] at hc)
      (by
        intro e' u hc
        cases e' with
        | var => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp_all [Value.childAt]
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | field i => simp [Value.childAt] at hc
        | ifThenElse => simp [Value.childAt] at hc)
      rfl rfl trivial trivial h.cyclicLinks
    reservedRecords := h.reservedRecords.wrap rfl rfl
    sharedLoanUnique := ?_
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | cyclicMutLoan hv hcyc hinner => cases hv
    | base hP hout =>
        subst out
        exact ⟨.virtualMutLoan α₀ α target τ_f τs, π,
          .base hP rfl, fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hview => h.virtualMutLoan_sharedView
              α₀ α τ_f τs (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterVirtualMutLoan hv hallow hinner =>
        injection hv
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeEval hinner hcap
        exact ⟨out', π',
          .enterVirtualMutLoan rfl hallow hinner', hpres⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hPk hallow hinner => cases hv
    | enterDeadMutBorrow hv hallow hinner => cases hv
    | enterDeadShrBorrow hv hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
  · constructor
    intro Q vis ℓ β₀ β σ_f σs hread
    obtain ⟨R, rfl, hinner⟩ := hread.virtualMutLoan_inner (by simp)
    obtain ⟨R', vis', γ, σs', htarget, hbranches, hle, hsub⟩ :=
      h.mutLoanTargets.read hinner
    exact ⟨.loan :: R', vis', γ, σs',
      .virtualMutLoan rfl rfl htarget,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q vis ℓ β₀ β σ_f σs hread
    obtain ⟨R, rfl, hinner⟩ := hread.virtualMutLoan_inner (by simp)
    obtain ⟨R₀, vis₀, γ, σs₀, hsource, hbranches, hle, hsub⟩ :=
      h.mutLoanOrigins.read hinner
    exact ⟨.loan :: R₀, vis₀, γ, σs₀,
      .virtualMutLoan rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q ℓ β₀ β σ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.virtualMutLoan_inner (by simp)
    obtain ⟨R', γ, σ'_p, current', htarget,
        htrace, hle, hpromise⟩ :=
      h.mutBorrowTargets.read hinner
    exact ⟨.loan :: R', γ, σ'_p, current',
      .virtualMutLoan rfl rfl htarget,
      by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ β₀ β σ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.virtualMutLoan_inner (by simp)
    obtain ⟨R₀, γ₀, γ, σ'_p, current',
        hsource, htrace⟩ :=
      h.mutBorrowOrigins.read hinner
    exact ⟨.loan :: R₀, γ₀, γ, σ'_p, current',
      .virtualMutLoan rfl rfl hsource, by simpa using htrace⟩
  · constructor
    intro Q visIn ℓ β inner hread husable
    obtain ⟨R, rfl, hinner⟩ := hread.virtualMutLoan_inner (by simp)
    obtain ⟨R', visT, γ, inner', htarget, hbranches,
        hle, hview, hplace⟩ :=
      h.sharedLoanTargets.read hinner husable
    exact ⟨.loan :: R', visT, γ, inner',
      .virtualMutLoan rfl rfl htarget,
      by simpa using hbranches, hle, hview, hplace⟩
  · constructor
    intro Q visIn ℓ β inner hread
    obtain ⟨R, rfl, hinner⟩ := hread.virtualMutLoan_inner (by simp)
    rcases h.sharedLoanOriginsOrFresh.read hinner with
      ⟨R₀, visO, γ, sourceInner, hsource, hbranches⟩ | hfresh
    · exact Or.inl ⟨.loan :: R₀, visO, γ, sourceInner,
        .virtualMutLoan rfl rfl hsource, by simpa using hbranches⟩
    · exact Or.inr hfresh
  · constructor
    intro Q ℓ P β₀ τ₀ β τ hread
    obtain ⟨R, rfl, hinner⟩ := hread.virtualMutLoan_inner (by simp)
    obtain ⟨R₀, γ, σ, hsource, hbranches, hle, hsub⟩ :=
      h.sharedBorrowOrigins.read hinner
    exact ⟨.loan :: R₀, γ, σ,
      .virtualMutLoan rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · intro huniq Q Q' visU visU' ℓ β β' inner inner' hread hread'
    obtain ⟨R, rfl, hinner⟩ := hread.virtualMutLoan_inner (by simp)
    obtain ⟨R', rfl, hinner'⟩ := hread'.virtualMutLoan_inner (by simp)
    have hsourceUnique : source.SharedLoanUnique := by
      intro S S' visS visS' k γ γ' v v' hs hs'
      have hpath := huniq
        (.virtualMutLoan rfl rfl hs)
        (.virtualMutLoan rfl rfl hs')
      injection hpath
    have htargetUnique : target.SharedLoanUnique :=
      h.sharedLoanUnique hsourceUnique
    exact congrArg (fun S => .loan :: S)
      (htargetUnique hinner hinner')
  · intro huniq ℓ ℓ' hedge
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k β₀ β'₀ β β' σ_p σ'_p
          current current' hread hread'
      have hpath := huniq
        (.virtualMutLoan rfl rfl hread)
        (.virtualMutLoan rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis β₀ β σ_p current
        γ₀ γ σ_f σs houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.virtualMutLoan_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutLoan houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ θ_p sourceCurrent
            ε₀ ε θ_f θs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.virtualMutLoan rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε θ_p ρ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow
              (.virtualMutLoan rfl rfl hsourceOuter) hsourceInner
    | @mutBorrow Q R β₀ γ₀ β γ σ_p σ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.virtualMutLoan_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutBorrow houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ θ_p sourceCurrent
            ε₀ ε θ_f θs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.virtualMutLoan rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε θ_p ρ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow
              (.virtualMutLoan rfl rfl hsourceOuter) hsourceInner

private theorem Read.bot_inner
    {v : Value} {τ : BC.Value} {Q : PathElems} {r : Value}
    (hread : Read (.bot (some v) τ) Q r)
    (hroot : r ≠ .bot (some v) τ) :
    ∃ R, Q = .bot :: R ∧ Read v R r := by
  cases Q with
  | nil =>
      have heq := Read.det hread (.base rfl rfl)
      exact (hroot heq).elim
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ := Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨R, rfl, hinner⟩
      | field i => simp [Value.childAt] at hchild
      | ifThenElse => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild

private theorem Value.EndTransform.bot_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ S Α Λ source target) (τ_b : BC.Value) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (Value.bot (some source) τ_b) τ →
      SharedSubtypeVT D Δ Γ' S (Value.bot (some target) τ_b) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.bot (some source) τ_b) σ →
      CompatType D (Value.bot (some target) τ_b) σ := by
    intro σ hsourceCompat
    simpa only [CompatType, Value.toBC] using hsourceCompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.bot_sharedView τ_b hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.bot_sharedView τ_b hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.bot_sharedView τ_b hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.bot_sharedView τ_b hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv => cases hv
  | cyclicMutBorrow hv hτ hle hp hc => cases hv
  | cyclicMutLoan hv hmem hshared => cases hv
  | var hv hτ hcontains => cases hv
  | botBot hv hτ hcompat =>
      injection hv
      subst_vars
      exact .botBot rfl rfl hcompat
  | botEnter hv hinner =>
      rename_i source' τ'
      injection hv with hsome hτ
      injection hsome with hsource
      subst source'
      subst τ'
      exact .botEnter rfl (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.bot_sharedView τ_b
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.bot_sharedView τ_b hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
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
  | virtualMutLoan hv hle hmem hshared => cases hv
  | fakeMutLoan hv hτ hle hinner => cases hv
  | virtualMutLoanSkip hv hinner => cases hv
  | fakeMutLoanSkip hv hinner => cases hv
  | shrLoan hv hτ hinner => cases hv
  | box hv hτ hinner => cases hv
  | shrLoanLeft hv hinner => cases hv
termination_by Γ' τ _ _ => sizeOf τ
private theorem Value.EndTransform.bot {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ S Α Λ source target) (τ : BC.Value)
    (hsourceWf : (Value.bot (some source) τ).WellFormed D Δ Γ S Α true)
    (htargetWf : (Value.bot (some target) τ).WellFormed D Δ Γ S Α true) :
    Value.EndTransform D Δ Γ S Α Λ
      (.bot (some source) τ) (.bot (some target) τ) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := .refl (by simp [Value.toBC])
    sharedView := h.bot_sharedView τ
    placeEval := ?_
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    cyclicLinks := Value.CyclicLinksR.wrap (e := PathElem.bot)
      (by
        intro e' u hc
        cases e' with
        | var => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp_all [Value.childAt]
        | cycle => simp [Value.childAt] at hc
        | field i => simp [Value.childAt] at hc
        | ifThenElse => simp [Value.childAt] at hc)
      (by
        intro e' u hc
        cases e' with
        | var => simp [Value.childAt] at hc
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp_all [Value.childAt]
        | cycle => simp [Value.childAt] at hc
        | field i => simp [Value.childAt] at hc
        | ifThenElse => simp [Value.childAt] at hc)
      rfl rfl trivial trivial h.cyclicLinks
    reservedRecords := h.reservedRecords.wrap rfl rfl
    sharedLoanUnique := ?_
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | cyclicMutLoan hv hcyc hinner => cases hv
    | base hP hout =>
        subst out
        exact ⟨.bot (some target) τ, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩, fun hview =>
            h.bot_sharedView τ (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterVirtualBottom hv hinner =>
        rename_i source' τ'
        injection hv with hsome hτ
        injection hsome with hsource
        subst source'
        subst τ'
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeEval hinner hcap
        exact ⟨out', π', .enterVirtualBottom rfl hinner', hpres⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hPk hallow hinner => cases hv
    | enterDeadMutBorrow hv hallow hinner => cases hv
    | enterDeadShrBorrow hv hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
  · constructor
    intro Q vis ℓ α₀ β τ_f τs hread
    obtain ⟨R, rfl, hinner⟩ := hread.bot_inner (by simp)
    obtain ⟨R', vis', γ, τs', htarget, hbranches, hle, hsub⟩ :=
      h.mutLoanTargets.read hinner
    exact ⟨.bot :: R', vis', γ, τs', .bot rfl rfl htarget,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q vis ℓ α₀ β τ_f τs hread
    obtain ⟨R, rfl, hinner⟩ := hread.bot_inner (by simp)
    obtain ⟨R₀, vis₀, γ, τs₀, hsource, hbranches, hle, hsub⟩ :=
      h.mutLoanOrigins.read hinner
    exact ⟨.bot :: R₀, vis₀, γ, τs₀, .bot rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q ℓ α₀ β τ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.bot_inner (by simp)
    obtain ⟨R', γ, τ'_p, current', htarget,
        htrace, hle, hpromise⟩ := h.mutBorrowTargets.read hinner
    exact ⟨.bot :: R', γ, τ'_p, current', .bot rfl rfl htarget,
      by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ α₀ β τ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.bot_inner (by simp)
    obtain ⟨R₀, γ₀, γ, σ_p, sourceCurrent,
        hsource, htrace⟩ := h.mutBorrowOrigins.read hinner
    exact ⟨.bot :: R₀, γ₀, γ, σ_p, sourceCurrent,
      .bot rfl rfl hsource, by simpa using htrace⟩
  · constructor
    intro Q visIn ℓ β inner hread husable
    obtain ⟨R, rfl, hinner⟩ := hread.bot_inner (by simp)
    obtain ⟨R', visT, γ, inner', htarget, hbranches,
        hle, hview, hplace⟩ := h.sharedLoanTargets.read hinner husable
    exact ⟨.bot :: R', visT, γ, inner', .bot rfl rfl htarget,
      by simpa using hbranches, hle, hview, hplace⟩
  · constructor
    intro Q visIn ℓ β inner hread
    obtain ⟨R, rfl, hinner⟩ := hread.bot_inner (by simp)
    rcases h.sharedLoanOriginsOrFresh.read hinner with
      ⟨R₀, visO, γ, sourceInner, hsource, hbranches⟩ | hfresh
    · exact Or.inl ⟨.bot :: R₀, visO, γ, sourceInner,
        .bot rfl rfl hsource, by simpa using hbranches⟩
    · exact Or.inr hfresh
  · constructor
    intro Q ℓ P α₀ τ₀ β τ' hread
    obtain ⟨R, rfl, hinner⟩ := hread.bot_inner (by simp)
    obtain ⟨R₀, γ, σ, hsource, hbranches, hle, hsub⟩ :=
      h.sharedBorrowOrigins.read hinner
    exact ⟨.bot :: R₀, γ, σ, .bot rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · intro huniq Q Q' visU visU' ℓ β β' inner inner' hread hread'
    obtain ⟨R, rfl, hinner⟩ := hread.bot_inner (by simp)
    obtain ⟨R', rfl, hinner'⟩ := hread'.bot_inner (by simp)
    have hsourceUnique : source.SharedLoanUnique := by
      intro S S' visS visS' k γ γ' v v' hs hs'
      have hpath := huniq (.bot rfl rfl hs) (.bot rfl rfl hs')
      injection hpath
    have htargetUnique : target.SharedLoanUnique :=
      h.sharedLoanUnique hsourceUnique
    exact congrArg (fun S => .bot :: S)
      (htargetUnique hinner hinner')
  · intro huniq ℓ ℓ' hedge
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k α₀ α'₀ β β' τ_p τ'_p
          current current' hread hread'
      have hpath := huniq (.bot rfl rfl hread) (.bot rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis α₀ β τ_p current γ₀ γ τ_f τs houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ := houter.bot_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutLoan houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ σ_p sourceCurrent
            ε₀ ε σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan (.bot rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow (.bot rfl rfl hsourceOuter) hsourceInner
    | @mutBorrow Q R α₀ β₀ β γ τ_p τ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ := houter.bot_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutBorrow houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ σ_p sourceCurrent
            ε₀ ε σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan (.bot rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow (.bot rfl rfl hsourceOuter) hsourceInner

private theorem Read.var_inner
    {name : String} {v r : Value} {Q : PathElems}
    (hread : Read (.var name v) Q r)
    (hroot : r ≠ .var name v) :
    ∃ R, Q = .var :: R ∧ Read v R r := by
  cases Q with
  | nil =>
      have heq := Read.det hread (.base rfl rfl)
      exact (hroot heq).elim
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ := Read.cons_iff.mp hread
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨R, rfl, hinner⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
      | ifThenElse => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild

private theorem Value.EndTransform.var {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} (name : String)
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ S Α Λ source target)
    (hsourceWf : (Value.var name source).WellFormed D Δ Γ S Α true)
    (htargetWf : (Value.var name target).WellFormed D Δ Γ S Α true) :
    Value.EndTransform D Δ Γ S Α Λ
      (.var name source) (.var name target) := by
  have hshared :=
    (h.toSharedTransform hD).var hD name hsourceWf htargetWf
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := .refl (by simp only [Value.toBC])
    sharedView := hshared.sharedView
    placeEval := ?_
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    cyclicLinks := Value.CyclicLinksR.wrap (e := PathElem.var)
      (by
        intro e' u hc
        cases e' with
        | var => simp_all [Value.childAt]
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | field i => simp [Value.childAt] at hc
        | ifThenElse => simp [Value.childAt] at hc)
      (by
        intro e' u hc
        cases e' with
        | var => simp_all [Value.childAt]
        | deref => simp [Value.childAt] at hc
        | loan => simp [Value.childAt] at hc
        | bot => simp [Value.childAt] at hc
        | cycle => simp [Value.childAt] at hc
        | field i => simp [Value.childAt] at hc
        | ifThenElse => simp [Value.childAt] at hc)
      rfl rfl trivial trivial h.cyclicLinks
    reservedRecords := h.reservedRecords.wrap rfl rfl
    sharedLoanUnique := ?_
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | cyclicMutLoan hv hcyc hinner => cases hv
    | base hP hout =>
        subst out
        exact ⟨.var name target, π, .base hP rfl,
          fun _ => ⟨⟨Α, htargetWf⟩,
            hshared.sharedView (BC.Ctx.Le.refl Γ)⟩⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hPk hallow hinner => cases hv
    | enterDeadMutBorrow hv hallow hinner => cases hv
    | enterDeadShrBorrow hv hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
  · constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    obtain ⟨R, rfl, hinner⟩ := hread.var_inner (by simp)
    obtain ⟨R', vis', β, τs', htarget, hbranches, hle, hsub⟩ :=
      h.mutLoanTargets.read hinner
    exact ⟨.var :: R', vis', β, τs', .var rfl rfl htarget,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    obtain ⟨R, rfl, hinner⟩ := hread.var_inner (by simp)
    obtain ⟨R₀, vis₀, β, τs₀, hsource, hbranches, hle, hsub⟩ :=
      h.mutLoanOrigins.read hinner
    exact ⟨.var :: R₀, vis₀, β, τs₀, .var rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q ℓ α₀ α τ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.var_inner (by simp)
    obtain ⟨R', β, τ'_p, current', htarget,
        htrace, hle, hpromise⟩ :=
      h.mutBorrowTargets.read hinner
    exact ⟨.var :: R', β, τ'_p, current',
      .var rfl rfl htarget, by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ α₀ α τ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.var_inner (by simp)
    obtain ⟨R₀, β₀, β, σ_p, sourceCurrent,
        hsource, htrace⟩ :=
      h.mutBorrowOrigins.read hinner
    exact ⟨.var :: R₀, β₀, β, σ_p, sourceCurrent,
      .var rfl rfl hsource, by simpa using htrace⟩
  · constructor
    intro Q visIn ℓ α inner hread husable
    obtain ⟨R, rfl, hinner⟩ := hread.var_inner (by simp)
    obtain ⟨R', visT, β, inner', htarget, hbranches,
        hle, hview, hplace⟩ :=
      h.sharedLoanTargets.read hinner husable
    exact ⟨.var :: R', visT, β, inner', .var rfl rfl htarget,
      by simpa using hbranches, hle, hview, hplace⟩
  · constructor
    intro Q visIn ℓ α inner hread
    obtain ⟨R, rfl, hinner⟩ := hread.var_inner (by simp)
    rcases h.sharedLoanOriginsOrFresh.read hinner with
      ⟨R₀, visO, β, sourceInner, hsource, hbranches⟩ | hfresh
    · exact Or.inl ⟨.var :: R₀, visO, β, sourceInner,
        .var rfl rfl hsource, by simpa using hbranches⟩
    · exact Or.inr hfresh
  · constructor
    intro Q ℓ P α₀ τ₀ α τ hread
    obtain ⟨R, rfl, hinner⟩ := hread.var_inner (by simp)
    obtain ⟨R₀, β, σ, hsource, hbranches, hle, hsub⟩ :=
      h.sharedBorrowOrigins.read hinner
    exact ⟨.var :: R₀, β, σ, .var rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · intro huniq Q Q' visU visU' ℓ α α' inner inner' hread hread'
    obtain ⟨R, rfl, hinner⟩ := hread.var_inner (by simp)
    obtain ⟨R', rfl, hinner'⟩ := hread'.var_inner (by simp)
    have hsourceUnique : source.SharedLoanUnique := by
      intro S S' visS visS' k β β' v v' hs hs'
      have hpath := huniq (.var rfl rfl hs) (.var rfl rfl hs')
      injection hpath
    exact congrArg (fun S => .var :: S)
      (h.sharedLoanUnique hsourceUnique hinner hinner')
  · intro huniq ℓ ℓ' hedge
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k α₀ α'₀ α α' τ_p τ'_p
          current current' hread hread'
      have hpath := huniq (.var rfl rfl hread) (.var rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis α₀ α τ_p current
        β₀ β τ_f τs houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.var_inner (by simp)
        cases h.borrowEdgeOrigin hsourceUnique
            (.mutLoan houterInner hinner) with
        | @mutLoan S T vis_s γ₀ γ σ_p sourceCurrent
            δ₀ δ σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan (.var rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T γ₀ δ₀ γ δ σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow (.var rfl rfl hsourceOuter) hsourceInner
    | @mutBorrow Q R α₀ β₀ α β τ_p τ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.var_inner (by simp)
        cases h.borrowEdgeOrigin hsourceUnique
            (.mutBorrow houterInner hinner) with
        | @mutLoan S T vis_s γ₀ γ σ_p sourceCurrent
            δ₀ δ σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan (.var rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T γ₀ δ₀ γ δ σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow (.var rfl rfl hsourceOuter) hsourceInner

private theorem Read.cyclicMutBorrow_root_or_inner
    {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {retained r : Value} {Q : PathElems}
    (hread : Read (.cyclicMutBorrow ℓ β τ_p τ_c retained) Q r) :
    (Q = [] ∧ r = .cyclicMutBorrow ℓ β τ_p τ_c retained) ∨
    ∃ R, Q = .cycle :: R ∧ Read retained R r := by
  cases Q with
  | nil =>
      exact Or.inl ⟨rfl,
        Read.det hread (.base rfl rfl)⟩
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ :=
        Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact Or.inr ⟨R, rfl, hinner⟩
      | field i => simp [Value.childAt] at hchild
      | ifThenElse => simp [Value.childAt] at hchild

/-- BC cannot see the retained value of a cyclic mutable borrow, and
    `SharedSubtype-CyclicMutableBorrow` does not descend into it either, so the
    shared view of a cyclic mutable borrow is entirely independent of it. -/
private theorem Value.EndTransform.cyclicMutBorrow_sharedView {Δ : TyVarCtx}
    {source target : Value}
    (ℓ : LoanId) (β : Option Lifetime) (τ_p τ_c : BC.Value) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      SharedSubtypeVT D Δ Γ' S
        (.cyclicMutBorrow ℓ β τ_p τ_c source) τ →
      SharedSubtypeVT D Δ Γ' S
        (.cyclicMutBorrow ℓ β τ_p τ_c target) τ := by
  intro Γ' τ hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D
        (Value.cyclicMutBorrow ℓ β τ_p τ_c source) σ →
      CompatType D
        (Value.cyclicMutBorrow ℓ β τ_p τ_c target) σ := by
    intro σ hsourceCompat
    simpa only [CompatType, Value.toBC] using hsourceCompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | cyclicMutBorrow hv hτ hle hp hc hw =>
      injection hv
      subst_vars
      exact .cyclicMutBorrow rfl rfl hle hp hc hw
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (Value.EndTransform.cyclicMutBorrow_sharedView ℓ β τ_p τ_c hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl
        (Value.EndTransform.cyclicMutBorrow_sharedView ℓ β τ_p τ_c hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg
        (Value.EndTransform.cyclicMutBorrow_sharedView ℓ β τ_p τ_c hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg
        (Value.EndTransform.cyclicMutBorrow_sharedView ℓ β τ_p τ_c hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv => cases hv
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.EndTransform.cyclicMutBorrow_sharedView
          (source := source) (target := target) ℓ β τ_p τ_c hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (Value.EndTransform.cyclicMutBorrow_sharedView
          (source := source) (target := target) ℓ β τ_p τ_c hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | var hv hτ hcontains => cases hv
  | lit hv hτ => cases hv
  | tuple hv hτ hlen hcomponents => cases hv
  | mutBorrow hv hτ hle hp hinner => cases hv
  | deadMutBorrow hv hτ hle hp hc => cases hv
  | deadMutBorrowSkip hv hinner => cases hv
  | cyclicMutLoan hv hmem hshared => cases hv
  | shrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrowSkip hv hinner => cases hv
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
  | shrLoanLeft hv hinner => cases hv
termination_by Γ' τ _ => sizeOf τ

/-- An end-transform of the *retained value* of a cyclic mutable borrow is an
    end-transform of the whole borrow.

    BC cannot see the retained value at all
    (`toBC (CMB ℓ β τ_p τ_c v) = mut_borrow β τ_p τ_c`), so `subtypeBack` is
    reflexivity and the shared view does not move. No place evaluation and no
    mutable/shared loan or borrow read enters a cyclic mutable borrow except
    through `cycle`, which `borrowTrace` treats exactly like `deref`. The one
    field that records the move is `cyclicLinks`, which relates the two retained
    values by `Value.RetainedTransform`. -/
private theorem Value.EndTransform.cyclicMutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    /- The retained value sits behind a borrow indirection, so its index is
       `∅` — exactly as in `Value.EndTransform.mutBorrow`. -/
    (h : Value.EndTransform D Δ Γ S ∅ Λ source target)
    (ℓ : LoanId) (β : Option Lifetime) (τ_p τ_c : BC.Value)
    (hsourceWf :
      (Value.cyclicMutBorrow ℓ β τ_p τ_c source).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.cyclicMutBorrow ℓ β τ_p τ_c target).WellFormed D Δ Γ S Α true) :
    Value.EndTransform D Δ Γ S Α Λ
      (.cyclicMutBorrow ℓ β τ_p τ_c source)
      (.cyclicMutBorrow ℓ β τ_p τ_c target) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := .refl (by simp [Value.toBC])
    sharedView := fun _ hview =>
      Value.EndTransform.cyclicMutBorrow_sharedView ℓ β τ_p τ_c hview
    placeEval := ?_
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    cyclicLinks :=
      Value.CyclicLinksR.cyclicMutBorrow h.toRetainedTransform h.cyclicLinks
    reservedRecords := h.reservedRecords.wrap rfl rfl
    sharedLoanUnique := ?_
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.cyclicMutBorrow ℓ β τ_p τ_c target, π,
          .base hP rfl, fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hview =>
              Value.EndTransform.cyclicMutBorrow_sharedView
                ℓ β τ_p τ_c hview⟩⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hPk hallow hinner => cases hv
    | enterDeadMutBorrow hv hallow hinner => cases hv
    | enterDeadShrBorrow hv hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | cyclicMutLoan hv hborrow hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
  · constructor
    intro Q vis k γ₀ γ σ_f σs hread
    rcases hread.cyclicMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R', vis', δ, σs', htarget, hbranches, hle, hsub⟩ :=
        h.mutLoanTargets.read hinner
      exact ⟨.cycle :: R', vis', δ, σs',
        .cyclicMutBorrow rfl rfl htarget,
        by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q vis k γ₀ γ σ_f σs hread
    rcases hread.cyclicMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R₀, vis₀, δ, σs₀, hsource, hbranches, hle, hsub⟩ :=
        h.mutLoanOrigins.read hinner
      exact ⟨.cycle :: R₀, vis₀, δ, σs₀,
        .cyclicMutBorrow rfl rfl hsource,
        by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q k γ₀ γ σ_p current hread
    rcases hread.cyclicMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R', δ, σ'_p, current', htarget,
          htrace, hle, hpromise⟩ :=
        h.mutBorrowTargets.read hinner
      exact ⟨.cycle :: R', δ, σ'_p, current',
        .cyclicMutBorrow rfl rfl htarget,
        by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q k γ₀ γ σ_p current hread
    rcases hread.cyclicMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R₀, δ₀, δ, σ'_p, current',
          hsource, htrace⟩ :=
        h.mutBorrowOrigins.read hinner
      exact ⟨.cycle :: R₀, δ₀, δ, σ'_p, current',
        .cyclicMutBorrow rfl rfl hsource,
        by simpa using htrace⟩
  · constructor
    intro Q visIn k γ inner hread husable
    rcases hread.cyclicMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R', visT, δ, inner', htarget, hbranches,
          hle, hview, hplace⟩ :=
        h.sharedLoanTargets.read hinner husable
      exact ⟨.cycle :: R', visT, δ, inner',
        .cyclicMutBorrow rfl rfl htarget,
        by simpa using hbranches, hle, hview, hplace⟩
  · constructor
    intro Q visIn k γ inner hread
    rcases hread.cyclicMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · rcases h.sharedLoanOriginsOrFresh.read hinner with
        ⟨R₀, visO, δ, sourceInner, hsource, hbranches⟩ | hfresh
      · exact Or.inl ⟨.cycle :: R₀, visO, δ, sourceInner,
          .cyclicMutBorrow rfl rfl hsource,
          by simpa using hbranches⟩
      · exact Or.inr hfresh
  · constructor
    intro Q k P γ₀ σ₀ γ σ hread
    rcases hread.cyclicMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · obtain ⟨R₀, δ, ρ, hsource, hbranches, hle, hsub⟩ :=
        h.sharedBorrowOrigins.read hinner
      exact ⟨.cycle :: R₀, δ, ρ,
        .cyclicMutBorrow rfl rfl hsource,
        by simpa using hbranches, hle, hsub⟩
  · intro huniq Q Q' visU visU' k γ γ' inner inner' hread hread'
    rcases hread.cyclicMutBorrow_root_or_inner with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hinner⟩
    · subst Q
      simp at hroot
    · rcases hread'.cyclicMutBorrow_root_or_inner with
        ⟨hQ', hroot'⟩ | ⟨R', rfl, hinner'⟩
      · subst Q'
        simp at hroot'
      · have hsourceUnique : source.SharedLoanUnique := by
          intro S S' visS visS' j δ δ' v v' hs hs'
          have hpath := huniq
            (.cyclicMutBorrow rfl rfl hs)
            (.cyclicMutBorrow rfl rfl hs')
          injection hpath
        have htargetUnique : target.SharedLoanUnique :=
          h.sharedLoanUnique hsourceUnique
        exact congrArg (fun S => .cycle :: S)
          (htargetUnique hinner hinner')
  · intro huniq sourceId targetId hedge
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k γ₀ γ'₀ γ γ' σ_p σ'_p
          current current' hread hread'
      have hpath := huniq
        (.cyclicMutBorrow rfl rfl hread)
        (.cyclicMutBorrow rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis γ₀ γ σ_p current
        δ₀ δ σ_f σs houter hinner =>
        rcases houter.cyclicMutBorrow_root_or_inner with
          ⟨hQ, hroot⟩ | ⟨S, rfl, houterInner⟩
        · subst Q
          simp at hroot
        · have hedgeInner : target.BorrowEdge sourceId targetId :=
            .mutLoan houterInner hinner
          cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
          | @mutLoan S T vis_s ε₀ ε θ_p sourceCurrent
              ζ₀ ζ θ_f θs hsourceOuter hsourceInner =>
              exact .mutLoan
                (.cyclicMutBorrow rfl rfl hsourceOuter)
                hsourceInner
          | @mutBorrow S T ε₀ ζ₀ ε ζ θ_p ρ_p
              sourceCurrent sourceInner hsourceOuter hsourceInner =>
              exact .mutBorrow
                (.cyclicMutBorrow rfl rfl hsourceOuter)
                hsourceInner
    | @mutBorrow Q R γ₀ δ₀ γ δ σ_p σ'_p
        current inner houter hinner =>
        rcases houter.cyclicMutBorrow_root_or_inner with
          ⟨hQ, hroot⟩ | ⟨S, rfl, houterInner⟩
        · subst Q
          simp at hroot
        · have hedgeInner : target.BorrowEdge sourceId targetId :=
            .mutBorrow houterInner hinner
          cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
          | @mutLoan S T vis_s ε₀ ε θ_p sourceCurrent
              ζ₀ ζ θ_f θs hsourceOuter hsourceInner =>
              exact .mutLoan
                (.cyclicMutBorrow rfl rfl hsourceOuter)
                hsourceInner
          | @mutBorrow S T ε₀ ζ₀ ε ζ θ_p ρ_p
              sourceCurrent sourceInner hsourceOuter hsourceInner =>
              exact .mutBorrow
                (.cyclicMutBorrow rfl rfl hsourceOuter)
                hsourceInner

private theorem Read.ifThenElse_inner
    {s : SymbolId} {b : Bool} {v r : Value} {other : BC.Value} {P : PathElems}
    (hr : Read (.ifThenElse s b v other) P r)
    (hn : r ≠ .ifThenElse s b v other) :
    ∃ Q, P = .ifThenElse :: Q ∧ Read v Q r := by
  cases P with
  | nil => exact (hn (hr.det (.base rfl rfl))).elim
  | cons e Q =>
      obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hr
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst child
          exact ⟨Q, rfl, hi⟩
      | var | deref | loan | cycle | bot | field => cases hc

private theorem Value.EndTransform.ifThenElse {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {source target : Value}
    (hD : D.WellFormed) (h : Value.EndTransform D Δ Γ S Α Λ source target)
    (s : SymbolId) (b : Bool) (other : BC.Value)
    (hs : (Value.ifThenElse s b source other).WellFormed D Δ Γ S Α true)
    (ht : (Value.ifThenElse s b target other).WellFormed D Δ Γ S Α true) :
    Value.EndTransform D Δ Γ S Α Λ
      (.ifThenElse s b source other) (.ifThenElse s b target other) := by
  have hshared := (h.toSharedTransform hD).ifThenElse hD s b other hs ht
  have child {v u : Value} {e : PathElem}
      (hc : (Value.ifThenElse s b v other).childAt e = some u) :
      e = .ifThenElse ∧ u = v := by
    cases e with
    | ifThenElse => exact ⟨rfl, (Option.some.inj hc).symm⟩
    | var | deref | loan | cycle | bot | field => cases hc
  refine {
    sourceWf := hs
    targetWf := ht
    subtypeBack := ?_
    sharedView := hshared.sharedView
    placeEval := ?_
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    cyclicLinks := Value.CyclicLinksR.wrap child child rfl rfl trivial trivial h.cyclicLinks
    reservedRecords := h.reservedRecords.wrap rfl rfl
    sharedLoanUnique := ?_
    borrowEdgeOrigin := ?_
  }
  · cases b with
    | false =>
        simpa only [Value.toBC, Bool.false_eq_true, if_false] using
          BC.Subtype.ifThenElse rfl rfl (.refl rfl) h.subtypeBack
    | true =>
        simpa only [Value.toBC, if_true] using
          BC.Subtype.ifThenElse rfl rfl h.subtypeBack (.refl rfl)
  · intro Ω π π_out P capa out hp hcap
    cases hp with
    | ifThenElse hv hi =>
        cases hv
        obtain ⟨out', π', hi', hpres⟩ := h.placeEval hi hcap
        exact ⟨out', π', .ifThenElse rfl hi', hpres⟩
    | base hP hout =>
        subst out
        exact ⟨.ifThenElse s b target other, π, .base hP rfl,
          fun _ => ⟨⟨Α, ht⟩, hshared.sharedView (BC.Ctx.Le.refl Γ)⟩⟩
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv
    | derefShrBorrow hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
    | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv => cases hv
  · constructor
    intro P vis ℓ α₀ α f ts hr
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_inner (by simp)
    obtain ⟨Q', vis', β, ts', hr', hbranch, hle, hsub⟩ := h.mutLoanTargets.read hi
    exact ⟨.ifThenElse :: Q', vis', β, ts', .ifThenElse rfl rfl hr',
      by simpa using hbranch, hle, hsub⟩
  · constructor
    intro P vis ℓ α₀ α f ts hr
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_inner (by simp)
    obtain ⟨Q', vis', β, ts', hr', hbranch, hle, hsub⟩ := h.mutLoanOrigins.read hi
    exact ⟨.ifThenElse :: Q', vis', β, ts', .ifThenElse rfl rfl hr',
      by simpa using hbranch, hle, hsub⟩
  · constructor
    intro P ℓ α₀ α p current hr
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_inner (by simp)
    obtain ⟨Q', β, p', current', hr', htrace, hle, hpromise⟩ := h.mutBorrowTargets.read hi
    exact ⟨.ifThenElse :: Q', β, p', current', .ifThenElse rfl rfl hr',
      by simpa using htrace, hle, hpromise⟩
  · constructor
    intro P ℓ α₀ α p current hr
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_inner (by simp)
    obtain ⟨Q', β₀, β, p', current', hr', htrace⟩ := h.mutBorrowOrigins.read hi
    exact ⟨.ifThenElse :: Q', β₀, β, p', current', .ifThenElse rfl rfl hr',
      by simpa using htrace⟩
  · constructor
    intro P vis ℓ α inner hr hu
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_inner (by simp)
    obtain ⟨Q', vis', β, inner', hr', hbranch, hle, hview, hplace⟩ :=
      h.sharedLoanTargets.read hi hu
    exact ⟨.ifThenElse :: Q', vis', β, inner', .ifThenElse rfl rfl hr',
      by simpa using hbranch, hle, hview, hplace⟩
  · constructor
    intro P vis ℓ α inner hr
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_inner (by simp)
    rcases h.sharedLoanOriginsOrFresh.read hi with
      ⟨Q', vis', β, inner', hr', hbranch⟩ | hfresh
    · exact .inl ⟨.ifThenElse :: Q', vis', β, inner', .ifThenElse rfl rfl hr',
        by simpa using hbranch⟩
    · exact .inr hfresh
  · constructor
    intro P ℓ Q_b α₀ initial α current hr
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_inner (by simp)
    obtain ⟨Q', β, current', hr', hbranch, hle, hsub⟩ := h.sharedBorrowOrigins.read hi
    exact ⟨.ifThenElse :: Q', β, current', .ifThenElse rfl rfl hr',
      by simpa using hbranch, hle, hsub⟩
  · intro hu P P' vis vis' ℓ α α' inner inner' hr hr'
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_inner (by simp)
    obtain ⟨Q', rfl, hi'⟩ := hr'.ifThenElse_inner (by simp)
    have hus : source.SharedLoanUnique := by
      intro R R' vis₀ vis₁ k β₀ β₁ c₀ c₁ h₀ h₁
      exact List.cons.inj (hu (.ifThenElse rfl rfl h₀) (.ifThenElse rfl rfl h₁)) |>.2
    exact congrArg (PathElem.ifThenElse :: ·) (h.sharedLoanUnique hus hi hi')
  · intro hu ℓ ℓ' hedge
    have hus : source.MutBorrowUnique := by
      intro R R' k α₀ α'₀ α α' p p' c c' h₀ h₁
      exact List.cons.inj (hu (.ifThenElse rfl rfl h₀) (.ifThenElse rfl rfl h₁)) |>.2
    have lift : source.BorrowEdge ℓ ℓ' →
        (Value.ifThenElse s b source other).BorrowEdge ℓ ℓ' := by
      intro he
      cases he with
      | mutLoan ho hi => exact .mutLoan (.ifThenElse rfl rfl ho) hi
      | mutBorrow ho hi => exact .mutBorrow (.ifThenElse rfl rfl ho) hi
    cases hedge with
    | mutLoan ho hi =>
        obtain ⟨Q, rfl, ho'⟩ := ho.ifThenElse_inner (by simp)
        exact lift (h.borrowEdgeOrigin hus (.mutLoan ho' hi))
    | mutBorrow ho hi =>
        obtain ⟨Q, rfl, ho'⟩ := ho.ifThenElse_inner (by simp)
        exact lift (h.borrowEdgeOrigin hus (.mutBorrow ho' hi))

private theorem Value.endTransform_write {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target old new : Value} {P : PathElems}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ Γ S Α true)
    (htargetWf : target.WellFormed D Δ Γ S Α true)
    (hsourceLoans : source.loanSet ⊆ Λ)
    (hread : Read source P old)
    (hwrite : Write source P new target)
    /- The local transform sits at the index the *write position* carries, not
       at the root's. That index is discovered by the induction, so the local
       transform is supplied as a function of the position's well formedness —
       exactly the datum the base case has to hand. -/
    (hlocal : old.WellFormed D Δ Γ S (Value.alphaAt Α source P) true →
      Value.EndTransform D Δ Γ S (Value.alphaAt Α source P) Λ old new) :
    Value.EndTransform D Δ Γ S Α Λ source target := by
  revert hsourceWf htargetWf hsourceLoans hread hlocal
  induction hwrite generalizing old Α with
  | @ifThenElse source new target inner out s b other P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst source
      subst target
      subst P
      have hinnerLoans : inner.loanSet ⊆ Λ := hsourceLoans
      exact (ih hsourceWf.1 htargetWf.1 hinnerLoans (hread.after_child rfl) hlocal).ifThenElse
        hD s b other hsourceWf htargetWf
  | @resLoan source new target current out res vis ℓ a₀ b₀ α β p f ts P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst source
      subst target
      subst P
      have hinnerLoans : current.loanSet ⊆ Λ := by
        intro k hk
        apply hsourceLoans
        have hk' : k ∈ current.loans := by simpa [Value.loanSet] using hk
        simp [Value.loanSet, Value.loans, hk']
      have hi := ih hsourceWf.2.2.2.1 htargetWf.2.2.2.1 hinnerLoans
        (hread.after_child rfl) hlocal
      exact hi.reservedShell (s := .loan res ℓ a₀ α p vis b₀ β f ts) hD hsourceWf htargetWf
  | @cyclicResLoan source new target current out vis ℓ b₀ β f ts P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst source
      subst target
      subst P
      have hinnerLoans : current.loanSet ⊆ Λ := by
        intro k hk
        apply hsourceLoans
        have hk' : k ∈ current.loans := by simpa [Value.loanSet] using hk
        simp [Value.loanSet, Value.loans, hk']
      have hi := ih hsourceWf.2.2.2.1 htargetWf.2.2.2.1 hinnerLoans
        (hread.after_child rfl) hlocal
      exact hi.reservedShell (s := .cyclicLoan vis ℓ b₀ β f ts) hD hsourceWf htargetWf
  | @activatedResLoan source new target current out α β p c f P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst source
      subst target
      subst P
      have hinnerLoans : current.loanSet ⊆ Λ := by
        simpa only [Value.loanSet, Value.loans] using hsourceLoans
      have hi := ih hsourceWf.2.2.1 htargetWf.2.2.1 hinnerLoans
        (hread.after_child rfl) hlocal
      exact hi.reservedShell (s := .activatedLoan α p c β f) hD hsourceWf htargetWf
  | @activatedResBorrow source new target current out α β p f P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst source
      subst target
      subst P
      have hinnerLoans : current.loanSet ⊆ Λ := by
        simpa only [Value.loanSet, Value.loans] using hsourceLoans
      have hi := ih hsourceWf.2.1 htargetWf.2.1 hinnerLoans
        (hread.after_child rfl) hlocal
      exact hi.reservedShell (s := .activatedBorrow α p β f) hD hsourceWf htargetWf
  | @base value replacement out projs hP hout =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst_vars
      have hold : old = value :=
        Read.det hread (.base rfl rfl)
      subst old
      exact hlocal hsourceWf
  | @var source new target inner out name P Q
      hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hsourceWrapWf := hsourceWf
      have htargetWrapWf := htargetWf
      obtain ⟨_, _, hsourceInnerWf, _, _, _⟩ := hsourceWf
      obtain ⟨_, _, htargetInnerWf, _, _, _⟩ := htargetWf
      exact (ih hsourceInnerWf htargetInnerWf
        hsourceLoans hreadInner hlocal).var
          name hD hsourceWrapWf htargetWrapWf
  | @derefBox source new target inner out P Q
      hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hinnerLoans : inner.loanSet ⊆ Λ := by
        intro k hk
        apply hsourceLoans
        have hk' : k ∈ inner.loans := by
          simpa [Value.loanSet] using hk
        simp [Value.loanSet, Value.loans, hk']
      have htransform :=
        ih hsourceWf htargetWf hinnerLoans hreadInner hlocal
      exact htransform.box hD hsourceWf htargetWf
  | @derefMutBorrow source new target ℓ α₀ α τ_p
      current out P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hinnerLoans : current.loanSet ⊆ Λ := by
        intro k hk
        apply hsourceLoans
        have hk' : k ∈ current.loans := by
          simpa [Value.loanSet] using hk
        simp [Value.loanSet, Value.loans, hk']
      have htransform :=
        ih hsourceWf.2.2.1 htargetWf.2.2.1 hinnerLoans
          hreadInner hlocal
      exact htransform.mutBorrow hD ℓ α₀ α τ_p
        hsourceWf htargetWf
  | @deadMutBorrow source new target inner out α τ_p τ_c
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hinnerLoans : inner.loanSet ⊆ Λ := by
        intro k hk
        apply hsourceLoans
        have hk' : k ∈ inner.loans := by
          simpa [Value.loanSet] using hk
        simp [Value.loanSet, Value.loans, hk']
      have htransform :=
        ih hsourceWf.2.2.2.2.1 htargetWf.2.2.2.2.1
          hinnerLoans hreadInner hlocal
      exact htransform.deadMutBorrow α τ_p τ_c
        hsourceWf htargetWf
  | @cyclicMutBorrow source new target v_c v'_c ℓ β τ_p τ_c
      P Q hsource hP htarget hinner ih =>
      /- Reorganization *does* write inside a cyclic mutable borrow:
         `Value.AllValidLifetimes` descends into the retained value, so a dying
         lifetime stored there must be ended like any other. BC cannot see the
         retained value, so the whole borrow moves by an end-transform as soon
         as the retained value does. -/
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hinnerLoans : v_c.loanSet ⊆ Λ := by
        intro k hk
        apply hsourceLoans
        have hk' : k ∈ v_c.loans := by
          simpa [Value.loanSet] using hk
        simp [Value.loanSet, Value.loans, hk']
      have htransform :=
        ih hsourceWf.2.2.2.1 htargetWf.2.2.2.1
          hinnerLoans hreadInner hlocal
      exact htransform.cyclicMutBorrow ℓ β τ_p τ_c
        hsourceWf htargetWf
  | @deadShrBorrow source new target inner out α τ
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hinnerLoans : inner.loanSet ⊆ Λ := by
        intro k hk
        apply hsourceLoans
        simpa [Value.loanSet, Value.loans] using hk
      have htransform :=
        ih hsourceWf.2.2.2.1 htargetWf.2.2.2.1
          hinnerLoans hreadInner hlocal
      exact htransform.deadShrBorrow α τ
        hsourceWf htargetWf
  | @virtualMutLoan source new target inner out α₀ α
      τ_f τs P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hinnerLoans : inner.loanSet ⊆ Λ := by
        intro k hk
        apply hsourceLoans
        simpa [Value.loanSet, Value.loans] using hk
      have htransform :=
        ih hsourceWf.1 htargetWf.1 hinnerLoans
          hreadInner hlocal
      exact htransform.virtualMutLoan α₀ α τ_f τs
        hsourceWf htargetWf
  | @fakeMutLoan source new target inner out α
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hinnerLoans : inner.loanSet ⊆ Λ := by
        intro k hk
        apply hsourceLoans
        simpa [Value.loanSet, Value.loans] using hk
      have htransform :=
        ih hsourceWf htargetWf hinnerLoans hreadInner hlocal
      exact htransform.fakeMutLoan hD α
        hsourceWf htargetWf
  | @bot source new target inner out τ
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hinnerLoans : inner.loanSet ⊆ Λ := by
        intro k hk
        apply hsourceLoans
        simpa [Value.loanSet, Value.loans] using hk
      have htransform :=
        ih hsourceWf.2.2.1 htargetWf.2.2.1 hinnerLoans
          hreadInner hlocal
      exact htransform.bot τ hsourceWf htargetWf
  | @shrLoan source new target inner out vis ℓ α
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hinnerLoans : inner.loanSet ⊆ Λ := by
        intro k hk
        apply hsourceLoans
        have hk' : k ∈ inner.loans := by
          simpa [Value.loanSet] using hk
        simp [Value.loanSet, Value.loans, hk']
      have hℓ : ℓ ∈ Λ := by
        apply hsourceLoans
        simp [Value.loanSet, Value.loans]
      have htransform :=
        ih hsourceWf.2 htargetWf.2 hinnerLoans hreadInner hlocal
      exact htransform.shrLoan hD vis ℓ α hℓ
        hsourceWf htargetWf
  | @fieldTuple _ _ _ component componentTarget values index _ _
      hroot hlookup hP hout hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst hroot
      subst hout
      cases hread with
      | @fieldTuple _ _ readComponent readValues readIndex
          _ readP hroot' hlookup' hP' hreadInner =>
          injection hroot'
          subst_vars
          injection hP' with hindex hrest
          injection hindex with hindex'
          subst hindex'
          subst hrest
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup')
          subst readComponent
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hsourceComponentWf :=
            Values.WellFormed.get hsourceWf index hi
          rw [hget] at hsourceComponentWf
          have htargetComponentWf :
              componentTarget.WellFormed D Δ Γ S Α true := by
            have hwf := Values.WellFormed.get htargetWf index (by
              simpa using hi)
            simpa [List.getElem_set, hi] using hwf
          have hcomponentLoans : component.loanSet ⊆ Λ := by
            intro k hk
            apply hsourceLoans
            have hk' : k ∈ component.loans := by
              simpa [Value.loanSet] using hk
            simpa [Value.loanSet, Value.loans] using
              Values.loans_of_getElem?_eq_some hlookup hk'
          /- The descent index steps through a field by the field lookup. -/
          simp only [Value.alphaAt, hlookup] at hlocal
          have htransform :=
            ih hsourceComponentWf htargetComponentWf
              hcomponentLoans hreadInner hlocal
          exact htransform.tuple hD hlookup hsourceLoans
            hsourceWf htargetWf
      | _ => simp_all

  | @fieldAdt _ _ _ component componentTarget T n? cons αs τs
      values index _ _
      hroot hlookup hP hout hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal
      subst hroot
      subst hout
      cases hread with
      | @fieldAdt _ _ readComponent _ _ _ _ _ readValues readIndex
          _ readP hroot' hlookup' hP' hreadInner =>
          injection hroot'
          subst_vars
          injection hP' with hindex hrest
          injection hindex with hindex'
          subst hindex'
          subst hrest
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup')
          subst readComponent
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hsourceComponentWf :=
            Values.WellFormed.get hsourceWf.2.1 index hi
          rw [hget] at hsourceComponentWf
          have htargetComponentWf :
              componentTarget.WellFormed D Δ Γ S Α true := by
            have hwf := Values.WellFormed.get htargetWf.2.1 index (by
              simpa using hi)
            simpa [List.getElem_set, hi] using hwf
          have hcomponentLoans : component.loanSet ⊆ Λ := by
            intro k hk
            apply hsourceLoans
            have hk' : k ∈ component.loans := by
              simpa [Value.loanSet] using hk
            simpa [Value.loanSet, Value.loans] using
              Values.loans_of_getElem?_eq_some hlookup hk'
          /- The descent index steps through a field by the field lookup. -/
          simp only [Value.alphaAt, hlookup] at hlocal
          have htransform :=
            ih hsourceComponentWf htargetComponentWf
              hcomponentLoans hreadInner hlocal
          exact htransform.adt hD hlookup hsourceLoans
            hsourceWf htargetWf
      | _ => simp_all
private theorem EnvWrite.rootEndTransform {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value}
    (hD : D.WellFormed)
    {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ S Ω allowDead)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hnewTransform :
      old.WellFormed D Δ Γ S (Ω.alphaAt π) true →
      Value.EndTransform D Δ Γ S (Ω.alphaAt π) Ω.loanSet old new)
    (htargetRootWf :
      ∀ {root target : Value},
        Ω.lookup π.pos = some root →
        Write root π.projs new target →
        target.WellFormed D Δ Γ S ∅ true) :
    ∃ binder source target,
      Env.RootEndTransform D Δ Γ S Ω Ω'
        π.pos binder source target := by
  cases hread with
  | @base source hlook hreadValue =>
      cases hwrite with
      | @base source' target hlook' hwriteValue hΩ =>
          have hsource : source' = source :=
            Option.some.inj (hlook'.symm.trans hlook)
          subst source'
          subst Ω'
          obtain ⟨⟨binder, source₀⟩, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          simp only at hvalue
          subst source₀
          have hsourceWf : source.WellFormed D Δ Γ S ∅ true :=
            (hwf.bindingsWf (binder, source)
              (List.mem_of_getElem? hget)).to_allowDead
          have htargetWf : target.WellFormed D Δ Γ S ∅ true :=
            htargetRootWf hlook hwriteValue
          have hsourceLoans : source.loanSet ⊆ Ω.loanSet :=
            (EnvRead.base
              (π := ⟨π.pos, []⟩) hlook (.base rfl rfl)).loanSet_subset
          simp only [Env.alphaAt, hlook] at hnewTransform
          have htransform :=
            Value.endTransform_write hD hsourceWf htargetWf
              hsourceLoans hreadValue hwriteValue hnewTransform
          exact ⟨binder, source, target, {
            get := hget
            output := rfl
            transform := htransform
          }⟩

/-! ### Lifting a local end-transform to the whole environment

Reorganization is allowed to reach inside a cyclic mutable borrow —
`Value.AllValidLifetimes` descends into the retained value, so a dying lifetime
stored there must be ended like any other — and `Value.endTransform_write`
handles such a write through `Value.EndTransform.cyclicMutBorrow`, so no
restriction on the write path is needed. -/

/-- Environment well-formedness (and the absence of hard shared borrows) after a
    reorganization write whose local effect is an end-transform and whose
    physical symbolic reads and conditional headers originate in the input:
    `EnvWrite.rootEndTransform` followed by
    `Env.RootEndTransform.wellFormed`. -/
theorem EnvWrite.endWrite_rootPreserves {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) S Ω true)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (htransform :
      old.WellFormed D Δ (Γ.killSet Alpha) S (Ω.alphaAt π) true →
      Value.EndTransform D Δ (Γ.killSet Alpha) S (Ω.alphaAt π)
        Ω.loanSet old new)
    (htargetRootWf :
      ∀ {root target : Value},
        Ω.lookup π.pos = some root →
        Write root π.projs new target →
        target.WellFormed D Δ (Γ.killSet Alpha) S ∅ true)
    (hsymbols : ∀ {ρ s vis lv}, EnvRead Ω' ρ (.lit (some (s, vis)) lv) →
      ∃ ρ₀ vis₀ lv₀, EnvRead Ω ρ₀ (.lit (some (s, vis₀)) lv₀) ∧ lv.lit = lv₀.lit)
    (hconditionals : ∀ {ρ s b v τ}, EnvRead Ω' ρ (.ifThenElse s b v τ) →
      (∃ ρ₀ v₀ τ₀, EnvRead Ω ρ₀ (.ifThenElse s b v₀ τ₀)) ∨ S.guard s = some b) :
    Env.WellFormed D Δ (Γ.killSet Alpha) S Ω' true ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) := by
  obtain ⟨binder, source, target, hroot⟩ :=
    hwrite.rootEndTransform hwf.declsWf hwf hread
      htransform htargetRootWf
  exact ⟨hroot.wellFormed hwf hnosb hsymbols hconditionals,
    Env.RootEndTransform.noHardShrBorrow (Γ' := Γ.killSet Alpha) hroot hnosb⟩

end BorrowCheck.LLBCA

end
