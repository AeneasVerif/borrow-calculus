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
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      Value.SatBelowModeB Γ' U m (Value.box source) →
      SharedSubtypeVTB D Δ U Γ' m (Value.box source) τ →
      SharedSubtypeVTB D Δ U Γ' m (Value.box target) τ := by
  intro U Γ' m τ hm hΓΓ' hsat hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.box source) σ →
      CompatType D (Value.box target) σ := by
    intro σ hsourceCompat
    have hsub :
        BC.Subtype D Δ.toBC Γ' ∅ (Value.box target).toBC
          (Value.box source).toBC := by
      simpa only [Value.toBC] using
        BC.SubtypeM.box rfl rfl (h.subtypeBack.mono hΓΓ')
    exact BC.Compat.trans
      (hsub.toCompatRec hD (by
        simpa only [Value.toBC] using
          BC.Value.WellFormedL.box_iff.mpr h.targetWf.toBC)
        (by have := h.targetWf.toBC_closed; simp only [Value.toBC]; lcv_close)) hsourceCompat
  generalize hsrc : Value.box source = w at hview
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
  | box he hτ hi ih =>
      subst he
      cases hsrc
      exact .box rfl hτ (h.sharedView hm hΓΓ'
        (hsat.child (fun _ => by simp [Value.sharedHiddenConstraints])) hi)
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | virtualMutLoan he
  | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he | fakeMutLoanExists he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | resBorrow he | resBorrowExists he
  | cyclicResBorrow he | cyclicResBorrowExists he | activatedResBorrow he
  | activatedResBorrowSkip he | resLoan he | resLoanExists he | cyclicResLoan he
  | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he | tuple he | fnPtr he
  | botBot he | botEnter he | shrLoanLeft he | adt he | adtView he | cons he | symbolicElim he
  | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc

private theorem Value.EndTransform.box {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (hsourceWf : (Value.box source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.box target).WellFormed D Δ Γ Α true) :
    Value.EndTransform D Δ Γ Α Λ (.box source) (.box target) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := by
      simpa only [Value.toBC] using
        BC.SubtypeM.box rfl rfl h.subtypeBack
    hiddenGrows := .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
      (by simp only [Value.retained]) (by simp only [Value.retained]) h.hiddenGrows
    sharedView := h.box_sharedView hD
    shcRev := h.shcRev.box
    segLive := h.segLive.box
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
    | enterGhost hv => cases hv
    | cyclicMutLoan hv hcyc hinner => cases hv
    | base hP hout =>
        subst out
        exact ⟨.box target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview =>
              h.box_sharedView hD hm (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefBox hv hP hinner =>
        injection hv
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeEval hinner hcap
        exact ⟨out', π', .derefBox rfl rfl hinner', hpres⟩
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hallow hinner => cases hv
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
    intro Q ℓ α₀ α τ_p_0 τ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.box_inner (by simp)
    obtain ⟨R', β, τ'_p, current', htarget,
        htrace, hle, hpromise⟩ :=
      h.mutBorrowTargets.read hinner
    exact ⟨.deref :: R', β, τ'_p, current',
      .derefBox rfl rfl htarget,
      by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ α₀ α τ_p_0 τ_p current hread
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
    intro Q ℓ α₀ τ₀ α τ hread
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
      intro Q Q' k α₀ α'₀ α α' τ_p_0 τ'_p_0 τ_p τ'_p
          current current' hread hread'
      have hpath := huniq
        (.derefBox rfl rfl hread)
        (.derefBox rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis α₀ α τ_p_0 τ_p current
        β₀ β τ_f τs houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.box_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutLoan houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s γ₀ γ σ_p_0 σ_p sourceCurrent
            δ₀ δ σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan (.derefBox rfl rfl hsourceOuter)
              hsourceInner
        | @mutBorrow S T γ₀ δ₀ γ δ σ_p_0 θ_p_0 σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow (.derefBox rfl rfl hsourceOuter)
              hsourceInner
    | @mutBorrow Q R α₀ β₀ α β τ_p_0 τ'_p_0 τ_p τ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.box_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutBorrow houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s γ₀ γ σ_p_0 σ_p sourceCurrent
            δ₀ δ σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan (.derefBox rfl rfl hsourceOuter)
              hsourceInner
        | @mutBorrow S T γ₀ δ₀ γ δ σ_p_0 θ_p_0 σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow (.derefBox rfl rfl hsourceOuter)
              hsourceInner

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
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (α : Option Lifetime) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      Value.SatBelowModeB Γ' U m (Value.fakeMutLoan α source) →
      SharedSubtypeVTB D Δ U Γ' m (Value.fakeMutLoan α source) τ →
      SharedSubtypeVTB D Δ U Γ' m (Value.fakeMutLoan α target) τ := by
  intro U Γ' m τ hm hΓΓ' hsat hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.fakeMutLoan α source) σ →
      CompatType D (Value.fakeMutLoan α target) σ := by
    intro σ hsourceCompat
    have hsub :
        BC.Subtype D Δ.toBC Γ' ∅ (Value.fakeMutLoan α target).toBC
          (Value.fakeMutLoan α source).toBC := by
      simpa only [Value.toBC] using
        BC.SubtypeM.mutLoan rfl rfl (.refl rfl)
          (h.subtypeBack.mono hΓΓ')
    exact BC.Compat.trans
      (hsub.toCompatRec hD (by
        simpa only [Value.toBC] using
          BC.Value.WellFormedL.mutLoan_iff.mpr h.targetWf.toBC)
        (by have := h.targetWf.toBC_closed; simp only [Value.toBC]; lcv_close)) hsourceCompat
  generalize hsrc : Value.fakeMutLoan α source = w at hview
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
  | fakeMutLoan he hτ hle hi ih =>
      subst he
      cases hsrc
      exact .fakeMutLoan rfl hτ hle (h.sharedView hm.strict_isShared hΓΓ'
        Value.SatBelowModeB.modeStrict hi)
  | fakeMutLoanExists he hτ hmρ hle hi ih =>
      subst he
      cases hsrc
      exact .fakeMutLoanExists rfl hτ hmρ hle
        (h.sharedView BC.ExtSubtypeMode.isShared_sharedStrict hΓΓ'
        Value.SatBelowModeB.sharedStrict hi)
  | fakeMutLoanSkip he hi ih =>
      subst he
      cases hsrc
      exact .fakeMutLoanSkip rfl (h.sharedView hm hΓΓ'
        (hsat.child (fun _ => by simp [Value.sharedHiddenConstraints])) hi)
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | virtualMutLoan he
  | virtualMutLoanExists he | cyclicMutLoan he | virtualMutLoanSkip he | shrLoan he
  | resBorrow he | resBorrowExists he | cyclicResBorrow he | cyclicResBorrowExists he
  | activatedResBorrow he | activatedResBorrowSkip he | resLoan he | resLoanExists he
  | cyclicResLoan he | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he
  | box he | tuple he | fnPtr he | botBot he | botEnter he | shrLoanLeft he | adt he
  | adtView he | cons he | symbolicElim he | symbolicSubtype he | ifThenElseTrue he
  | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc

private theorem Value.EndTransform.fakeMutLoan {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (α : Option Lifetime)
    (hsourceWf : (Value.fakeMutLoan α source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.fakeMutLoan α target).WellFormed D Δ Γ Α true) :
    Value.EndTransform D Δ Γ Α Λ
      (.fakeMutLoan α source) (.fakeMutLoan α target) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := by
      simpa only [Value.toBC] using
        BC.SubtypeM.mutLoan rfl rfl (.refl rfl) h.subtypeBack
    hiddenGrows := .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
      (by simp only [Value.retained]) (by simp only [Value.retained]) h.hiddenGrows
    sharedView := h.fakeMutLoan_sharedView hD α
    shcRev := h.shcRev.transparent (fun _ _ => Value.sharedHiddenConstraints_fakeMutLoan _)
      (fun _ _ => Value.sharedHiddenConstraints_fakeMutLoan _)
    segLive := h.segLive.fakeMutLoan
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
    | enterGhost hv => cases hv
    | cyclicMutLoan hv hcyc hinner => cases hv
    | base hP hout =>
        subst out
        exact ⟨.fakeMutLoan α target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview => h.fakeMutLoan_sharedView hD α hm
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
    | derefShrBorrow hv hloan hallow hinner => cases hv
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
    intro Q ℓ α₀ β τ_p_0 τ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.fakeMutLoan_inner (by simp)
    obtain ⟨R', γ, τ'_p, current', htarget,
        htrace, hle, hpromise⟩ :=
      h.mutBorrowTargets.read hinner
    exact ⟨.loan :: R', γ, τ'_p, current',
      .fakeMutLoan rfl rfl htarget,
      by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ α₀ β τ_p_0 τ_p current hread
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
    intro Q ℓ α₀ τ₀ β τ hread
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
      intro Q Q' k α₀ α'₀ β β' τ_p_0 τ'_p_0 τ_p τ'_p
          current current' hread hread'
      have hpath := huniq
        (.fakeMutLoan rfl rfl hread)
        (.fakeMutLoan rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis α₀ β τ_p_0 τ_p current
        γ₀ γ τ_f τs houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.fakeMutLoan_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutLoan houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ σ_p_0 σ_p sourceCurrent
            ε₀ ε σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.fakeMutLoan rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε σ_p_0 θ_p_0 σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow
              (.fakeMutLoan rfl rfl hsourceOuter) hsourceInner
    | @mutBorrow Q R α₀ β₀ β γ τ_p_0 τ'_p_0 τ_p τ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.fakeMutLoan_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutBorrow houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ σ_p_0 σ_p sourceCurrent
            ε₀ ε σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.fakeMutLoan rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε σ_p_0 θ_p_0 σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow
              (.fakeMutLoan rfl rfl hsourceOuter) hsourceInner

private theorem Read.ghost_inner
    {ηs : List Lifetime} {v : Value}
    {Q : PathElems} {r : Value}
    (hread : Read (.ghost v ηs) Q r)
    (hroot : r ≠ .ghost v ηs) :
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

private theorem Value.EndTransform.ghost_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (ηs : List Lifetime) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      Value.SatBelowModeB Γ' U m (Value.ghost source ηs) →
      SharedSubtypeVTB D Δ U Γ' m (Value.ghost source ηs) τ →
      SharedSubtypeVTB D Δ U Γ' m (Value.ghost target ηs) τ :=
  fun hm hΓΓ' hsat hview => .ghost rfl (h.sharedView hm hΓΓ'
    (hsat.child (fun _ => by simp [Value.sharedHiddenConstraints])) (hview.ghost_inv rfl))

private theorem Value.EndTransform.ghost {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (ηs : List Lifetime)
    (hsourceWf : (Value.ghost source ηs).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.ghost target ηs).WellFormed D Δ Γ Α true) :
    Value.EndTransform D Δ Γ Α Λ
      (.ghost source ηs) (.ghost target ηs) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := by
      simpa only [Value.toBC] using h.subtypeBack
    hiddenGrows := Value.HiddenGrows.ghost h.hiddenGrows
    sharedView := h.ghost_sharedView ηs
    shcRev := h.shcRev.transparent (fun _ _ => Value.sharedHiddenConstraints_ghost _)
      (fun _ _ => Value.sharedHiddenConstraints_ghost _)
    segLive := h.segLive.ghost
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
    | enterFakeMutLoan hv hinner => cases hv
    | cyclicMutLoan hv hcyc hinner => cases hv
    | base hP hout =>
        subst out
        exact ⟨.ghost target ηs, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview => h.ghost_sharedView ηs hm
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterGhost hv hinner =>
        injection hv
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeEval hinner hcap
        exact ⟨out', π', .enterGhost rfl hinner', hpres⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
  · constructor
    intro Q vis ℓ α₀ β τ_f τs hread
    obtain ⟨R, rfl, hinner⟩ := hread.ghost_inner (by simp)
    obtain ⟨R', vis', γ, τs', htarget, hbranches, hle, hsub⟩ :=
      h.mutLoanTargets.read hinner
    exact ⟨.loan :: R', vis', γ, τs',
      .ghost rfl rfl htarget,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q vis ℓ α₀ β τ_f τs hread
    obtain ⟨R, rfl, hinner⟩ := hread.ghost_inner (by simp)
    obtain ⟨R₀, vis₀, γ, τs₀, hsource, hbranches, hle, hsub⟩ :=
      h.mutLoanOrigins.read hinner
    exact ⟨.loan :: R₀, vis₀, γ, τs₀,
      .ghost rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q ℓ α₀ β τ_p_0 τ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.ghost_inner (by simp)
    obtain ⟨R', γ, τ'_p, current', htarget,
        htrace, hle, hpromise⟩ :=
      h.mutBorrowTargets.read hinner
    exact ⟨.loan :: R', γ, τ'_p, current',
      .ghost rfl rfl htarget,
      by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ α₀ β τ_p_0 τ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.ghost_inner (by simp)
    obtain ⟨R₀, γ₀, γ, σ_p, sourceCurrent,
        hsource, htrace⟩ :=
      h.mutBorrowOrigins.read hinner
    exact ⟨.loan :: R₀, γ₀, γ, σ_p, sourceCurrent,
      .ghost rfl rfl hsource, by simpa using htrace⟩
  · constructor
    intro Q visIn ℓ β inner hread husable
    obtain ⟨R, rfl, hinner⟩ := hread.ghost_inner (by simp)
    obtain ⟨R', visT, γ, inner', htarget, hbranches,
        hle, hview, hplace⟩ :=
      h.sharedLoanTargets.read hinner husable
    exact ⟨.loan :: R', visT, γ, inner',
      .ghost rfl rfl htarget,
      by simpa using hbranches, hle, hview, hplace⟩
  · constructor
    intro Q visIn ℓ β inner hread
    obtain ⟨R, rfl, hinner⟩ := hread.ghost_inner (by simp)
    rcases h.sharedLoanOriginsOrFresh.read hinner with
      ⟨R₀, visO, γ, sourceInner, hsource, hbranches⟩ | hfresh
    · exact Or.inl ⟨.loan :: R₀, visO, γ, sourceInner,
        .ghost rfl rfl hsource, by simpa using hbranches⟩
    · exact Or.inr hfresh
  · constructor
    intro Q ℓ α₀ τ₀ β τ hread
    obtain ⟨R, rfl, hinner⟩ := hread.ghost_inner (by simp)
    obtain ⟨R₀, γ, σ, hsource, hbranches, hle, hsub⟩ :=
      h.sharedBorrowOrigins.read hinner
    exact ⟨.loan :: R₀, γ, σ,
      .ghost rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · intro huniq Q Q' visU visU' ℓ β β' inner inner' hread hread'
    obtain ⟨R, rfl, hinner⟩ := hread.ghost_inner (by simp)
    obtain ⟨R', rfl, hinner'⟩ := hread'.ghost_inner (by simp)
    have hsourceUnique : source.SharedLoanUnique := by
      intro S S' visS visS' k γ γ' v v' hs hs'
      have hpath := huniq
        (.ghost rfl rfl hs)
        (.ghost rfl rfl hs')
      injection hpath
    have htargetUnique : target.SharedLoanUnique :=
      h.sharedLoanUnique hsourceUnique
    exact congrArg (fun S => .loan :: S)
      (htargetUnique hinner hinner')
  · intro huniq ℓ ℓ' hedge
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k α₀ α'₀ β β' τ_p_0 τ'_p_0 τ_p τ'_p
          current current' hread hread'
      have hpath := huniq
        (.ghost rfl rfl hread)
        (.ghost rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis α₀ β τ_p_0 τ_p current
        γ₀ γ τ_f τs houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.ghost_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutLoan houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ σ_p_0 σ_p sourceCurrent
            ε₀ ε σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.ghost rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε σ_p_0 θ_p_0 σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow
              (.ghost rfl rfl hsourceOuter) hsourceInner
    | @mutBorrow Q R α₀ β₀ β γ τ_p_0 τ'_p_0 τ_p τ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.ghost_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutBorrow houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ σ_p_0 σ_p sourceCurrent
            ε₀ ε σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.ghost rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε σ_p_0 θ_p_0 σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow
              (.ghost rfl rfl hsourceOuter) hsourceInner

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
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      Value.SatBelowModeB Γ' U m
        (.virtualMutLoan α₀ α source τ_f τs) →
      SharedSubtypeVTB D Δ U Γ' m
        (.virtualMutLoan α₀ α source τ_f τs) τ →
      SharedSubtypeVTB D Δ U Γ' m
        (.virtualMutLoan α₀ α target τ_f τs) τ := by
  intro U Γ' m τ hm hΓΓ' hsat hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D
        (Value.virtualMutLoan α₀ α source τ_f τs) σ →
      CompatType D
        (Value.virtualMutLoan α₀ α target τ_f τs) σ := by
    intro σ hsourceCompat
    simpa only [CompatType, Value.toBC] using hsourceCompat
  generalize hsrc : Value.virtualMutLoan α₀ α source τ_f τs = w at hview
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
  | virtualMutLoan he hle hmem hs =>
      subst he
      cases hsrc
      exact .virtualMutLoan rfl hle hmem hs
  | virtualMutLoanExists he hmρ hle hmem hs =>
      subst he
      cases hsrc
      exact .virtualMutLoanExists rfl hmρ hle hmem hs
  | virtualMutLoanSkip he hi ih =>
      subst he
      cases hsrc
      exact .virtualMutLoanSkip rfl (h.sharedView hm hΓΓ'
        (hsat.child (fun _ => by simp [Value.sharedHiddenConstraints])) hi)
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | cyclicMutLoan he | fakeMutLoan he
  | fakeMutLoanExists he | fakeMutLoanSkip he | shrLoan he | resBorrow he | resBorrowExists he
  | cyclicResBorrow he | cyclicResBorrowExists he | activatedResBorrow he
  | activatedResBorrowSkip he | resLoan he | resLoanExists he | cyclicResLoan he
  | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he | box he | tuple he
  | fnPtr he | botBot he | botEnter he | shrLoanLeft he | adt he | adtView he | cons he
  | symbolicElim he | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc
private theorem Value.EndTransform.virtualMutLoan {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.virtualMutLoan α₀ α target τ_f τs).WellFormed D Δ Γ Α true) :
    Value.EndTransform D Δ Γ Α Λ
      (.virtualMutLoan α₀ α source τ_f τs)
      (.virtualMutLoan α₀ α target τ_f τs) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := .refl (by simp [Value.toBC])
    hiddenGrows := .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
      (by simp only [Value.retained]) (by simp only [Value.retained]) h.hiddenGrows
    sharedView := h.virtualMutLoan_sharedView α₀ α τ_f τs
    shcRev := h.shcRev.transparent
      (fun _ _ => Value.sharedHiddenConstraints_virtualMutLoan _ _ _ _)
      (fun _ _ => Value.sharedHiddenConstraints_virtualMutLoan _ _ _ _)
    segLive := h.segLive.virtualMutLoan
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
    | enterGhost hv => cases hv
    | cyclicMutLoan hv hcyc hinner => cases hv
    | base hP hout =>
        subst out
        exact ⟨.virtualMutLoan α₀ α target τ_f τs, π,
          .base hP rfl, fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview => h.virtualMutLoan_sharedView
              α₀ α τ_f τs hm (BC.Ctx.Le.refl Γ) hview⟩⟩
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
    | derefShrBorrow hv hloan hallow hinner => cases hv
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
    intro Q ℓ β₀ β σ_p_0 σ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.virtualMutLoan_inner (by simp)
    obtain ⟨R', γ, σ'_p, current', htarget,
        htrace, hle, hpromise⟩ :=
      h.mutBorrowTargets.read hinner
    exact ⟨.loan :: R', γ, σ'_p, current',
      .virtualMutLoan rfl rfl htarget,
      by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ β₀ β σ_p_0 σ_p current hread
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
    intro Q ℓ β₀ τ₀ β τ hread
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
      intro Q Q' k β₀ β'₀ β β' σ_p_0 σ'_p_0 σ_p σ'_p
          current current' hread hread'
      have hpath := huniq
        (.virtualMutLoan rfl rfl hread)
        (.virtualMutLoan rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis β₀ β σ_p_0 σ_p current
        γ₀ γ σ_f σs houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.virtualMutLoan_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutLoan houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ θ_p_0 θ_p sourceCurrent
            ε₀ ε θ_f θs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.virtualMutLoan rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε θ_p_0 ρ_p_0 θ_p ρ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow
              (.virtualMutLoan rfl rfl hsourceOuter) hsourceInner
    | @mutBorrow Q R β₀ γ₀ β γ σ_p_0 σ'_p_0 σ_p σ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.virtualMutLoan_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutBorrow houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ θ_p_0 θ_p sourceCurrent
            ε₀ ε θ_f θs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.virtualMutLoan rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε θ_p_0 ρ_p_0 θ_p ρ_p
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
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ Α Λ source target) (τ_b : BC.Value) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      Value.SatBelowModeB Γ' U m (Value.bot (some source) τ_b) →
      SharedSubtypeVTB D Δ U Γ' m (Value.bot (some source) τ_b) τ →
      SharedSubtypeVTB D Δ U Γ' m (Value.bot (some target) τ_b) τ := by
  intro U Γ' m τ hm hΓΓ' hsat hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.bot (some source) τ_b) σ →
      CompatType D (Value.bot (some target) τ_b) σ := by
    intro σ hsourceCompat
    simpa only [CompatType, Value.toBC] using hsourceCompat
  generalize hsrc : Value.bot (some source) τ_b = w at hview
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
  | botBot he hτ hc =>
      subst he
      cases hsrc
      exact .botBot rfl hτ hc
  | botEnter he hi ih =>
      subst he
      cases hsrc
      exact .botEnter rfl (h.sharedView hm hΓΓ'
        (hsat.child (fun _ => by simp [Value.sharedHiddenConstraints])) hi)
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | virtualMutLoan he
  | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he | fakeMutLoanExists he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | resBorrow he | resBorrowExists he
  | cyclicResBorrow he | cyclicResBorrowExists he | activatedResBorrow he
  | activatedResBorrowSkip he | resLoan he | resLoanExists he | cyclicResLoan he
  | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he | box he | tuple he
  | fnPtr he | shrLoanLeft he | adt he | adtView he | cons he | symbolicElim he
  | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc
private theorem Value.EndTransform.bot {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ Α Λ source target) (τ : BC.Value)
    (hsourceWf : (Value.bot (some source) τ).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.bot (some target) τ).WellFormed D Δ Γ Α true) :
    Value.EndTransform D Δ Γ Α Λ
      (.bot (some source) τ) (.bot (some target) τ) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := .refl (by simp [Value.toBC])
    hiddenGrows := .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
      (by simp only [Value.retained]) (by simp only [Value.retained]) h.hiddenGrows
    sharedView := h.bot_sharedView τ
    shcRev := h.shcRev.transparent (fun _ _ => Value.sharedHiddenConstraints_botSome _)
      (fun _ _ => Value.sharedHiddenConstraints_botSome _)
    segLive := h.segLive.botSome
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
    | enterGhost hv => cases hv
    | cyclicMutLoan hv hcyc hinner => cases hv
    | base hP hout =>
        subst out
        exact ⟨.bot (some target) τ, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩, fun hm hview =>
            h.bot_sharedView τ hm (BC.Ctx.Le.refl Γ) hview⟩⟩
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
    | derefShrBorrow hv hloan hallow hinner => cases hv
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
    intro Q ℓ α₀ β τ_p_0 τ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.bot_inner (by simp)
    obtain ⟨R', γ, τ'_p, current', htarget,
        htrace, hle, hpromise⟩ := h.mutBorrowTargets.read hinner
    exact ⟨.bot :: R', γ, τ'_p, current', .bot rfl rfl htarget,
      by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ α₀ β τ_p_0 τ_p current hread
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
    intro Q ℓ α₀ τ₀ β τ' hread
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
      intro Q Q' k α₀ α'₀ β β' τ_p_0 τ'_p_0 τ_p τ'_p
          current current' hread hread'
      have hpath := huniq (.bot rfl rfl hread) (.bot rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis α₀ β τ_p_0 τ_p current γ₀ γ τ_f τs houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ := houter.bot_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutLoan houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ σ_p_0 σ_p sourceCurrent
            ε₀ ε σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan (.bot rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε σ_p_0 θ_p_0 σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow (.bot rfl rfl hsourceOuter) hsourceInner
    | @mutBorrow Q R α₀ β₀ β γ τ_p_0 τ'_p_0 τ_p τ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ := houter.bot_inner (by simp)
        have hedgeInner : target.BorrowEdge ℓ ℓ' :=
          .mutBorrow houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s δ₀ δ σ_p_0 σ_p sourceCurrent
            ε₀ ε σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan (.bot rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T δ₀ ε₀ δ ε σ_p_0 θ_p_0 σ_p θ_p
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
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} (name : String)
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (hsourceWf : (Value.var name source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.var name target).WellFormed D Δ Γ Α true) :
    Value.EndTransform D Δ Γ Α Λ
      (.var name source) (.var name target) := by
  have hshared :=
    Value.SharedTransform.var hD name hsourceWf htargetWf h.segLive
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := .refl (by simp only [Value.toBC])
    hiddenGrows := .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
      (by simp only [Value.retained]) (by simp only [Value.retained]) h.hiddenGrows
    sharedView := fun hm hΓ _ hview => hshared.sharedView hm hΓ
      (Value.SatBelowModeB.of_empty (fun _ => Value.sharedHiddenConstraints_var _)) hview
    shcRev := Value.ShcRev.of_empty (fun _ _ => Value.sharedHiddenConstraints_var _)
    segLive := h.segLive.var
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
    | enterGhost hv => cases hv
    | cyclicMutLoan hv hcyc hinner => cases hv
    | base hP hout =>
        subst out
        exact ⟨.var name target, π, .base hP rfl,
          fun _ => ⟨⟨Α, htargetWf⟩,
            fun hm _ hview => hshared.sharedView hm (BC.Ctx.Le.refl Γ)
              (Value.SatBelowModeB.of_empty (fun _ => Value.sharedHiddenConstraints_var _))
              hview⟩⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hallow hinner => cases hv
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
    intro Q ℓ α₀ α τ_p_0 τ_p current hread
    obtain ⟨R, rfl, hinner⟩ := hread.var_inner (by simp)
    obtain ⟨R', β, τ'_p, current', htarget,
        htrace, hle, hpromise⟩ :=
      h.mutBorrowTargets.read hinner
    exact ⟨.var :: R', β, τ'_p, current',
      .var rfl rfl htarget, by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ α₀ α τ_p_0 τ_p current hread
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
    intro Q ℓ α₀ τ₀ α τ hread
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
      intro Q Q' k α₀ α'₀ α α' τ_p_0 τ'_p_0 τ_p τ'_p
          current current' hread hread'
      have hpath := huniq (.var rfl rfl hread) (.var rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis α₀ α τ_p_0 τ_p current
        β₀ β τ_f τs houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.var_inner (by simp)
        cases h.borrowEdgeOrigin hsourceUnique
            (.mutLoan houterInner hinner) with
        | @mutLoan S T vis_s γ₀ γ σ_p_0 σ_p sourceCurrent
            δ₀ δ σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan (.var rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T γ₀ δ₀ γ δ σ_p_0 θ_p_0 σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow (.var rfl rfl hsourceOuter) hsourceInner
    | @mutBorrow Q R α₀ β₀ α β τ_p_0 τ'_p_0 τ_p τ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.var_inner (by simp)
        cases h.borrowEdgeOrigin hsourceUnique
            (.mutBorrow houterInner hinner) with
        | @mutLoan S T vis_s γ₀ γ σ_p_0 σ_p sourceCurrent
            δ₀ δ σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan (.var rfl rfl hsourceOuter) hsourceInner
        | @mutBorrow S T γ₀ δ₀ γ δ σ_p_0 θ_p_0 σ_p θ_p
            sourceCurrent sourceInner hsourceOuter hsourceInner =>
            exact .mutBorrow (.var rfl rfl hsourceOuter) hsourceInner

private theorem Read.cyclicMutBorrow_root_or_inner
    {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {retained r : Value} {Q : PathElems}
    (hread : Read (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c retained) Q r) :
    (Q = [] ∧ r = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c retained) ∨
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
    (ℓ : LoanId) (Α_c : BC.LftSet) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      SharedSubtypeVTB D Δ U Γ' m
        (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c source) τ →
      SharedSubtypeVTB D Δ U Γ' m
        (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target) τ := by
  intro U Γ' m τ hm hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D
        (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c source) σ →
      CompatType D
        (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target) σ := by
    intro σ hsourceCompat
    simpa only [CompatType, Value.toBC] using hsourceCompat
  generalize hsrc : Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c source = w at hview
  induction hview with
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (ih hm hsrc)
  | resBorrowRight ht hi ih =>
      subst ht
      exact .resBorrowRight rfl (ih hm hsrc)
  | bot hτ hcompat =>
      subst hsrc
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner ih =>
      exact .mutLoanRight hτ (ih BC.ExtSubtypeMode.isShared_sharedStrict hsrc)
  | shrLoanRight hτ hinner ih =>
      exact .shrLoanRight hτ (ih hm hsrc)
  | mutLoanRightExists hτ hmρ hinner hsub ih =>
      exact .mutLoanRightExists hτ hmρ (ih hm hsrc) hsub
  | resBorrowRightExists hτ hmρ hinner hsub ih =>
      exact .resBorrowRightExists hτ hmρ (ih hm hsrc) hsub
  | lower hmρ hle hU hinner ih =>
      exact .lower hmρ hle hU (ih (BC.ExtSubtypeMode.isShared_sharedExists _) hsrc)
  | cyclicMutBorrow he hτ hle hp hc =>
      subst he
      cases hsrc
      exact .cyclicMutBorrow rfl hτ hle hp hc
  | cyclicMutBorrowExists he hτ hmρ hle hcomp hc =>
      subst he
      cases hsrc
      exact .cyclicMutBorrowExists rfl hτ hmρ hle hcomp hc
  | lit he | var he | mutBorrow he | mutBorrowExists he | deadMutBorrow he
  | deadMutBorrowExists he | shrBorrow he | deadShrBorrow he | mutLoan he | mutLoanExists he
  | virtualMutLoan he | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he
  | fakeMutLoanExists he | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he
  | resBorrow he | resBorrowExists he | cyclicResBorrow he | cyclicResBorrowExists he
  | activatedResBorrow he | activatedResBorrowSkip he | resLoan he | resLoanExists he
  | cyclicResLoan he | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he
  | box he | tuple he | fnPtr he | botBot he | botEnter he | shrLoanLeft he | adt he
  | adtView he | cons he | symbolicElim he | symbolicSubtype he | ifThenElseTrue he
  | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc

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
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    {Α_c : BC.LftSet}
    /- The retained value is checked at the stored set `Α_c`. -/
    (h : Value.EndTransform D Δ Γ Α_c Λ source target)
    (ℓ : LoanId) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value)
    (hsourceWf :
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c source).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target).WellFormed D Δ Γ Α true)
    (htype : ∀ {τ_f : BC.Value}, HasType D Δ Γ ∅ source τ_f → HasType D Δ Γ ∅ target τ_f) :
    Value.EndTransform D Δ Γ Α Λ
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c source)
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := .refl (by simp [Value.toBC])
    hiddenGrows := .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
      (by simp only [Value.retained]) (by simp only [Value.retained]) h.hiddenGrows
    sharedView := fun hm _ _ hview =>
      Value.EndTransform.cyclicMutBorrow_sharedView ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c hm hview
    shcRev := Value.ShcRev.of_empty
      (fun _ _ => Value.sharedHiddenConstraints_cyclicMutBorrow _ _ _ _ _ _ _)
    segLive := .of_cyclicMutBorrow
    placeEval := ?_
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    cyclicLinks :=
      Value.CyclicLinksR.cyclicMutBorrow (h.toRetainedTransform htype) h.cyclicLinks
    reservedRecords := h.reservedRecords.wrap rfl rfl
    sharedLoanUnique := ?_
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target, π,
          .base hP rfl, fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm _ hview =>
              Value.EndTransform.cyclicMutBorrow_sharedView
                ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c hm hview⟩⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hallow hinner => cases hv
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
    intro Q k γ₀ γ σ_p_0 σ_p current hread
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
    intro Q k γ₀ γ σ_p_0 σ_p current hread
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
    intro Q k γ₀ σ₀ γ σ hread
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
      intro Q Q' k γ₀ γ'₀ γ γ' σ_p_0 σ'_p_0 σ_p σ'_p
          current current' hread hread'
      have hpath := huniq
        (.cyclicMutBorrow rfl rfl hread)
        (.cyclicMutBorrow rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis γ₀ γ σ_p_0 σ_p current
        δ₀ δ σ_f σs houter hinner =>
        rcases houter.cyclicMutBorrow_root_or_inner with
          ⟨hQ, hroot⟩ | ⟨S, rfl, houterInner⟩
        · subst Q
          simp at hroot
        · have hedgeInner : target.BorrowEdge sourceId targetId :=
            .mutLoan houterInner hinner
          cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
          | @mutLoan S T vis_s ε₀ ε θ_p_0 θ_p sourceCurrent
              ζ₀ ζ θ_f θs hsourceOuter hsourceInner =>
              exact .mutLoan
                (.cyclicMutBorrow rfl rfl hsourceOuter)
                hsourceInner
          | @mutBorrow S T ε₀ ζ₀ ε ζ θ_p_0 ρ_p_0 θ_p ρ_p
              sourceCurrent sourceInner hsourceOuter hsourceInner =>
              exact .mutBorrow
                (.cyclicMutBorrow rfl rfl hsourceOuter)
                hsourceInner
    | @mutBorrow Q R γ₀ δ₀ γ δ σ_p_0 σ'_p_0 σ_p σ'_p
        current inner houter hinner =>
        rcases houter.cyclicMutBorrow_root_or_inner with
          ⟨hQ, hroot⟩ | ⟨S, rfl, houterInner⟩
        · subst Q
          simp at hroot
        · have hedgeInner : target.BorrowEdge sourceId targetId :=
            .mutBorrow houterInner hinner
          cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
          | @mutLoan S T vis_s ε₀ ε θ_p_0 θ_p sourceCurrent
              ζ₀ ζ θ_f θs hsourceOuter hsourceInner =>
              exact .mutLoan
                (.cyclicMutBorrow rfl rfl hsourceOuter)
                hsourceInner
          | @mutBorrow S T ε₀ ζ₀ ε ζ θ_p_0 ρ_p_0 θ_p ρ_p
              sourceCurrent sourceInner hsourceOuter hsourceInner =>
              exact .mutBorrow
                (.cyclicMutBorrow rfl rfl hsourceOuter)
                hsourceInner

private theorem Read.ifThenElse_inner
    {s : SymbolId} {b : Bool} {v r : Value} {other₀ other : BC.Value} {P : PathElems}
    (hr : Read (.ifThenElse s b v other₀ other) P r)
    (hn : r ≠ .ifThenElse s b v other₀ other) :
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
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {source target : Value}
    (hD : D.WellFormed) (h : Value.EndTransform D Δ Γ Α Λ source target)
    (s : SymbolId) (b : Bool) (other₀ other : BC.Value)
    (hs : (Value.ifThenElse s b source other₀ other).WellFormed D Δ Γ Α true)
    (ht : (Value.ifThenElse s b target other₀ other).WellFormed D Δ Γ Α true) :
    Value.EndTransform D Δ Γ Α Λ
      (.ifThenElse s b source other₀ other) (.ifThenElse s b target other₀ other) := by
  have hshared := (h.toSharedTransform hD).ifThenElse hD s b other₀ other hs ht
  have child {v u : Value} {e : PathElem}
      (hc : (Value.ifThenElse s b v other₀ other).childAt e = some u) :
      e = .ifThenElse ∧ u = v := by
    cases e with
    | ifThenElse => exact ⟨rfl, (Option.some.inj hc).symm⟩
    | var | deref | loan | cycle | bot | field => cases hc
  refine {
    sourceWf := hs
    targetWf := ht
    subtypeBack := ?_
    hiddenGrows := .wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
      (by simp only [Value.retained]) (by simp only [Value.retained]) h.hiddenGrows
    sharedView := Value.ifThenElse_sharedView_of hD (h.toSharedTransform hD).shape source
      h.sharedView s b other₀ other hs ht
    shcRev := h.shcRev.transparent
      (fun _ _ => Value.sharedHiddenConstraints_ifThenElse _ _ _ _)
      (fun _ _ => Value.sharedHiddenConstraints_ifThenElse _ _ _ _)
    segLive := h.segLive.ifThenElse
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
          BC.SubtypeM.ifThenElse rfl rfl (.refl rfl) h.subtypeBack
    | true =>
        simpa only [Value.toBC, if_true] using
          BC.SubtypeM.ifThenElse rfl rfl h.subtypeBack (.refl rfl)
  · intro Ω π π_out P capa out hp hcap
    cases hp with
    | ifThenElse hv hi =>
        cases hv
        obtain ⟨out', π', hi', hpres⟩ := h.placeEval hi hcap
        exact ⟨out', π', .ifThenElse rfl hi', hpres⟩
    | base hP hout =>
        subst out
        exact ⟨.ifThenElse s b target other₀ other, π, .base hP rfl,
          fun _ => ⟨⟨Α, ht⟩, fun hm hsat hview =>
            Value.ifThenElse_sharedView_of hD (h.toSharedTransform hD).shape source
              h.sharedView s b other₀ other hs ht hm (BC.Ctx.Le.refl Γ) hsat hview⟩⟩
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | enterGhost hv => cases hv
    | cyclicResBorrow hv | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv
    | derefShrBorrow hv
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
    intro P ℓ α₀ α p₀ p current hr
    obtain ⟨Q, rfl, hi⟩ := hr.ifThenElse_inner (by simp)
    obtain ⟨Q', β, p', current', hr', htrace, hle, hpromise⟩ := h.mutBorrowTargets.read hi
    exact ⟨.ifThenElse :: Q', β, p', current', .ifThenElse rfl rfl hr',
      by simpa using htrace, hle, hpromise⟩
  · constructor
    intro P ℓ α₀ α p₀ p current hr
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
    intro P ℓ α₀ initial α current hr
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
      intro R R' k α₀ α'₀ α α' p₀ p₀' p p' c c' h₀ h₁
      exact List.cons.inj (hu (.ifThenElse rfl rfl h₀) (.ifThenElse rfl rfl h₁)) |>.2
    have lift : source.BorrowEdge ℓ ℓ' →
        (Value.ifThenElse s b source other₀ other).BorrowEdge ℓ ℓ' := by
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
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target old new : Value} {P : PathElems}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ Γ Α true)
    (htargetWf : target.WellFormed D Δ Γ Α true)
    (hsourceLoans : source.loanSet ⊆ Λ)
    (hread : Read source P old)
    (hwrite : Write source P new target)
    /- The local transform sits at the index the *write position* carries, not
       at the root's. That index is discovered by the induction, so the local
       transform is supplied as a function of the position's well formedness —
       exactly the datum the base case has to hand. -/
    (hlocal : old.WellFormed D Δ Γ (Value.alphaAt Γ Α source P) true →
      Value.EndTransform D Δ Γ (Value.alphaAt Γ Α source P) Λ old new)
    /- The leaf facts of the write, which re-type the retained values of the cyclic mutable
       borrows and cyclic reserved loans on the path (`HasType.endWrite_back`). -/
    (hleaf : Value.EndWriteLeaf D Δ Γ old new)
    (hnewOrigin : BCOriginStep D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ Γ.hidden)
    (hsH : source.hiddenOf.toFinset ⊆ Γ.hidden)
    (hgP : ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read source Q c →
      Q ++ R = P → Write c R new c' → c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf)) :
    Value.EndTransform D Δ Γ Α Λ source target := by
  revert hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
  induction hwrite generalizing Α with
  | @ifThenElse source new target inner out s b other₀ other P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
      subst source
      subst target
      subst P
      have hinnerLoans : inner.loanSet ⊆ Λ := hsourceLoans
      exact (ih hleaf hnewOrigin hnewBC hsourceWf.1 htargetWf.1 hinnerLoans (hread.after_child rfl) hlocal
          (Value.hiddenSub_child hsH (e := .ifThenElse) rfl) (growPath_child (e := .ifThenElse) rfl hgP)).ifThenElse
        hD s b other₀ other hsourceWf htargetWf
  | @resLoan source new target current out res vis ℓ a₀ b₀ α β p f ts P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
      subst source
      subst target
      subst P
      have hinnerLoans : current.loanSet ⊆ Λ := by
        intro k hk
        apply hsourceLoans
        have hk' : k ∈ current.loans := by simpa [Value.loanSet] using hk
        simp [Value.loanSet, Value.loans, hk']
      have hi := ih hleaf hnewOrigin hnewBC hsourceWf.2.2.2.1 htargetWf.2.2.2.1 hinnerLoans
        (hread.after_child rfl) hlocal
          (Value.hiddenSub_child hsH (e := .loan) rfl) (growPath_child (e := .loan) rfl hgP)
      exact hi.reservedShell (s := .loan res ℓ a₀ α p vis b₀ β f ts) hD hsourceWf htargetWf
        (fun htype => HasType.endWrite_back hD hleaf hnewOrigin hnewBC (BC.Ctx.Le.refl _)
          (hsourceWf.2.2.2.1.weak hD) (Value.hiddenSub_child hsH (e := .loan) rfl) htype
          (hread.after_child rfl) hw (growPath_child (e := .loan) rfl hgP))
  | @cyclicResLoan source new target current out vis ℓ A b₀ β f ts P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
      subst source
      subst target
      subst P
      have hinnerLoans : current.loanSet ⊆ Λ := by
        intro k hk
        apply hsourceLoans
        have hk' : k ∈ current.loans := by simpa [Value.loanSet] using hk
        simp [Value.loanSet, Value.loans, hk']
      have hi := ih hleaf hnewOrigin hnewBC hsourceWf.2.2.2.1 htargetWf.2.2.2.1 hinnerLoans
        (hread.after_child rfl) hlocal
          (Value.hiddenSub_child hsH (e := .loan) rfl) (growPath_child (e := .loan) rfl hgP)
      exact hi.reservedShell (s := .cyclicLoan vis ℓ A b₀ β f ts) hD hsourceWf htargetWf
        (fun htype => HasType.endWrite_back hD hleaf hnewOrigin hnewBC (BC.Ctx.Le.refl _)
          (hsourceWf.2.2.2.1.weak hD) (Value.hiddenSub_child hsH (e := .loan) rfl) htype
          (hread.after_child rfl) hw (growPath_child (e := .loan) rfl hgP))
  | @ghost source new target inner out ηs P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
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
        ih hleaf hnewOrigin hnewBC hsourceWf htargetWf hinnerLoans hreadInner hlocal
          (Value.hiddenSub_child hsH (e := .loan) rfl) (growPath_child (e := .loan) rfl hgP)
      exact htransform.ghost ηs hsourceWf htargetWf
  | @activatedResLoan source new target current out α β p c f P Q ηs hs hp ht hw ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
      subst source
      subst target
      subst P
      have hinnerLoans : current.loanSet ⊆ Λ := by
        simpa only [Value.loanSet, Value.loans] using hsourceLoans
      have hi := ih hleaf hnewOrigin hnewBC hsourceWf.2.2.1 htargetWf.2.2.1 hinnerLoans
        (hread.after_child rfl) hlocal
          (Value.hiddenSub_child hsH (e := .loan) rfl) (growPath_child (e := .loan) rfl hgP)
      exact hi.reservedShell (s := .activatedLoan α p c β f ηs) hD hsourceWf htargetWf
        (fun htype => HasType.endWrite_back hD hleaf hnewOrigin hnewBC (BC.Ctx.Le.refl _)
          (hsourceWf.2.2.1.weak hD) (Value.hiddenSub_child hsH (e := .loan) rfl) htype
          (hread.after_child rfl) hw (growPath_child (e := .loan) rfl hgP))
  | @activatedResBorrow source new target current out α β p f P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
      subst source
      subst target
      subst P
      have hinnerLoans : current.loanSet ⊆ Λ := by
        simpa only [Value.loanSet, Value.loans] using hsourceLoans
      have hi := ih hleaf hnewOrigin hnewBC hsourceWf.2.1 htargetWf.2.1 hinnerLoans
        (hread.after_child rfl) hlocal
          (Value.hiddenSub_child hsH (e := .loan) rfl) (growPath_child (e := .loan) rfl hgP)
      exact hi.reservedShell (s := .activatedBorrow α p β f) hD hsourceWf htargetWf
        (fun htype => HasType.endWrite_back hD hleaf hnewOrigin hnewBC (BC.Ctx.Le.refl _)
          (hsourceWf.2.1.weak hD) (Value.hiddenSub_child hsH (e := .loan) rfl) htype
          (hread.after_child rfl) hw (growPath_child (e := .loan) rfl hgP))
  | @base value replacement out projs hP hout =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
      subst_vars
      have hold : old = value :=
        Read.det hread (.base rfl rfl)
      subst old
      exact hlocal hsourceWf
  | @var source new target inner out name P Q
      hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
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
      exact (ih hleaf hnewOrigin hnewBC hsourceInnerWf htargetInnerWf
        hsourceLoans hreadInner hlocal
          (Value.hiddenSub_child hsH (e := .var) rfl) (growPath_child (e := .var) rfl hgP)).var
          name hD hsourceWrapWf htargetWrapWf
  | @derefBox source new target inner out P Q
      hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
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
        ih hleaf hnewOrigin hnewBC hsourceWf htargetWf hinnerLoans hreadInner hlocal
          (Value.hiddenSub_child hsH (e := .deref) rfl) (growPath_child (e := .deref) rfl hgP)
      exact htransform.box hD hsourceWf htargetWf
  | @derefMutBorrow source new target ℓ α₀ α τ_p_0 τ_p
      current out P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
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
        ih hleaf hnewOrigin hnewBC hsourceWf.2.2.2.1 htargetWf.2.2.2.1 hinnerLoans
          hreadInner hlocal
          (Value.hiddenSub_child hsH (e := .deref) rfl) (growPath_child (e := .deref) rfl hgP)
      exact htransform.mutBorrow hD ℓ α₀ α τ_p_0 τ_p
        hsourceWf htargetWf
  | @cyclicMutBorrow source new target v_c v'_c ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c
      P Q hsource hP htarget hinner ih =>
      /- Reorganization *does* write inside a cyclic mutable borrow:
         `Value.AllValidLifetimes` descends into the retained value, so a dying
         lifetime stored there must be ended like any other. BC cannot see the
         retained value, so the whole borrow moves by an end-transform as soon
         as the retained value does. -/
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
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
        ih hleaf hnewOrigin hnewBC hsourceWf.2.2.2.1 htargetWf.2.2.2.1
          hinnerLoans hreadInner hlocal
          (Value.hiddenSub_child hsH (e := .cycle) rfl) (growPath_child (e := .cycle) rfl hgP)
      exact htransform.cyclicMutBorrow ℓ β τ_p_0 τ_p τ_c_0 τ_c
        hsourceWf htargetWf (fun htype => HasType.endWrite_back hD hleaf hnewOrigin hnewBC
          (BC.Ctx.Le.refl _) (hsourceWf.2.2.2.1.weak hD) (Value.hiddenSub_child hsH (e := .cycle) rfl)
          htype hreadInner hinner (growPath_child (e := .cycle) rfl hgP))
  | @virtualMutLoan source new target inner out α₀ α
      τ_f τs P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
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
        ih hleaf hnewOrigin hnewBC hsourceWf.1 htargetWf.1 hinnerLoans
          hreadInner hlocal
          (Value.hiddenSub_child hsH (e := .loan) rfl) (growPath_child (e := .loan) rfl hgP)
      exact htransform.virtualMutLoan α₀ α τ_f τs
        hsourceWf htargetWf
  | @fakeMutLoan source new target inner out α
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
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
        ih hleaf hnewOrigin hnewBC hsourceWf htargetWf hinnerLoans hreadInner hlocal
          (Value.hiddenSub_child hsH (e := .loan) rfl) (growPath_child (e := .loan) rfl hgP)
      exact htransform.fakeMutLoan hD α
        hsourceWf htargetWf
  | @bot source new target inner out τ
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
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
        ih hleaf hnewOrigin hnewBC hsourceWf.2.2.1 htargetWf.2.2.1 hinnerLoans
          hreadInner hlocal
          (Value.hiddenSub_child hsH (e := .bot) rfl) (growPath_child (e := .bot) rfl hgP)
      exact htransform.bot τ hsourceWf htargetWf
  | @shrLoan source new target inner out vis ℓ α
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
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
        ih hleaf hnewOrigin hnewBC hsourceWf.2 htargetWf.2 hinnerLoans hreadInner hlocal
          (Value.hiddenSub_child hsH (e := .loan) rfl) (growPath_child (e := .loan) rfl hgP)
      exact htransform.shrLoan hD vis ℓ α hℓ
        hsourceWf htargetWf
  | @fieldTuple _ _ _ component componentTarget values index _ _
      hroot hlookup hP hout hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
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
              componentTarget.WellFormed D Δ Γ Α true := by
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
            ih hleaf hnewOrigin hnewBC hsourceComponentWf htargetComponentWf
              hcomponentLoans hreadInner hlocal
                (Value.hiddenSub_child hsH (e := .field index) hlookup)
                (growPath_child (e := .field index) (by exact hlookup) hgP)
          exact htransform.tuple hD hlookup hsourceLoans
            hsourceWf htargetWf
      | _ => simp_all

  | @fieldAdt _ _ _ component componentTarget T n? cons αs τs
      values ηs index _ _
      hroot hlookup hP hout hinner ih =>
      intro hsourceWf htargetWf hsourceLoans hread hlocal hsH hgP
      subst hroot
      subst hout
      cases hread with
      | @fieldAdt _ _ readComponent _ _ _ _ _ readValues _ readIndex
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
              componentTarget.WellFormed D Δ Γ Α true := by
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
            ih hleaf hnewOrigin hnewBC hsourceComponentWf htargetComponentWf
              hcomponentLoans hreadInner hlocal
                (Value.hiddenSub_child hsH (e := .field index) hlookup)
                (growPath_child (e := .field index) (by exact hlookup) hgP)
          exact htransform.adt hD hlookup hsourceLoans
            hsourceWf htargetWf
      | _ => simp_all
private theorem EnvWrite.rootEndTransform {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value}
    (hD : D.WellFormed)
    {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hnewTransform :
      old.WellFormed D Δ Γ (Ω.alphaAt Γ π) true →
      Value.EndTransform D Δ Γ (Ω.alphaAt Γ π) Ω.loanSet old new)
    (htargetRootWf :
      ∀ {root target : Value},
        Ω.lookup π.pos = some root →
        Write root π.projs new target →
        target.WellFormed D Δ Γ ∅ true)
    (hleaf : Value.EndWriteLeaf D Δ Γ old new)
    (hnewOrigin : BCOriginStep D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ Γ.hidden)
    (hsH : ∀ {root : Value}, Ω.lookup π.pos = some root → root.hiddenOf.toFinset ⊆ Γ.hidden)
    (hgP : ∀ {root : Value}, Ω.lookup π.pos = some root →
      ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read root Q c →
      Q ++ R = π.projs → Write c R new c' →
        c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf)) :
    ∃ binder source target,
      Env.RootEndTransform D Δ Γ Ω Ω'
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
          have hsourceWf : source.WellFormed D Δ Γ ∅ true :=
            (hwf.bindingsWf (binder, source)
              (List.mem_of_getElem? hget)).to_allowDead
          have htargetWf : target.WellFormed D Δ Γ ∅ true :=
            htargetRootWf hlook hwriteValue
          have hsourceLoans : source.loanSet ⊆ Ω.loanSet :=
            (EnvRead.base
              (π := ⟨π.pos, []⟩) hlook (.base rfl rfl)).loanSet_subset
          simp only [Env.alphaAt, hlook] at hnewTransform
          have htransform :=
            Value.endTransform_write hD hsourceWf htargetWf
              hsourceLoans hreadValue hwriteValue hnewTransform hleaf hnewOrigin hnewBC
              (hsH hlook) (hgP hlook)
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
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω true)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (htransform :
      old.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) true →
      Value.EndTransform D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π)
        Ω.loanSet old new)
    (htargetRootWf :
      ∀ {root target : Value},
        Ω.lookup π.pos = some root →
        Write root π.projs new target →
        target.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    (hsymbols : ∀ {ρ s vis lv}, EnvRead Ω' ρ (.lit (some (s, vis)) lv) →
      ∃ ρ₀ vis₀ lv₀, EnvRead Ω ρ₀ (.lit (some (s, vis₀)) lv₀) ∧ lv.lit = lv₀.lit)
    (hconditionals : ∀ {ρ s b v τ_i_0 τ}, EnvRead Ω' ρ (.ifThenElse s b v τ_i_0 τ) →
      ∃ ρ₀ v₀ τ₀_i_0 τ₀, EnvRead Ω ρ₀ (.ifThenElse s b v₀ τ₀_i_0 τ₀))
    (hleaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) old new)
    (hnewOrigin : BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ (Γ.killSet Alpha).hidden)
    (hsH : ∀ {root : Value}, Ω.lookup π.pos = some root → root.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden)
    (hgP : ∀ {root : Value}, Ω.lookup π.pos = some root →
      ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read root Q c →
      Q ++ R = π.projs → Write c R new c' →
        c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf)) :
    Env.WellFormed D Δ (Γ.killSet Alpha) Ω' true ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) := by
  obtain ⟨binder, source, target, hroot⟩ :=
    hwrite.rootEndTransform hwf.declsWf hwf hread
      htransform htargetRootWf hleaf hnewOrigin hnewBC hsH hgP
  exact ⟨hroot.wellFormed hwf hnosb hsymbols hconditionals,
    Env.RootEndTransform.noHardShrBorrow (Γ' := Γ.killSet Alpha) hroot hnosb⟩

end BorrowCheck.LLBCA

end
