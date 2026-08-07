import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preserve

namespace BorrowCheck.LLBCA

private theorem Read.fakeMutLoan_inner_vtf
    {α : Option Lifetime} {v : Value}
    {Q : BC.PathElems} {r : Value}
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
      | deref => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨R, rfl, hinner⟩
      | bot => simp [Value.childAt] at hchild
      | fst => simp [Value.childAt] at hchild
      | snd => simp [Value.childAt] at hchild

theorem subtypedValSequence.subtypeSteps
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {views : List BC.Value}
    (hseq : subtypedValSequence Γ Λ source views target) :
    SubtypeSteps Γ source target := by
  induction views generalizing Λ source with
  | nil =>
      simp only [subtypedValSequence] at hseq
      subst target
      exact .refl
  | cons τ views ih =>
      simp only [subtypedValSequence] at hseq
      obtain ⟨next, hsub, hto, hrest⟩ := hseq
      exact .trans (.step hsub) (ih hrest)

theorem subtypedValSequence.sharedLoanUnique
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {views : List BC.Value}
    (hseq : subtypedValSequence Γ Λ source views target)
    (huniq : source.SharedLoanUnique) :
    target.SharedLoanUnique := by
  induction views generalizing Λ source with
  | nil =>
      simp only [subtypedValSequence] at hseq
      subst target
      exact huniq
  | cons τ views ih =>
      simp only [subtypedValSequence] at hseq
      obtain ⟨next, hsub, hto, hrest⟩ := hseq
      exact ih hrest (hsub.sharedLoanUnique_of_retarget huniq)

theorem SubtypeSteps.wellFormed_of_le
    {Γ Δ : BC.LftCtx} {source target : Value}
    (hsteps : SubtypeSteps Γ source target)
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (hwf : source.WellFormed Δ) :
    target.WellFormed Δ := by
  induction hsteps with
  | refl =>
      exact hwf
  | step hsub =>
      exact Value.WellFormed.subtype_of_le hΓΔ hwf hsub
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      exact ih₁₂ (ih₀₁ hwf)

theorem SubtypeSteps.sharedSubtype_of_le
    {Γ Δ : BC.LftCtx} {source target : Value}
    (hsteps : SubtypeSteps Γ source target)
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (hwf : source.WellFormed Δ)
    {τ : BC.Value}
    (hview : SharedSubtypeVT Δ source τ) :
    SharedSubtypeVT Δ target τ := by
  induction hsteps with
  | refl =>
      exact hview
  | step hsub =>
      exact hview.subtype_of_le hΓΔ hwf hsub
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
      have hview₁ := ih₀₁ hwf hview
      have hwf₁ := h₀₁.wellFormed_of_le hΓΔ hwf
      exact ih₁₂ hwf₁ hview₁

theorem SequenceLinks.borrowEdgeOrigin
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value}
    (hlinks : SequenceLinks Γ Λ source target)
    (huniq : source.MutBorrowUnique)
    {ℓ ℓ' : LoanId}
    (hedge : target.BorrowEdge ℓ ℓ') :
    source.BorrowEdge ℓ ℓ' := by
  have htargetUnique : target.MutBorrowUnique := by
    intro Q Q' k α₀ α'₀ α α' τ_p τ'_p
        current current' hread hread'
    obtain ⟨Q₀, β₀, β, σ_p, sourceCurrent,
        hsource, htrace⟩ :=
      hlinks.mutBorrowOrigins.read hread
    obtain ⟨Q₁, β'₀, β', σ'_p, sourceCurrent',
        hsource', htrace'⟩ :=
      hlinks.mutBorrowOrigins.read hread'
    have hsourceEq := huniq hsource hsource'
    have htraceEq :
        PathElems.borrowTrace Q' =
          PathElems.borrowTrace Q :=
      htrace'.symm.trans
        ((congrArg PathElems.borrowTrace hsourceEq).trans htrace)
    have hbranches :=
      PathElems.branches_eq_of_borrowTrace_eq htraceEq
    have hcomparable :=
      hread.comparable_of_branches_comparable hread'
        (Or.inl (by rw [hbranches]))
    exact Read.mutBorrow_paths_eq_of_comparable_trace
      hread hread' hcomparable htraceEq
  cases hedge with
  | @mutLoan Q R α₀ α τ_p current
      β₀ β τ_f τs houter hinner =>
      obtain ⟨Q₀, γ₀, γ, σ_p, sourceCurrent,
          hsource, htrace⟩ :=
        hlinks.mutBorrowOrigins.read houter
      obtain ⟨Q₁, δ, σ'_p, targetCurrent,
          htarget, htraceTarget, hle,
          hpromise, hsteps⟩ :=
        hlinks.mutBorrowTargets.read hsource
      have hpath := htargetUnique htarget houter
      subst Q
      have hvalue := Read.det htarget houter
      injection hvalue
      subst_vars
      obtain ⟨R₀, ε₀, ε, θ_f, θs, hsourceInner⟩ :=
        hsteps.mutLoanOrigin hinner
      exact .mutLoan hsource hsourceInner
  | @mutBorrow Q R α₀ β₀ α β τ_p τ'_p
      current inner houter hinner =>
      obtain ⟨Q₀, γ₀, γ, σ_p, sourceCurrent,
          hsource, htrace⟩ :=
        hlinks.mutBorrowOrigins.read houter
      obtain ⟨Q₁, δ, σ'_p, targetCurrent,
          htarget, htraceTarget, hle,
          hpromise, hsteps⟩ :=
        hlinks.mutBorrowTargets.read hsource
      have hpath := htargetUnique htarget houter
      subst Q
      have hvalue := Read.det htarget houter
      injection hvalue
      subst_vars
      obtain ⟨R₀, ε₀, ε, θ_p, sourceInner, hsourceInner⟩ :=
        hsteps.mutBorrowOrigin hinner
      exact .mutBorrow hsource hsourceInner

private theorem Value.virtualMutLoan_fakeMutLoan_sharedView
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {α₀ α : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed Γ)
    (htargetWf :
      (Value.fakeMutLoan β target).WellFormed Γ)
    (hseq :
      subtypedValSequence Γ Λ source (τ_f :: τs) target)
    (hto : ToBC target (latestFuture τ_f τs)) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Δ
        (.virtualMutLoan α₀ α source τ_f τs) τ →
      SharedSubtypeVT Δ (.fakeMutLoan β target) τ := by
  intro Δ τ hΓΔ hview
  have hsteps := hseq.subtypeSteps
  have htargetInnerWf : target.WellFormed Δ :=
    htargetWf.mono hΓΔ
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType
        (Value.virtualMutLoan α₀ α source τ_f τs) σ →
      CompatType (Value.fakeMutLoan β target) σ := by
    intro σ hcompat
    obtain ⟨σ_v, htoSource, hc⟩ := hcompat
    have hshape :
        (Value.fakeMutLoan β target).toBC.shape = σ.shape := by
      calc
        (Value.fakeMutLoan β target).toBC.shape =
            (Value.virtualMutLoan α₀ α source τ_f τs).toBC.shape := by
              simp only [Value.toBC]
              rw [hto.toBC_eq]
              rfl
        _ = σ_v.shape :=
          congrArg BC.Value.shape htoSource.toBC_eq
        _ = σ.shape := hc.toShape
    exact ⟨_, ToBC.total _,
      BC.Compat.ofShape hshape⟩
  cases hview with
  | virtualMutLoan hsource hle hmem hview =>
      injection hsource
      subst_vars
      obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ :=
        subtypedValSequence.exists_chain hseq
      have hsharedInner :=
        SharedSubtypeVT.chain_from_stored_view
          hfirst hlast hsubs htos
          (fun i hi hwf hshared =>
            hshared.subtype_of_le hΓΔ hwf (hsubs i hi))
          hΓΔ (hsourceWf.1.mono hΓΔ) hmem
          (fun hwf hto => by
            have hexact := hwf.shared_toBC
            rw [hto.toBC_eq] at hexact
            exact SharedSubtypeVT.trans hwf
              (.mutLoanRight rfl
                (hexact.mono (BC.Ctx.Le.kill_self Δ _)))
              hview)
      exact .fakeMutLoanSkip rfl hsharedInner
  | virtualMutLoanSkip hsource hinner =>
      injection hsource
      subst_vars
      exact .fakeMutLoanSkip rfl
        (hsteps.sharedSubtype_of_le hΓΔ
          (hsourceWf.1.mono hΓΔ) hinner)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.virtualMutLoan_fakeMutLoan_sharedView
          hΓ hsourceWf htargetWf hseq hto
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (Value.virtualMutLoan_fakeMutLoan_sharedView
          hΓ hsourceWf htargetWf hseq hto hΓΔ hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | lit hv hτ => cases hv
  | pair hv hτ hleft hright => cases hv
  | mutBorrow hv hτ hle hp hinner => cases hv
  | deadMutBorrow hv hτ hle hp hc => cases hv
  | deadMutBorrowSkip hv hinner => cases hv
  | shrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrowSkip hv hinner => cases hv
  | mutLoan hv hle hmem hshared => cases hv
  | fakeMutLoan hv hτ hle hinner => cases hv
  | fakeMutLoanSkip hv hinner => cases hv
  | shrLoan hv hτ hle hinner => cases hv
  | box hv hτ hinner => cases hv
  | botBot hv hτ hc => cases hv
  | botEnter hv hinner => cases hv
  | shrLoanLeft hv hinner => cases hv
termination_by Δ τ _ _ => sizeOf τ

theorem Value.EndTransform.virtualMutLoan_fakeMutLoan_general
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {α₀ α : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed Γ)
    (htargetWf :
      (Value.fakeMutLoan β target).WellFormed Γ)
    (hseq :
      subtypedValSequence Γ Λ source (τ_f :: τs) target)
    (hto : ToBC target (latestFuture τ_f τs))
    (hlinks : SequenceLinks Γ Λ source target)
    (hβ : BC.LftLe Γ β (some α)) :
    Value.EndTransform Γ Λ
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
      rw [hto.toBC_eq]
      exact .mutLoan rfl rfl hβ (.refl rfl)
    sharedView :=
      Value.virtualMutLoan_fakeMutLoan_sharedView
        hΓ hsourceWf htargetWf hseq hto
    placeEval := ?_
    mutLoanTargets := hwholeLinks.mutLoanTargets
    mutLoanOrigins := hwholeLinks.mutLoanOrigins
    mutBorrowTargets := ?_
    mutBorrowOrigins := hwholeLinks.mutBorrowOrigins
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh :=
      hwholeLinks.sharedLoanOriginsOrFresh
    sharedBorrowOrigins := hwholeLinks.sharedBorrowOrigins
    sharedLoanUnique := ?_
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.fakeMutLoan β target, π, .base hP rfl,
          fun hwf => ⟨htargetWf,
            fun hview =>
              Value.virtualMutLoan_fakeMutLoan_sharedView
                hΓ hsourceWf htargetWf hseq hto
                (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterVirtualMutLoan hv hallow hinner =>
        injection hv
        subst_vars
        obtain ⟨out', π', hinner', hstepsOut⟩ :=
          hsteps.placeEval_sameEnv hinner hcap _
        exact ⟨out', π',
          .enterFakeMutLoan rfl hinner',
          fun hwf => ⟨hstepsOut.wellFormed hwf,
            fun hview => hstepsOut.sharedSubtype hwf hview⟩⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hPk hallow hinner => cases hv
    | enterDeadMutBorrow hv hallow hinner => cases hv
    | enterDeadShrBorrow hv hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | fieldFst hv hP hinner => cases hv
    | fieldSnd hv hP hinner => cases hv
  · constructor
    intro Q ℓ γ₀ γ σ_p current hread
    obtain ⟨Q', δ, σ'_p, current', htarget,
        htrace, hle, hpromise, hcurrent⟩ :=
      hwholeLinks.mutBorrowTargets.read hread
    exact ⟨Q', δ, σ'_p, current', htarget,
      htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ γ inner hread husable
    obtain ⟨Q', δ, inner', htarget, hbranches,
        hle, hinnerSteps⟩ :=
      hwholeLinks.sharedLoanTargets.read hread husable
    have hinnerWf :=
      hsourceWf.read
        (hread.append
          (.shrLoan rfl rfl (.base rfl rfl)))
    exact ⟨Q', δ, inner', htarget, hbranches, hle,
      fun hview => hinnerSteps.sharedSubtype hinnerWf hview,
      fun hpe hcap => by
        obtain ⟨out', π', hpe', hstepsOut⟩ :=
          hinnerSteps.placeEval_sameEnv hpe hcap _
        exact ⟨out', π', hpe',
          fun hwf => ⟨hstepsOut.wellFormed hwf,
            fun hview => hstepsOut.sharedSubtype hwf hview⟩⟩⟩
  · intro huniq
    have hsourceInnerUnique : source.SharedLoanUnique := by
      intro Q Q' ℓ γ γ' inner inner' hread hread'
      have hpath := huniq
        (.virtualMutLoan rfl rfl hread)
        (.virtualMutLoan rfl rfl hread')
      injection hpath
    have htargetInnerUnique : target.SharedLoanUnique :=
      hseq.sharedLoanUnique hsourceInnerUnique
    intro Q Q' ℓ γ γ' inner inner' hread hread'
    obtain ⟨R, rfl, hinner⟩ :=
      hread.fakeMutLoan_inner_vtf (by simp)
    obtain ⟨R', rfl, hinner'⟩ :=
      hread'.fakeMutLoan_inner_vtf (by simp)
    exact congrArg (fun S => .loan :: S)
      (htargetInnerUnique hinner hinner')
  · intro huniq ℓ ℓ' hedge
    exact hwholeLinks.borrowEdgeOrigin huniq hedge

end BorrowCheck.LLBCA
