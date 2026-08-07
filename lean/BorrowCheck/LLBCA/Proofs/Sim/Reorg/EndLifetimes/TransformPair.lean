import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preserve

namespace BorrowCheck.LLBCA

private theorem Read.pair_root_or_branch
    {left right r : Value} {Q : BC.PathElems}
    (hread : Read (.pair left right) Q r) :
    (Q = [] ∧ r = .pair left right) ∨
    (∃ R, Q = .fst :: R ∧ Read left R r) ∨
    ∃ R, Q = .snd :: R ∧ Read right R r := by
  cases Q with
  | nil =>
      exact Or.inl ⟨rfl, Read.det hread (.base rfl rfl)⟩
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ := Read.cons_iff.mp hread
      cases e with
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | fst =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact Or.inr (Or.inl ⟨R, rfl, hinner⟩)
      | snd =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact Or.inr (Or.inr ⟨R, rfl, hinner⟩)

private theorem Value.EndTransform.pairLeft_sharedView
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target right : Value}
    (h : Value.EndTransform Γ Λ source target) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Δ (.pair source right) τ →
      SharedSubtypeVT Δ (.pair target right) τ := by
  intro Δ τ hΓΔ hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (Value.pair source right) σ →
      CompatType (Value.pair target right) σ := by
    intro σ hsourceCompat
    obtain ⟨σ_v, hto, hc⟩ := hsourceCompat
    have hc' : BC.Compat (Value.pair source right).toBC σ := by
      rw [hto.toBC_eq]
      exact hc
    have hsub :
        BC.Subtype Δ (Value.pair target right).toBC
          (Value.pair source right).toBC :=
      .pair rfl rfl (h.subtypeBack.mono hΓΔ) (.refl rfl)
    exact ⟨_, ToBC.total _, BC.Compat.trans hsub.toCompat hc'⟩
  cases hview with
  | pair hv hτ hleft hright =>
      injection hv
      subst_vars
      exact .pair rfl rfl (h.sharedView hΓΔ hleft) hright
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.pairLeft_sharedView
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (h.pairLeft_sharedView hΓΔ hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hv hτ => cases hv
  | mutBorrow hv hτ hle hp hinner => cases hv
  | deadMutBorrow hv hτ hle hp hc => cases hv
  | deadMutBorrowSkip hv hinner => cases hv
  | shrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrowSkip hv hinner => cases hv
  | mutLoan hv hle hmem hshared => cases hv
  | virtualMutLoan hv hle hmem hshared => cases hv
  | fakeMutLoan hv hτ hle hinner => cases hv
  | virtualMutLoanSkip hv hinner => cases hv
  | fakeMutLoanSkip hv hinner => cases hv
  | shrLoan hv hτ hle hinner => cases hv
  | box hv hτ hinner => cases hv
  | botBot hv hτ hc => cases hv
  | botEnter hv hinner => cases hv
  | shrLoanLeft hv hinner => cases hv
termination_by Δ τ _ _ => sizeOf τ

theorem Value.EndTransform.pairLeft
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target right : Value}
    (h : Value.EndTransform Γ Λ source target)
    (hsourceLoans : (Value.pair source right).loanSet ⊆ Λ)
    (hsourceWf : (Value.pair source right).WellFormed Γ)
    (htargetWf : (Value.pair target right).WellFormed Γ) :
    Value.EndTransform Γ Λ
      (.pair source right) (.pair target right) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := .pair rfl rfl h.subtypeBack (.refl rfl)
    sharedView := h.pairLeft_sharedView
    placeEval := ?_
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    sharedLoanUnique := ?_
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.pair target right, π, .base hP rfl,
          fun hwf => ⟨htargetWf,
            fun hview => h.pairLeft_sharedView
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | fieldFst hv hP hinner =>
        injection hv
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeEval hinner hcap
        exact ⟨out', π', .fieldFst rfl rfl hinner', hpres⟩
    | fieldSnd hv hP hinner =>
        injection hv
        subst_vars
        exact ⟨out, π_out, .fieldSnd rfl rfl hinner,
          fun hwf => ⟨hwf, fun hview => hview⟩⟩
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
  · constructor
    intro Q ℓ α₀ α τ_f τs hread
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · obtain ⟨R', β, τs', htarget, hbranches, hle, hsub⟩ :=
        h.mutLoanTargets.read hleft
      exact ⟨.fst :: R', β, τs', .fieldFst rfl rfl htarget,
        by simpa using hbranches, hle, hsub⟩
    · exact ⟨.snd :: R, α, τs, .fieldSnd rfl rfl hright,
        rfl, .refl rfl, .refl rfl⟩
  · constructor
    intro Q ℓ α₀ α τ_f τs hread
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · obtain ⟨R₀, β, τs₀, hsource, hbranches, hle, hsub⟩ :=
        h.mutLoanOrigins.read hleft
      exact ⟨.fst :: R₀, β, τs₀, .fieldFst rfl rfl hsource,
        by simpa using hbranches, hle, hsub⟩
    · exact ⟨.snd :: R, α, τs, .fieldSnd rfl rfl hright,
        rfl, .refl rfl, .refl rfl⟩
  · constructor
    intro Q ℓ α₀ α τ_p current hread
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · obtain ⟨R', β, τ'_p, current', htarget,
          htrace, hle, hpromise⟩ :=
        h.mutBorrowTargets.read hleft
      exact ⟨.fst :: R', β, τ'_p, current',
        .fieldFst rfl rfl htarget,
        by simpa using htrace, hle, hpromise⟩
    · exact ⟨.snd :: R, α, τ_p, current,
        .fieldSnd rfl rfl hright,
        rfl, .refl rfl, .refl rfl⟩
  · constructor
    intro Q ℓ α₀ α τ_p current hread
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · obtain ⟨R₀, β₀, β, σ_p, sourceCurrent,
          hsource, htrace⟩ :=
        h.mutBorrowOrigins.read hleft
      exact ⟨.fst :: R₀, β₀, β, σ_p, sourceCurrent,
        .fieldFst rfl rfl hsource, by simpa using htrace⟩
    · exact ⟨.snd :: R, α₀, α, τ_p, current,
        .fieldSnd rfl rfl hright, rfl⟩
  · constructor
    intro Q ℓ α inner hread husable
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · obtain ⟨R', β, inner', htarget, hbranches,
          hle, hview, hplace⟩ :=
        h.sharedLoanTargets.read hleft husable
      exact ⟨.fst :: R', β, inner', .fieldFst rfl rfl htarget,
        by simpa using hbranches, hle, hview, hplace⟩
    · exact ⟨.snd :: R, α, inner, .fieldSnd rfl rfl hright,
        rfl, .refl rfl, fun hview => hview,
        fun hpe hcap => ⟨_, _, hpe,
          fun hwf => ⟨hwf, fun hview => hview⟩⟩⟩
  · constructor
    intro Q ℓ α inner hread
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · rcases h.sharedLoanOriginsOrFresh.read hleft with
        ⟨R₀, β, sourceInner, hsource, hbranches⟩ | hfresh
      · exact Or.inl ⟨.fst :: R₀, β, sourceInner,
          .fieldFst rfl rfl hsource, by simpa using hbranches⟩
      · exact Or.inr hfresh
    · exact Or.inl ⟨.snd :: R, α, inner,
        .fieldSnd rfl rfl hright, rfl⟩
  · constructor
    intro Q ℓ P α₀ τ₀ α τ hread
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · obtain ⟨R₀, β, σ, hsource, hbranches, hle, hsub⟩ :=
        h.sharedBorrowOrigins.read hleft
      exact ⟨.fst :: R₀, β, σ, .fieldFst rfl rfl hsource,
        by simpa using hbranches, hle, hsub⟩
    · exact ⟨.snd :: R, α, τ, .fieldSnd rfl rfl hright,
        rfl, .refl rfl, .refl rfl⟩
  · intro huniq Q Q' ℓ α α' inner inner' hread hread'
    have hsourceLeftUnique : source.SharedLoanUnique := by
      intro S S' k β β' v v' hs hs'
      have hpath := huniq
        (.fieldFst rfl rfl hs) (.fieldFst rfl rfl hs')
      injection hpath
    have htargetLeftUnique : target.SharedLoanUnique :=
      h.sharedLoanUnique hsourceLeftUnique
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · rcases hread'.pair_root_or_branch with
        ⟨hQ', hroot'⟩ | ⟨R', rfl, hleft'⟩ |
          ⟨R', rfl, hright'⟩
      · subst Q'
        simp at hroot'
      · exact congrArg (fun S => .fst :: S)
          (htargetLeftUnique hleft hleft')
      · rcases h.sharedLoanOriginsOrFresh.read hleft with
          ⟨S, β, w, hsource, hbranches⟩ | hfresh
        · have hpath := huniq (.fieldFst rfl rfl hsource)
            (.fieldSnd rfl rfl hright')
          simp at hpath
        · have hmem : ℓ ∈ (Value.pair source right).loanSet :=
            by
              have hmemList :
                  ℓ ∈ (Value.pair source right).loans :=
                (Read.fieldSnd rfl rfl hright').loans_subset ℓ
                  (by simp [Value.loans])
              simpa [Value.loanSet] using hmemList
          exact (hfresh (hsourceLoans hmem)).elim
    · rcases hread'.pair_root_or_branch with
        ⟨hQ', hroot'⟩ | ⟨R', rfl, hleft'⟩ |
          ⟨R', rfl, hright'⟩
      · subst Q'
        simp at hroot'
      · rcases h.sharedLoanOriginsOrFresh.read hleft' with
          ⟨S, β, w, hsource, hbranches⟩ | hfresh
        · have hpath := huniq (.fieldSnd rfl rfl hright)
            (.fieldFst rfl rfl hsource)
          simp at hpath
        · have hmem : ℓ ∈ (Value.pair source right).loanSet :=
            by
              have hmemList :
                  ℓ ∈ (Value.pair source right).loans :=
                (Read.fieldSnd rfl rfl hright).loans_subset ℓ
                  (by simp [Value.loans])
              simpa [Value.loanSet] using hmemList
          exact (hfresh (hsourceLoans hmem)).elim
      · exact huniq (.fieldSnd rfl rfl hright)
          (.fieldSnd rfl rfl hright')
  · intro huniq sourceId targetId hedge
    have hsourceLeftUnique : source.MutBorrowUnique := by
      intro Q Q' k α₀ α'₀ α α' τ_p τ'_p
          current current' hread hread'
      have hpath := huniq
        (.fieldFst rfl rfl hread) (.fieldFst rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R α₀ α τ_p current
        β₀ β τ_f τs houter hinner =>
        rcases houter.pair_root_or_branch with
          ⟨hQ, hroot⟩ | ⟨S, rfl, hleft⟩ | ⟨S, rfl, hright⟩
        · subst Q
          simp at hroot
        · have hedgeLeft : target.BorrowEdge sourceId targetId :=
            .mutLoan hleft hinner
          cases h.borrowEdgeOrigin hsourceLeftUnique hedgeLeft with
          | @mutLoan U V γ₀ γ σ_p sourceCurrent
              δ₀ δ σ_f σs hsourceOuter hsourceInner =>
              exact .mutLoan (.fieldFst rfl rfl hsourceOuter)
                hsourceInner
          | @mutBorrow U V γ₀ δ₀ γ δ σ_p θ_p
              sourceCurrent sourceInner hsourceOuter hsourceInner =>
              exact .mutBorrow (.fieldFst rfl rfl hsourceOuter)
                hsourceInner
        · exact .mutLoan (.fieldSnd rfl rfl hright) hinner
    | @mutBorrow Q R α₀ β₀ α β τ_p τ'_p
        current inner houter hinner =>
        rcases houter.pair_root_or_branch with
          ⟨hQ, hroot⟩ | ⟨S, rfl, hleft⟩ | ⟨S, rfl, hright⟩
        · subst Q
          simp at hroot
        · have hedgeLeft : target.BorrowEdge sourceId targetId :=
            .mutBorrow hleft hinner
          cases h.borrowEdgeOrigin hsourceLeftUnique hedgeLeft with
          | @mutLoan U V γ₀ γ σ_p sourceCurrent
              δ₀ δ σ_f σs hsourceOuter hsourceInner =>
              exact .mutLoan (.fieldFst rfl rfl hsourceOuter)
                hsourceInner
          | @mutBorrow U V γ₀ δ₀ γ δ σ_p θ_p
              sourceCurrent sourceInner hsourceOuter hsourceInner =>
              exact .mutBorrow (.fieldFst rfl rfl hsourceOuter)
                hsourceInner
        · exact .mutBorrow (.fieldSnd rfl rfl hright) hinner

private theorem Value.EndTransform.pairRight_sharedView
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {left source target : Value}
    (h : Value.EndTransform Γ Λ source target) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Δ (.pair left source) τ →
      SharedSubtypeVT Δ (.pair left target) τ := by
  intro Δ τ hΓΔ hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (Value.pair left source) σ →
      CompatType (Value.pair left target) σ := by
    intro σ hsourceCompat
    obtain ⟨σ_v, hto, hc⟩ := hsourceCompat
    have hc' : BC.Compat (Value.pair left source).toBC σ := by
      rw [hto.toBC_eq]
      exact hc
    have hsub :
        BC.Subtype Δ (Value.pair left target).toBC
          (Value.pair left source).toBC :=
      .pair rfl rfl (.refl rfl) (h.subtypeBack.mono hΓΔ)
    exact ⟨_, ToBC.total _, BC.Compat.trans hsub.toCompat hc'⟩
  cases hview with
  | pair hv hτ hleft hright =>
      injection hv
      subst_vars
      exact .pair rfl rfl hleft (h.sharedView hΓΔ hright)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.pairRight_sharedView
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (h.pairRight_sharedView hΓΔ hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hv hτ => cases hv
  | mutBorrow hv hτ hle hp hinner => cases hv
  | deadMutBorrow hv hτ hle hp hc => cases hv
  | deadMutBorrowSkip hv hinner => cases hv
  | shrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrowSkip hv hinner => cases hv
  | mutLoan hv hle hmem hshared => cases hv
  | virtualMutLoan hv hle hmem hshared => cases hv
  | fakeMutLoan hv hτ hle hinner => cases hv
  | virtualMutLoanSkip hv hinner => cases hv
  | fakeMutLoanSkip hv hinner => cases hv
  | shrLoan hv hτ hle hinner => cases hv
  | box hv hτ hinner => cases hv
  | botBot hv hτ hc => cases hv
  | botEnter hv hinner => cases hv
  | shrLoanLeft hv hinner => cases hv
termination_by Δ τ _ _ => sizeOf τ

theorem Value.EndTransform.pairRight
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {left source target : Value}
    (h : Value.EndTransform Γ Λ source target)
    (hsourceLoans : (Value.pair left source).loanSet ⊆ Λ)
    (hsourceWf : (Value.pair left source).WellFormed Γ)
    (htargetWf : (Value.pair left target).WellFormed Γ) :
    Value.EndTransform Γ Λ
      (.pair left source) (.pair left target) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := .pair rfl rfl (.refl rfl) h.subtypeBack
    sharedView := h.pairRight_sharedView
    placeEval := ?_
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    sharedLoanUnique := ?_
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.pair left target, π, .base hP rfl,
          fun hwf => ⟨htargetWf,
            fun hview => h.pairRight_sharedView
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | fieldFst hv hP hinner =>
        injection hv
        subst_vars
        exact ⟨out, π_out, .fieldFst rfl rfl hinner,
          fun hwf => ⟨hwf, fun hview => hview⟩⟩
    | fieldSnd hv hP hinner =>
        injection hv
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeEval hinner hcap
        exact ⟨out', π', .fieldSnd rfl rfl hinner', hpres⟩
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
  · constructor
    intro Q ℓ α₀ α τ_f τs hread
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · exact ⟨.fst :: R, α, τs, .fieldFst rfl rfl hleft,
        rfl, .refl rfl, .refl rfl⟩
    · obtain ⟨R', β, τs', htarget, hbranches, hle, hsub⟩ :=
        h.mutLoanTargets.read hright
      exact ⟨.snd :: R', β, τs', .fieldSnd rfl rfl htarget,
        by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q ℓ α₀ α τ_f τs hread
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · exact ⟨.fst :: R, α, τs, .fieldFst rfl rfl hleft,
        rfl, .refl rfl, .refl rfl⟩
    · obtain ⟨R₀, β, τs₀, hsource, hbranches, hle, hsub⟩ :=
        h.mutLoanOrigins.read hright
      exact ⟨.snd :: R₀, β, τs₀, .fieldSnd rfl rfl hsource,
        by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q ℓ α₀ α τ_p current hread
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · exact ⟨.fst :: R, α, τ_p, current,
        .fieldFst rfl rfl hleft,
        rfl, .refl rfl, .refl rfl⟩
    · obtain ⟨R', β, τ'_p, current', htarget,
          htrace, hle, hpromise⟩ :=
        h.mutBorrowTargets.read hright
      exact ⟨.snd :: R', β, τ'_p, current',
        .fieldSnd rfl rfl htarget,
        by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ α₀ α τ_p current hread
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · exact ⟨.fst :: R, α₀, α, τ_p, current,
        .fieldFst rfl rfl hleft, rfl⟩
    · obtain ⟨R₀, β₀, β, σ_p, sourceCurrent,
          hsource, htrace⟩ :=
        h.mutBorrowOrigins.read hright
      exact ⟨.snd :: R₀, β₀, β, σ_p, sourceCurrent,
        .fieldSnd rfl rfl hsource, by simpa using htrace⟩
  · constructor
    intro Q ℓ α inner hread husable
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · exact ⟨.fst :: R, α, inner, .fieldFst rfl rfl hleft,
        rfl, .refl rfl, fun hview => hview,
        fun hpe hcap => ⟨_, _, hpe,
          fun hwf => ⟨hwf, fun hview => hview⟩⟩⟩
    · obtain ⟨R', β, inner', htarget, hbranches,
          hle, hview, hplace⟩ :=
        h.sharedLoanTargets.read hright husable
      exact ⟨.snd :: R', β, inner', .fieldSnd rfl rfl htarget,
        by simpa using hbranches, hle, hview, hplace⟩
  · constructor
    intro Q ℓ α inner hread
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · exact Or.inl ⟨.fst :: R, α, inner,
        .fieldFst rfl rfl hleft, rfl⟩
    · rcases h.sharedLoanOriginsOrFresh.read hright with
        ⟨R₀, β, sourceInner, hsource, hbranches⟩ | hfresh
      · exact Or.inl ⟨.snd :: R₀, β, sourceInner,
          .fieldSnd rfl rfl hsource, by simpa using hbranches⟩
      · exact Or.inr hfresh
  · constructor
    intro Q ℓ P α₀ τ₀ α τ hread
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · exact ⟨.fst :: R, α, τ, .fieldFst rfl rfl hleft,
        rfl, .refl rfl, .refl rfl⟩
    · obtain ⟨R₀, β, σ, hsource, hbranches, hle, hsub⟩ :=
        h.sharedBorrowOrigins.read hright
      exact ⟨.snd :: R₀, β, σ, .fieldSnd rfl rfl hsource,
        by simpa using hbranches, hle, hsub⟩
  · intro huniq Q Q' ℓ α α' inner inner' hread hread'
    have hsourceRightUnique : source.SharedLoanUnique := by
      intro S S' k β β' v v' hs hs'
      have hpath := huniq
        (.fieldSnd rfl rfl hs) (.fieldSnd rfl rfl hs')
      injection hpath
    have htargetRightUnique : target.SharedLoanUnique :=
      h.sharedLoanUnique hsourceRightUnique
    rcases hread.pair_root_or_branch with
      ⟨hQ, hroot⟩ | ⟨R, rfl, hleft⟩ | ⟨R, rfl, hright⟩
    · subst Q
      simp at hroot
    · rcases hread'.pair_root_or_branch with
        ⟨hQ', hroot'⟩ | ⟨R', rfl, hleft'⟩ |
          ⟨R', rfl, hright'⟩
      · subst Q'
        simp at hroot'
      · exact huniq (.fieldFst rfl rfl hleft)
          (.fieldFst rfl rfl hleft')
      · rcases h.sharedLoanOriginsOrFresh.read hright' with
          ⟨S, β, w, hsource, hbranches⟩ | hfresh
        · have hpath := huniq (.fieldFst rfl rfl hleft)
            (.fieldSnd rfl rfl hsource)
          simp at hpath
        · have hmemList :
              ℓ ∈ (Value.pair left source).loans :=
            (Read.fieldFst rfl rfl hleft).loans_subset ℓ
              (by simp [Value.loans])
          have hmem : ℓ ∈ (Value.pair left source).loanSet := by
            simpa [Value.loanSet] using hmemList
          exact (hfresh (hsourceLoans hmem)).elim
    · rcases hread'.pair_root_or_branch with
        ⟨hQ', hroot'⟩ | ⟨R', rfl, hleft'⟩ |
          ⟨R', rfl, hright'⟩
      · subst Q'
        simp at hroot'
      · rcases h.sharedLoanOriginsOrFresh.read hright with
          ⟨S, β, w, hsource, hbranches⟩ | hfresh
        · have hpath := huniq (.fieldSnd rfl rfl hsource)
            (.fieldFst rfl rfl hleft')
          simp at hpath
        · have hmemList :
              ℓ ∈ (Value.pair left source).loans :=
            (Read.fieldFst rfl rfl hleft').loans_subset ℓ
              (by simp [Value.loans])
          have hmem : ℓ ∈ (Value.pair left source).loanSet := by
            simpa [Value.loanSet] using hmemList
          exact (hfresh (hsourceLoans hmem)).elim
      · exact congrArg (fun S => .snd :: S)
          (htargetRightUnique hright hright')
  · intro huniq sourceId targetId hedge
    have hsourceRightUnique : source.MutBorrowUnique := by
      intro Q Q' k α₀ α'₀ α α' τ_p τ'_p
          current current' hread hread'
      have hpath := huniq
        (.fieldSnd rfl rfl hread) (.fieldSnd rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R α₀ α τ_p current
        β₀ β τ_f τs houter hinner =>
        rcases houter.pair_root_or_branch with
          ⟨hQ, hroot⟩ | ⟨S, rfl, hleft⟩ | ⟨S, rfl, hright⟩
        · subst Q
          simp at hroot
        · exact .mutLoan (.fieldFst rfl rfl hleft) hinner
        · have hedgeRight : target.BorrowEdge sourceId targetId :=
            .mutLoan hright hinner
          cases h.borrowEdgeOrigin hsourceRightUnique hedgeRight with
          | @mutLoan U V γ₀ γ σ_p sourceCurrent
              δ₀ δ σ_f σs hsourceOuter hsourceInner =>
              exact .mutLoan (.fieldSnd rfl rfl hsourceOuter)
                hsourceInner
          | @mutBorrow U V γ₀ δ₀ γ δ σ_p θ_p
              sourceCurrent sourceInner hsourceOuter hsourceInner =>
              exact .mutBorrow (.fieldSnd rfl rfl hsourceOuter)
                hsourceInner
    | @mutBorrow Q R α₀ β₀ α β τ_p τ'_p
        current inner houter hinner =>
        rcases houter.pair_root_or_branch with
          ⟨hQ, hroot⟩ | ⟨S, rfl, hleft⟩ | ⟨S, rfl, hright⟩
        · subst Q
          simp at hroot
        · exact .mutBorrow (.fieldFst rfl rfl hleft) hinner
        · have hedgeRight : target.BorrowEdge sourceId targetId :=
            .mutBorrow hright hinner
          cases h.borrowEdgeOrigin hsourceRightUnique hedgeRight with
          | @mutLoan U V γ₀ γ σ_p sourceCurrent
              δ₀ δ σ_f σs hsourceOuter hsourceInner =>
              exact .mutLoan (.fieldSnd rfl rfl hsourceOuter)
                hsourceInner
          | @mutBorrow U V γ₀ δ₀ γ δ σ_p θ_p
              sourceCurrent sourceInner hsourceOuter hsourceInner =>
              exact .mutBorrow (.fieldSnd rfl rfl hsourceOuter)
                hsourceInner

end BorrowCheck.LLBCA
