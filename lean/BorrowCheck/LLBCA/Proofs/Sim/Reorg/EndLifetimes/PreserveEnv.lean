import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preserve

namespace BorrowCheck.LLBCA

def Env.NoHardShrBorrow
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {π : BC.Path} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value},
    EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) →
    α₀ ∉ Alpha

theorem Env.hardShrBorrow_or_noHard
    {Alpha : Finset Lifetime} {Ω : Env} :
    (∃ (π : BC.Path) (ℓ : LoanId) (P : Projs)
      (α₀ : Lifetime) (τ₀ : BC.Value)
      (α : Option Lifetime) (τ : BC.Value),
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) ∧
      α₀ ∈ Alpha) ∨
    Ω.NoHardShrBorrow Alpha := by
  classical
  by_cases h : ∃ (π : BC.Path) (ℓ : LoanId) (P : Projs)
      (α₀ : Lifetime) (τ₀ : BC.Value)
      (α : Option Lifetime) (τ : BC.Value),
      EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ) ∧
      α₀ ∈ Alpha
  · exact Or.inl h
  · apply Or.inr
    intro π ℓ P α₀ τ₀ α τ hread hmem
    exact h ⟨π, ℓ, P, α₀, τ₀, α, τ, hread, hmem⟩

theorem PlaceEval.retargetEndEnv
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (hwf : Env.WellFormed (Γ.killSet Alpha) Ω)
    (hvalid : Env.AllValidLifetimes Γ Ω)
    (hnosb : Ω.NoHardShrBorrow Alpha)
    (htransform : Env.RootEndTransform
      (Γ.killSet Alpha) Ω Ω'
      changed binder source target)
    {π π_out ρ : BC.Path} {v out : Value}
    {P : Projs} {capa : Capa}
    (hpe : PlaceEval (Γ.killSet Alpha) Ω
      π v P capa out π_out)
    (hroot : EnvRead Ω ρ v)
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (pre' : BC.Path) :
    ∃ out' π',
      PlaceEval (Γ.killSet Alpha) Ω'
        pre' v P capa out' π' ∧
      (out.WellFormed (Γ.killSet Alpha) →
        out'.WellFormed (Γ.killSet Alpha) ∧
        ∀ {τ : BC.Value},
          SharedSubtypeVT (Γ.killSet Alpha) out τ →
          SharedSubtypeVT (Γ.killSet Alpha) out' τ) := by
  induction hpe generalizing ρ pre' with
  | base hP hout =>
      exact ⟨_, pre', .base hP hout,
        fun hwf => ⟨hwf, fun hview => hview⟩⟩
  | derefBox hv hP hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.derefBox rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.deref])
      exact ⟨out', π', .derefBox rfl hP hpe', hview⟩
  | derefMutBorrow hv hP hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.deref])
      exact ⟨out', π',
        .derefMutBorrow rfl hP hallow hpe', hview⟩
  | derefMutBorrowDerefCapa hv hP hk hle hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.deref])
      exact ⟨out', π',
        .derefMutBorrowDerefCapa rfl hP hk hle hpe',
        hview⟩
  | @derefShrBorrow π π_out π_inner v v_l out
      ℓ P_b α₀ τ₀ α β τ P' P_k capa
      hv hloan hPk hallow hinner ih =>
      subst hv
      obtain ⟨π_l, π_a, β₀, v_l₀, v_a,
          hloan₀, hα₀β₀, hpe₀, hshared⟩ :=
        hwf.sbToSl hroot
      have hloan₀' : EnvRead Ω π_l
          (.shrLoan ℓ β₀ v_l₀) := hloan₀
      have hloanPath : π_out = π_l :=
        hwf.slUnique hloan₀ hloan
      subst π_out
      have hloanValue := EnvRead.det hloan₀' hloan
      injection hloanValue
      subst_vars
      have hα₀Valid :=
        (hvalid.read hroot).1
      have hα₀Not := hnosb hroot
      have hα₀Live :
          BC.LftLive (Γ.killSet Alpha) α₀ :=
        ⟨hα₀Valid, hα₀Not⟩
      have husable :
          UsableSharedLifetime (Γ.killSet Alpha) β₀ :=
        ⟨α₀, hα₀Live, hα₀β₀⟩
      obtain ⟨π_l', γ, v_l', hloan',
          hposLoan, hbranchesLoan, hβγ,
          hloanView, hloanPlace⟩ :=
        htransform.sharedLoanTarget hloan₀ husable
      have hrootLoan := hloan₀'.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨mid, π_mid, hmid, hview₀⟩ :=
        ih hrootLoan hcap
          (π_l' ++ [BC.PathElem.loan])
      obtain ⟨out', π', hout, hview₁⟩ :=
        hloanPlace hmid hcap
      exact ⟨out', π',
        .derefShrBorrow rfl hloan' rfl hallow hout,
        fun hwfOut => by
          obtain ⟨hwfMid, hviews₀⟩ := hview₀ hwfOut
          obtain ⟨hwfOut', hviews₁⟩ := hview₁ hwfMid
          exact ⟨hwfOut', fun hview =>
            hviews₁ (hviews₀ hview)⟩⟩
  | enterDeadMutBorrow hv hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.deadMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.bot])
      exact ⟨out', π',
        .enterDeadMutBorrow rfl hallow hpe', hview⟩
  | enterDeadShrBorrow hv hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.deadShrBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.bot])
      exact ⟨out', π',
        .enterDeadShrBorrow rfl hallow hpe', hview⟩
  | enterSharedLoan hv hk hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.loan])
      exact ⟨out', π',
        .enterSharedLoan rfl hk hpe', hview⟩
  | enterVirtualMutLoan hv hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.loan])
      exact ⟨out', π',
        .enterVirtualMutLoan rfl hallow hpe', hview⟩
  | enterFakeMutLoan hv hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.loan])
      exact ⟨out', π',
        .enterFakeMutLoan rfl hpe', hview⟩
  | enterVirtualBottom hv hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.bot rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.bot])
      exact ⟨out', π',
        .enterVirtualBottom rfl hpe', hview⟩
  | fieldFst hv hP hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.fieldFst rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.fst])
      exact ⟨out', π', .fieldFst rfl hP hpe', hview⟩
  | fieldSnd hv hP hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.fieldSnd rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [BC.PathElem.snd])
      exact ⟨out', π', .fieldSnd rfl hP hpe', hview⟩

theorem Env.RootEndTransform.sbToSl
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform
      (Γ.killSet Alpha) Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed (Γ.killSet Alpha) Ω)
    (hvalid : Env.AllValidLifetimes Γ Ω)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    ∀ {π_b' : BC.Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α' : Option Lifetime} {τ' : BC.Value},
      EnvRead Ω' π_b'
        (.shrBorrow ℓ P α₀ τ₀ α' τ') →
      ∃ (π_l' π_a' : BC.Path) (β' : Option Lifetime)
        (v_l' v_a' : Value),
        EnvRead Ω' π_l' (.shrLoan ℓ β' v_l') ∧
        BC.LftLe (Γ.killSet Alpha) (some α₀) β' ∧
        PlaceEval (Γ.killSet Alpha) Ω'
          (π_l' ++ [BC.PathElem.loan])
          v_l' P (.deref α₀) v_a' π_a' ∧
        SharedSubtypeVT (Γ.killSet Alpha) v_a' τ₀ := by
  intro π_b' ℓ P α₀ τ₀ α' τ' hborrow'
  obtain ⟨π_b, α, τ, hborrow, hposBorrow,
      hbranchesBorrow, hα'α, hττ'⟩ :=
    h.sharedBorrowOrigin hborrow'
  obtain ⟨π_l, π_a, β, v_l, v_a,
      hloan, hα₀β, hpe, hshared⟩ :=
    hwf.sbToSl hborrow
  have hα₀Valid := (hvalid.read hborrow).1
  have hα₀Not := hnosb hborrow
  have hα₀Live :
      BC.LftLive (Γ.killSet Alpha) α₀ :=
    ⟨hα₀Valid, hα₀Not⟩
  have husable :
      UsableSharedLifetime (Γ.killSet Alpha) β :=
    ⟨α₀, hα₀Live, hα₀β⟩
  obtain ⟨π_l', γ, v_l', hloan', hposLoan,
      hbranchesLoan, hβγ, hloanView, hloanPlace⟩ :=
    h.sharedLoanTarget hloan husable
  have hrootLoan := hloan.append
    (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨mid, π_mid, hmid, hview₀⟩ :=
    hpe.retargetEndEnv hwf hvalid hnosb h
      hrootLoan (Or.inr ⟨α₀, rfl⟩)
      (π_l' ++ [BC.PathElem.loan])
  obtain ⟨v_a', π_a', hpe', hview₁⟩ :=
    hloanPlace hmid (Or.inr ⟨α₀, rfl⟩)
  obtain ⟨ρ_a, hread_a⟩ :=
    hpe.outputEnvRead hrootLoan
  have hwf_a := hwf.wellFormed_read hread_a
  obtain ⟨hwf_mid, hshared₀⟩ := hview₀ hwf_a
  obtain ⟨hwf_a', hshared₁⟩ := hview₁ hwf_mid
  exact ⟨π_l', π_a', γ, v_l', v_a',
    hloan', .trans hα₀β hβγ,
    hpe', hshared₁ (hshared₀ hshared)⟩

theorem Env.RootEndTransform.wellFormed
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform
      (Γ.killSet Alpha) Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed (Γ.killSet Alpha) Ω)
    (hvalid : Env.AllValidLifetimes Γ Ω)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    Env.WellFormed (Γ.killSet Alpha) Ω' := {
  bindingsWf := by
    rw [h.output]
    exact update_forall h.get hwf.bindingsWf
      h.transform.targetWf
  mlToMb := h.mlToMb hwf
  mbToMl := h.mbToMl hwf
  mlUnique := h.mlUnique hwf
  mbUnique := h.mbUnique hwf
  slUnique := h.slUnique hwf
  sbToSl := h.sbToSl hwf hvalid hnosb
}

theorem Env.RootEndTransform.sourceRootMutBorrowUnique
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed Γ Ω) :
    source.MutBorrowUnique := by
  intro Q Q' ℓ α₀ α'₀ α α' τ_p τ'_p
      current current' hread hread'
  have hpath :=
    hwf.mbUnique
      (EnvRead.base
        (π := ⟨changed, Q⟩)
        h.sourceLookup hread)
      (EnvRead.base
        (π := ⟨changed, Q'⟩)
        h.sourceLookup hread')
  injection hpath

theorem Env.RootEndTransform.directBorrowDepOrigin
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed Γ Ω)
    {ℓ ℓ' : LoanId}
    (hdep : DirectBorrowDep Ω' ℓ ℓ') :
    DirectBorrowDep Ω ℓ ℓ' := by
  cases hdep with
  | @mutLoan π Q sourceId targetId α₀ α
      α'₀ α' τ_p τ'_f τs' current
      hsource htarget houter hinner =>
      subst sourceId
      subst targetId
      cases houter with
      | @base root hlook houterRoot =>
          by_cases hpos : π.pos = changed
          · cases hpos
            have hroot : root = target :=
              Option.some.inj
                (hlook.symm.trans h.targetLookup)
            subst root
            have hedge :
                target.BorrowEdge ℓ ℓ' :=
              .mutLoan houterRoot hinner
            have hedgeSource :=
              h.transform.borrowEdgeOrigin
                (h.sourceRootMutBorrowUnique hwf) hedge
            cases hedgeSource with
            | @mutLoan R S β₀ β σ_p sourceCurrent
                β'₀ β' σ'_f σs hsourceOuter hsourceInner =>
                exact .mutLoan rfl rfl
                  (EnvRead.base
                    (π := ⟨π.pos, R⟩)
                    h.sourceLookup hsourceOuter)
                  hsourceInner
            | @mutBorrow R S β₀ β'₀ β β'
                σ_p σ'_p sourceCurrent sourceInner
                hsourceOuter hsourceInner =>
                exact .mutBorrow rfl rfl
                  (EnvRead.base
                    (π := ⟨π.pos, R⟩)
                    h.sourceLookup hsourceOuter)
                  hsourceInner
          · have hsourceLook :
                Ω.lookup π.pos = some root := by
              rw [← h.lookup_ne hpos]
              exact hlook
            exact .mutLoan rfl rfl
              (EnvRead.base hsourceLook houterRoot)
              hinner
  | @mutBorrow π Q sourceId targetId α₀ β₀
      α β τ_p τ'_p current inner
      hsource htarget houter hinner =>
      subst sourceId
      subst targetId
      cases houter with
      | @base root hlook houterRoot =>
          by_cases hpos : π.pos = changed
          · cases hpos
            have hroot : root = target :=
              Option.some.inj
                (hlook.symm.trans h.targetLookup)
            subst root
            have hedge :
                target.BorrowEdge ℓ ℓ' :=
              .mutBorrow houterRoot hinner
            have hedgeSource :=
              h.transform.borrowEdgeOrigin
                (h.sourceRootMutBorrowUnique hwf) hedge
            cases hedgeSource with
            | @mutLoan R S γ₀ γ σ_p sourceCurrent
                γ'₀ γ' σ'_f σs hsourceOuter hsourceInner =>
                exact .mutLoan rfl rfl
                  (EnvRead.base
                    (π := ⟨π.pos, R⟩)
                    h.sourceLookup hsourceOuter)
                  hsourceInner
            | @mutBorrow R S γ₀ γ'₀ γ γ'
                σ_p σ'_p sourceCurrent sourceInner
                hsourceOuter hsourceInner =>
                exact .mutBorrow rfl rfl
                  (EnvRead.base
                    (π := ⟨π.pos, R⟩)
                    h.sourceLookup hsourceOuter)
                  hsourceInner
          · have hsourceLook :
                Ω.lookup π.pos = some root := by
              rw [← h.lookup_ne hpos]
              exact hlook
            exact .mutBorrow rfl rfl
              (EnvRead.base hsourceLook houterRoot)
              hinner

theorem Env.RootEndTransform.borrowAcyclic
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed Γ Ω)
    (hacyc : Env.BorrowAcyclic Ω) :
    Env.BorrowAcyclic Ω' :=
  hacyc.of_direct_origin
    (fun hdep => Relation.TransGen.single
      (h.directBorrowDepOrigin hwf hdep))

theorem Env.RootEndTransform.noHardShrBorrow
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform Γ Ω Ω'
      changed binder source target)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    Ω'.NoHardShrBorrow Alpha := by
  intro π ℓ P α₀ τ₀ α τ hread
  obtain ⟨π₀, β, σ, hsource, hpos,
      hbranches, hle, hsub⟩ :=
    h.sharedBorrowOrigin hread
  exact hnosb hsource

end BorrowCheck.LLBCA
