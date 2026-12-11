module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.NoHardShrBorrow
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem PlaceEval.retargetEndEnv {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω true)
    (hcl : BC.Ctx.Le (Env.hctx (Γ.kill Alpha) Ω) (Γ.kill Alpha))
    (hnosb : Ω.NoHardShrBorrow (Γ.kill Alpha))
    (htransform : Env.RootEndTransform D Δ
      (Γ.kill Alpha) Ω Ω'
      changed binder source target)
    {π π_out ρ : Path} {v out : Value}
    {P : Projs} {capa : Capa}
    (hpe : PlaceEval (Γ.kill Alpha) Ω
      π v P capa out π_out)
    (hroot : EnvRead Ω ρ v)
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (pre' : Path) :
    ∃ out' π',
      PlaceEval (Γ.kill Alpha) Ω'
        pre' v P capa out' π' ∧
      Value.PlaceKept D Δ (Γ.kill Alpha) out out' := by
  induction hpe generalizing ρ pre' with
  | ifThenElse hv hi ih =>
      subst hv
      obtain ⟨out', π', he, ht⟩ := ih
        (hroot.append (.ifThenElse rfl rfl (.base rfl rfl))) hcap
        (pre' ++ [PathElem.ifThenElse])
      exact ⟨out', π', .ifThenElse rfl he, ht⟩
  | enterReservedLoan hv hk hi ih =>
      subst hv
      obtain ⟨out', π', he, ht⟩ := ih
        (hroot.append (.resLoan rfl rfl (.base rfl rfl))) hcap (pre' ++ [PathElem.loan])
      exact ⟨out', π', .enterReservedLoan rfl hk he, ht⟩
  | enterActivatedResLoan hv hi ih =>
      subst hv
      obtain ⟨out', π', he, ht⟩ := ih
        (hroot.append (.activatedResLoan rfl rfl (.base rfl rfl))) hcap (pre' ++ [PathElem.loan])
      exact ⟨out', π', .enterActivatedResLoan rfl he, ht⟩
  | enterActivatedResBorrow hv hi ih =>
      subst hv
      obtain ⟨out', π', he, ht⟩ := ih
        (hroot.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hcap (pre' ++ [PathElem.loan])
      exact ⟨out', π', .enterActivatedResBorrow rfl he, ht⟩
  | cyclicResBorrow hv hp hk hl hi ih =>
      obtain ⟨π_l, vis, β_l, ts, c, hl', hcur, hpos, htrace⟩ :=
        htransform.reservedRecordsRel.cyclicResLoan_target hl
      obtain ⟨mid, π_mid, hmid, ht₀⟩ := ih
        (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hcap (π_l ++ [PathElem.loan])
      obtain ⟨out', π', he, ht₁⟩ := hcur.placeEval hmid hcap
      refine ⟨out', π', .cyclicResBorrow hv hp hk hl' he, ?_⟩
      exact ht₀.trans ht₁
  | base hP hout =>
      exact ⟨_, pre', .base hP hout,
        Value.PlaceKept.refl _⟩
  | derefBox hv hP hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.derefBox rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.deref])
      exact ⟨out', π', .derefBox rfl hP hpe', hview⟩
  | derefMutBorrow hv hP hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.deref])
      exact ⟨out', π',
        .derefMutBorrow rfl hP hallow hpe', hview⟩
  | derefPinnedMutBorrow hv hP hk hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.pinnedMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.deref])
      exact ⟨out', π', .derefPinnedMutBorrow rfl hP hk hpe', hview⟩
  | derefMutBorrowDerefCapa hv hP hk hle hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.deref])
      exact ⟨out', π',
        .derefMutBorrowDerefCapa rfl hP hk hle hpe',
        hview⟩
  | @derefShrBorrow π π_out π_inner v v_l out
      ℓ α₀ τ₀ α β τ vis_b P' capa
      hv hloan hallow hinner ih =>
      subst hv
      obtain ⟨π_l, vis_l, β₀, v_l₀, hloan₀, hα₀β₀, -⟩ :=
        hwf.sbToSl_le hcl hroot
      have hloan₀' : EnvRead Ω π_l
          (.shrLoan vis_l ℓ β₀ v_l₀) := hloan₀
      have hloanPath : π_out = π_l :=
        hwf.slUnique hloan₀ hloan
      subst π_out
      have hloanValue := EnvRead.det hloan₀' hloan
      injection hloanValue
      subst_vars
      have hα₀Live :
          BC.LftLive (Γ.kill Alpha) α₀ :=
        hnosb hroot
      have husable :
          UsableSharedLifetime (Γ.kill Alpha) β₀ :=
        ⟨α₀, hα₀Live, hα₀β₀⟩
      obtain ⟨π_l', vis_l', γ, v_l', hloan',
          hposLoan, hbranchesLoan, hβγ,
          hloanView, hloanPlace⟩ :=
        htransform.sharedLoanTarget hloan₀ husable
      have hrootLoan := hloan₀'.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨mid, π_mid, hmid, hview₀⟩ :=
        ih hrootLoan hcap
          (π_l' ++ [PathElem.loan])
      obtain ⟨out', π', hout, hview₁⟩ :=
        hloanPlace hmid hcap
      exact ⟨out', π',
        .derefShrBorrow rfl hloan' hallow hout,
        hview₀.trans hview₁⟩
  | enterSharedLoan hv hk hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.loan])
      exact ⟨out', π',
        .enterSharedLoan rfl hk hpe', hview⟩
  | enterVirtualMutLoan hv hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.loan])
      exact ⟨out', π',
        .enterVirtualMutLoan rfl hallow hpe', hview⟩
  | enterFakeMutLoan hv hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.loan])
      exact ⟨out', π',
        .enterFakeMutLoan rfl hpe', hview⟩
  | @cyclicMutLoan π π_b π_out v v_c out vis ℓ Α_c α β
      τ_p_0 τ_p τ_bc_0 τ_bc τ_f τ_seq P capa
      hv hborrow hinner ih =>
      /- `PlaceProj-CyclicMutableLoan` jumps to the matching cyclic mutable
         borrow, exactly like `PlaceProj-Deref-SharedBorrow` jumps to the
         matching shared loan. The borrow is pushed forward by
         `cyclicMutBorrowTarget`; its retained value may itself have moved — a
         reorganization write can reach inside a cyclic mutable borrow — so the
         inner place evaluation is first replayed in `Ω'` at the *old* retained
         value and then transported by `Value.RetainedTransform.placeEval`. -/
      subst hv
      obtain ⟨π_b', β', τ'_p_0, τ'_p, τ'_bc_0, τ'_bc, v'_c, hborrow', hvalueTransform, _, _⟩ :=
        htransform.cyclicMutBorrowTarget hborrow
      have hrootBorrow := hborrow.append
        (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨mid, π_mid, hmid, hview₀⟩ :=
        ih hrootBorrow hcap (π_b' ++ [PathElem.cycle])
      obtain ⟨out', π', hout, hview₁⟩ :=
        hvalueTransform.placeEval hmid hcap
      exact ⟨out', π', .cyclicMutLoan rfl hborrow' hout,
        hview₀.trans hview₁⟩
  | enterVirtualBottom hv hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.bot rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.bot])
      exact ⟨out', π',
        .enterVirtualBottom rfl hpe', hview⟩
  | enterDeadMutBorrow hv hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.deadMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.bot])
      exact ⟨out', π',
        .enterDeadMutBorrow rfl hpe', hview⟩
  | enterDeadShrBorrow hv hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.deadShrBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.bot])
      exact ⟨out', π',
        .enterDeadShrBorrow rfl hpe', hview⟩
  | fieldTuple hv hlookup hP hinner ih =>
      rename_i innerPre innerOut root component output vs index
        projs rest capa'
      subst hv
      have hroot' := hroot.append
        (Read.fieldTuple rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.field _])
      exact ⟨out', π',
        .fieldTuple rfl hlookup hP hpe', hview⟩

  | fieldAdt hv hlookup hP hinner ih =>
      rename_i innerPre innerOut root component output vs index
        projs rest capa'
      subst hv
      have hroot' := hroot.append
        (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.field _])
      exact ⟨out', π',
        .fieldAdt rfl hlookup hP hpe', hview⟩
  | fieldVariants hv hlookup hP hinner ih =>
      rename_i innerPre innerOut root component output vs index
        projs rest capa'
      subst hv
      have hroot' := hroot.append
        (Read.fieldVariants rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.field _])
      exact ⟨out', π',
        .fieldVariants rfl hlookup hP hpe', hview⟩

private theorem Env.RootEndTransform.sbToSl {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ
      (Γ.kill Alpha) Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω true)
    (hcl : BC.Ctx.Le (Env.hctx (Γ.kill Alpha) Ω) (Γ.kill Alpha))
    (hnosb : Ω.NoHardShrBorrow (Γ.kill Alpha)) :
    ∀ {π_b' : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α' : Option Lifetime} {τ' : BC.Ty},
      EnvRead Ω' π_b'
        (.shrBorrow ℓ α₀ τ₀ α' τ') →
      ∃ (π_l' : Path) (vis' : Bool) (β' : Option Lifetime)
        (v_l' : Value),
        EnvRead Ω' π_l' (.shrLoan vis' ℓ β' v_l') ∧
        BC.LftLe (Γ.kill Alpha) (some α₀) β' ∧
        SharedSubtypeVT D Δ (Γ.kill Alpha) v_l' τ₀ := by
  intro π_b' ℓ α₀ τ₀ α' τ' hborrow'
  obtain ⟨π_b, α, τ, hborrow, -, -, -, -⟩ :=
    h.sharedBorrowOrigin hborrow'
  obtain ⟨π_l, vis_l, β, v_l, hloan, hα₀β, hshared⟩ :=
    hwf.sbToSl_le hcl hborrow
  have hα₀Live :
      BC.LftLive (Γ.kill Alpha) α₀ :=
    hnosb hborrow
  have husable :
      UsableSharedLifetime (Γ.kill Alpha) β :=
    ⟨α₀, hα₀Live, hα₀β⟩
  obtain ⟨π_l', vis_l', γ, v_l', hloan', -, -, hβγ, hloanView, -⟩ :=
    h.sharedLoanTarget hloan husable
  exact ⟨π_l', vis_l', γ, v_l', hloan', .trans hα₀β hβγ,
    hloanView hshared⟩

/-- A root end-transform preserves well-formedness when its physical symbolic
    reads and conditional headers originate in the source environment.
    Symbolic-literal transparency may change; conditional payloads
    and alternatives may change. These premises exclude the independently
    refuted literal-to-conflicting-symbol transform without changing EndTransform. -/
theorem Env.RootEndTransform.wellFormed {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ
      (Γ.kill Alpha) Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω true)
    (hnosb : Ω.NoHardShrBorrow (Γ.kill Alpha))
    (hsymbols : ∀ {π s vis lv}, EnvRead Ω' π (.lit (some (s, vis)) lv) →
      ∃ ρ vis₀ lv₀, EnvRead Ω ρ (.lit (some (s, vis₀)) lv₀) ∧ lv.lit = lv₀.lit)
    (hconditionals : ∀ {π s b v τ_i_0 τ}, EnvRead Ω' π (.ifThenElse s b v τ_i_0 τ) →
      ∃ ρ v₀ τ₀_i_0 τ₀, EnvRead Ω ρ (.ifThenElse s b v₀ τ₀_i_0 τ₀))
    (hcl : Env.hctx (Γ.kill Alpha) Ω = Γ.kill Alpha)
    (hcl' : Env.hctx (Γ.kill Alpha) Ω' = Γ.kill Alpha) :
    Env.WellFormed D Δ (Γ.kill Alpha) Ω' true := by
  have hle : BC.Ctx.Le (Env.hctx (Γ.kill Alpha) Ω) (Γ.kill Alpha) := by
    rw [hcl]
    exact BC.Ctx.Le.refl _
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := ?_
    mlToMbH := by simp only [hcl']; exact h.mlToMb hwf hle
    mbToMlH := by simp only [hcl']; exact h.mbToMl hwf hle
    cmlToCmbH := by simp only [hcl']; exact h.cmlToCmb hwf hle
    cmbToCmlH := by simp only [hcl']; exact h.cmbToCml hwf hle
    rlToRbH := by simp only [hcl']; exact h.rlToRb hwf hle
    rbToRlH := by simp only [hcl']; exact h.rbToRl hwf hle
    crlToCrbH := by simp only [hcl']; exact h.crlToCrb hwf hle
    crbToCrlH := by simp only [hcl']; exact h.crbToCrl hwf hle
    loanUnique := h.loanUnique hwf
    borrowUnique := h.borrowUnique hwf
    sbToSlH := by simp only [hcl']; exact h.sbToSl hwf hle hnosb
    symbolicAgreement := ?_
    symbolicConditionalAgreement := ?_
    conditionalAgreement := ?_ }
  · intro p hp
    rw [h.output] at hp
    simp only [hcl']
    rcases Env.mem_bindings_update Ω changed target p hp with hp | ⟨he, old, hm, hl⟩
    · exact hcl ▸ hwf.bindingsWf p hp
    · rw [he]
      exact h.transform.targetWf
  · intro π π' s vis vis' lv lv' hr hr'
    obtain ⟨ρ, vis₀, lv₀, hs, he⟩ := hsymbols hr
    obtain ⟨ρ', vis₁, lv₁, hs', he'⟩ := hsymbols hr'
    exact he.trans ((hwf.symbolicAgreement hs hs').trans he'.symm)
  · intro π π' s vis lv b v τ_i_0 τ hr hr'
    obtain ⟨ρ, vis₀, lv₀, hs, he⟩ := hsymbols hr
    obtain ⟨ρ', v₀, τ₀_i_0, τ₀, hs'⟩ := hconditionals hr'
    exact he.trans (hwf.symbolicConditionalAgreement hs hs')
  · intro π π' s b b' v v' τ_i_0 τ τ'_i_0 τ' hr hr'
    obtain ⟨ρ, v₀, τ₀_i_0, τ₀, hs⟩ := hconditionals hr
    obtain ⟨ρ', v₁, τ₁_i_0, τ₁, hs'⟩ := hconditionals hr'
    exact hwf.conditionalAgreement hs hs'

private theorem Env.RootEndTransform.sourceRootMutBorrowUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω) :
    source.MutBorrowUnique := by
  intro Q Q' ℓ α₀ α'₀ α α' τ_p_0 τ'_p_0 τ_p τ'_p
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

theorem Env.RootEndTransform.noHardShrBorrow {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx}
    {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hnosb : Ω.NoHardShrBorrow Γ') :
    Ω'.NoHardShrBorrow Γ' := by
  intro π ℓ α₀ τ₀ α τ hread
  obtain ⟨π₀, β, σ, hsource, hpos,
      hbranches, hle, hsub⟩ :=
    h.sharedBorrowOrigin hread
  exact hnosb hsource

end BorrowCheck.LLBCA

end
