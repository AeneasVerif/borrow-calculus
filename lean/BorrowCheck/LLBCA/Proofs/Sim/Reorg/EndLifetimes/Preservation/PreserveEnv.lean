module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.NoHardShrBorrow
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem PlaceEval.retargetEndEnv {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) S Ω true)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (htransform : Env.RootEndTransform D Δ
      (Γ.killSet Alpha) S Ω Ω'
      changed binder source target)
    {π π_out ρ : Path} {v out : Value}
    {P : Projs} {capa : Capa}
    (hpe : PlaceEval (Γ.killSet Alpha) Ω
      π v P capa out π_out)
    (hroot : EnvRead Ω ρ v)
    (hcap : capa = .immut ∨ ∃ α, capa = .deref α)
    (pre' : Path) :
    ∃ out' π',
      PlaceEval (Γ.killSet Alpha) Ω'
        pre' v P capa out' π' ∧
      (∀ {Α₀ : BC.LftSet},
        out.WellFormed D Δ (Γ.killSet Alpha) S Α₀ true →
        (∃ Α' : BC.LftSet,
          out'.WellFormed D Δ (Γ.killSet Alpha) S Α' true) ∧
        ∀ {τ : BC.Value},
          SharedSubtypeVT D Δ (Γ.killSet Alpha) S out τ →
          SharedSubtypeVT D Δ (Γ.killSet Alpha) S out' τ) := by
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
      intro Α hw
      obtain ⟨⟨Α_m, hw_m⟩, hs₀⟩ := ht₀ hw
      obtain ⟨hw_out, hs₁⟩ := ht₁ hw_m
      exact ⟨hw_out, fun hs => hs₁ (hs₀ hs)⟩
  | base hP hout =>
      exact ⟨_, pre', .base hP hout,
        fun hwf => ⟨⟨_, hwf⟩, fun hview => hview⟩⟩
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
      ℓ P_b α₀ τ₀ α β τ vis_b P' P_k capa
      hv hloan hPk hallow hinner ih =>
      subst hv
      obtain ⟨π_l, π_a, vis_l, β₀, v_l₀, v_a,
          hloan₀, hα₀β₀, hpe₀, hshared⟩ :=
        hwf.sbToSl hroot
      have hloan₀' : EnvRead Ω π_l
          (.shrLoan vis_l ℓ β₀ v_l₀) := hloan₀
      have hloanPath : π_out = π_l :=
        hwf.slUnique hloan₀ hloan
      subst π_out
      have hloanValue := EnvRead.det hloan₀' hloan
      injection hloanValue
      subst_vars
      have hα₀Live :
          BC.LftLive (Γ.killSet Alpha) α₀ :=
        hnosb hroot
      have husable :
          UsableSharedLifetime (Γ.killSet Alpha) β₀ :=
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
        .derefShrBorrow rfl hloan' rfl hallow hout,
        fun hwfOut => by
          obtain ⟨⟨Α_m, hwfMid⟩, hviews₀⟩ := hview₀ hwfOut
          obtain ⟨hwfOut', hviews₁⟩ := hview₁ hwfMid
          exact ⟨hwfOut', fun hview =>
            hviews₁ (hviews₀ hview)⟩⟩
  | enterDeadMutBorrow hv hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.deadMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.bot])
      exact ⟨out', π',
        .enterDeadMutBorrow rfl hallow hpe', hview⟩
  | enterDeadShrBorrow hv hallow hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.deadShrBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.bot])
      exact ⟨out', π',
        .enterDeadShrBorrow rfl hallow hpe', hview⟩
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
  | @cyclicMutLoan π π_b π_out v v_c out vis ℓ α β
      τ_p τ_bc τ_f τ_seq P capa
      hv hborrow hinner ih =>
      /- `PlaceProj-CyclicMutableLoan` jumps to the matching cyclic mutable
         borrow, exactly like `PlaceProj-Deref-SharedBorrow` jumps to the
         matching shared loan. The borrow is pushed forward by
         `cyclicMutBorrowTarget`; its retained value may itself have moved — a
         reorganization write can reach inside a cyclic mutable borrow — so the
         inner place evaluation is first replayed in `Ω'` at the *old* retained
         value and then transported by `Value.RetainedTransform.placeEval`. -/
      subst hv
      obtain ⟨π_b', β', τ'_p, τ'_bc, v'_c, hborrow', hvalueTransform, _, _⟩ :=
        htransform.cyclicMutBorrowTarget hborrow
      have hrootBorrow := hborrow.append
        (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
      obtain ⟨mid, π_mid, hmid, hview₀⟩ :=
        ih hrootBorrow hcap (π_b' ++ [PathElem.cycle])
      obtain ⟨out', π', hout, hview₁⟩ :=
        hvalueTransform.placeEval hmid hcap
      exact ⟨out', π', .cyclicMutLoan rfl hborrow' hout,
        fun hwfOut => by
          obtain ⟨⟨Α_m, hwfMid⟩, hviews₀⟩ := hview₀ hwfOut
          obtain ⟨hwfOut', hviews₁⟩ := hview₁ hwfMid
          exact ⟨hwfOut', fun hview =>
            hviews₁ (hviews₀ hview)⟩⟩
  | enterVirtualBottom hv hinner ih =>
      subst hv
      have hroot' := hroot.append
        (Read.bot rfl rfl (Read.base rfl rfl))
      obtain ⟨out', π', hpe', hview⟩ :=
        ih hroot' hcap (pre' ++ [PathElem.bot])
      exact ⟨out', π',
        .enterVirtualBottom rfl hpe', hview⟩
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

private theorem Env.RootEndTransform.sbToSl {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ
      (Γ.killSet Alpha) S Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) S Ω true)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    ∀ {π_b' : Path} {ℓ : LoanId} {P : Projs}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α' : Option Lifetime} {τ' : BC.Value},
      EnvRead Ω' π_b'
        (.shrBorrow ℓ P α₀ τ₀ α' τ') →
      ∃ (π_l' π_a' : Path) (vis' : Bool) (β' : Option Lifetime)
        (v_l' v_a' : Value),
        EnvRead Ω' π_l' (.shrLoan vis' ℓ β' v_l') ∧
        BC.LftLe (Γ.killSet Alpha) (some α₀) β' ∧
        PlaceEval (Γ.killSet Alpha) Ω'
          (π_l' ++ [PathElem.loan])
          v_l' P (.deref α₀) v_a' π_a' ∧
        SharedSubtypeVT D Δ (Γ.killSet Alpha) S v_a' τ₀ := by
  intro π_b' ℓ P α₀ τ₀ α' τ' hborrow'
  obtain ⟨π_b, α, τ, hborrow, hposBorrow,
      hbranchesBorrow, hα'α, hττ'⟩ :=
    h.sharedBorrowOrigin hborrow'
  obtain ⟨π_l, π_a, vis_l, β, v_l, v_a,
      hloan, hα₀β, hpe, hshared⟩ :=
    hwf.sbToSl hborrow
  have hα₀Live :
      BC.LftLive (Γ.killSet Alpha) α₀ :=
    hnosb hborrow
  have husable :
      UsableSharedLifetime (Γ.killSet Alpha) β :=
    ⟨α₀, hα₀Live, hα₀β⟩
  obtain ⟨π_l', vis_l', γ, v_l', hloan', hposLoan,
      hbranchesLoan, hβγ, hloanView, hloanPlace⟩ :=
    h.sharedLoanTarget hloan husable
  have hrootLoan := hloan.append
    (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨mid, π_mid, hmid, hview₀⟩ :=
    hpe.retargetEndEnv hwf hnosb h
      hrootLoan (Or.inr ⟨α₀, rfl⟩)
      (π_l' ++ [PathElem.loan])
  obtain ⟨v_a', π_a', hpe', hview₁⟩ :=
    hloanPlace hmid (Or.inr ⟨α₀, rfl⟩)
  obtain ⟨ρ_a, hread_a⟩ :=
    hpe.outputEnvRead hrootLoan
  obtain ⟨Α_a, hwf_a⟩ := hwf.wellFormed_read hread_a
  obtain ⟨⟨Α_m, hwf_mid⟩, hshared₀⟩ := hview₀ hwf_a
  obtain ⟨hwf_a', hshared₁⟩ := hview₁ hwf_mid
  exact ⟨π_l', π_a', vis_l', γ, v_l', v_a',
    hloan', .trans hα₀β hβγ,
    hpe', hshared₁ (hshared₀ hshared)⟩

/-- A root end-transform preserves well-formedness when its physical symbolic
    reads and conditional headers originate in the source environment.
    Symbolic-literal transparency may change; conditional payloads
    and alternatives may change. These premises exclude the independently
    refuted literal-to-conflicting-symbol transform without changing EndTransform. -/
theorem Env.RootEndTransform.wellFormed {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ
      (Γ.killSet Alpha) S Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) S Ω true)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hsymbols : ∀ {π s vis lv}, EnvRead Ω' π (.lit (some (s, vis)) lv) →
      ∃ ρ vis₀ lv₀, EnvRead Ω ρ (.lit (some (s, vis₀)) lv₀) ∧ lv.lit = lv₀.lit)
    (hconditionals : ∀ {π s b v τ}, EnvRead Ω' π (.ifThenElse s b v τ) →
      (∃ ρ v₀ τ₀, EnvRead Ω ρ (.ifThenElse s b v₀ τ₀)) ∨ S.guard s = some b) :
    Env.WellFormed D Δ (Γ.killSet Alpha) S Ω' true := by
  have hguard : ∀ {π s b v τ}, EnvRead Ω' π (.ifThenElse s b v τ) →
      S.lookup s = some (.bool b) := by
    intro π s b v τ hr
    rcases hconditionals hr with ⟨ρ, v₀, τ₀, hs⟩ | hg
    · exact hwf.guardFacts hs
    · exact SymbolFacts.lookup_of_guard hg
  have hsymbol : ∀ {π s vis lv}, EnvRead Ω' π (.lit (some (s, vis)) lv) →
      S.lookup s = some lv.lit := by
    intro π s vis lv hr
    obtain ⟨ρ, vis₀, lv₀, hs, he⟩ := hsymbols hr
    rw [he]
    exact hwf.symbolFacts hs
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := ?_
    mlToMb := h.mlToMb hwf
    mbToMl := h.mbToMl hwf
    cmlToCmb := h.cmlToCmb hwf
    cmbToCml := h.cmbToCml hwf
    rlToRb := h.rlToRb hwf
    rbToRl := h.rbToRl hwf
    crlToCrb := h.crlToCrb hwf
    crbToCrl := h.crbToCrl hwf
    loanUnique := h.loanUnique hwf
    borrowUnique := h.borrowUnique hwf
    sbToSl := h.sbToSl hwf hnosb
    symbolicAgreement := ?_
    symbolicConditionalAgreement := ?_
    conditionalAgreement := ?_
    symbolFacts := ?_
    guardFacts := ?_ }
  · intro p hp
    rw [h.output] at hp
    rcases Env.mem_bindings_update Ω changed target p hp with hp | ⟨he, old, hm, hl⟩
    · exact hwf.bindingsWf p hp
    · rw [he]
      exact h.transform.targetWf
  · intro π π' s vis vis' lv lv' hr hr'
    obtain ⟨ρ, vis₀, lv₀, hs, he⟩ := hsymbols hr
    obtain ⟨ρ', vis₁, lv₁, hs', he'⟩ := hsymbols hr'
    exact he.trans ((hwf.symbolicAgreement hs hs').trans he'.symm)
  · intro π π' s vis lv b v τ hr hr'
    exact Option.some.inj ((hsymbol hr).symm.trans (hguard hr'))
  · intro π π' s b b' v v' τ τ' hr hr'
    have he := Option.some.inj ((hguard hr).symm.trans (hguard hr'))
    injection he
  · exact hsymbol
  · exact hguard

private theorem Env.RootEndTransform.sourceRootMutBorrowUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ S Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ S Ω) :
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

theorem Env.RootEndTransform.noHardShrBorrow {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx}
    {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ S Ω Ω'
      changed binder source target)
    (hnosb : Ω.NoHardShrBorrow Γ') :
    Ω'.NoHardShrBorrow Γ' := by
  intro π ℓ P α₀ τ₀ α τ hread
  obtain ⟨π₀, β, σ, hsource, hpos,
      hbranches, hle, hsub⟩ :=
    h.sharedBorrowOrigin hread
  exact hnosb hsource

end BorrowCheck.LLBCA

end
