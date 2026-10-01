module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.NoHardShrBorrow
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore

@[expose] public section

namespace BorrowCheck.LLBCA

namespace RootEndTransformCounterexample

private theorem leaf_read {v out : Value} {P : PathElems}
    (hleaf : ∀ e, v.childAt e = none) (hr : Read v P out) : out = v := by
  cases P with
  | nil => exact hr.det (.base rfl rfl)
  | cons e P =>
      obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp hr
      rw [hleaf] at hc
      cases hc

private theorem empty_declarations : BC.DeclCtx.empty.WellFormed := by
  simp [BC.DeclCtx.WellFormed, BC.DeclCtx.empty, BC.DeclCtx.HasTypeDecl, BC.DeclCtx.HasFunDecl]

private theorem literal_symbolic_shared {Γ : BC.LftCtx} {τ : BC.Value}
    (h : SharedSubtypeVT BC.DeclCtx.empty TyVarCtx.empty Γ (.lit ⟨false, .bool false⟩) τ) :
    SharedSubtypeVT BC.DeclCtx.empty TyVarCtx.empty Γ (.symbolic ⟨0⟩ ⟨false, .bool false⟩) τ := by
  have hcore := h.sharedCore empty_declarations (Γ₀ := Γ) (Α := ∅) (allow := true)
    (by trivial) (BC.Ctx.Le.refl _)
  simp only [Value.sharedCore, Literal.toBC, BC.Literal.Val.ty] at hcore
  have hbase : SharedSubtypeVT BC.DeclCtx.empty TyVarCtx.empty Γ
      (.symbolic ⟨0⟩ ⟨false, .bool false⟩) (.lit .bool) :=
    .symbolicElim rfl rfl (.lit rfl rfl (.refl rfl))
  exact SharedSubtypeVT.trans empty_declarations (Γwf := Γ) (Αwf := ∅) (allowDead := true)
    (by trivial) hbase hcore

private theorem literal_symbolic_transform (Γ : BC.LftCtx) (Λ : Finset LoanId) :
    Value.EndTransform BC.DeclCtx.empty TyVarCtx.empty Γ ∅ Λ
      (.lit ⟨false, .bool false⟩) (.symbolic ⟨0⟩ ⟨false, .bool false⟩) := by
  have source {Q : PathElems} {r : Value} (hr : Read (.lit ⟨false, .bool false⟩) Q r) :
      r = .lit ⟨false, .bool false⟩ :=
    leaf_read (by intro e; simp [Value.childAt]) hr
  have target {Q : PathElems} {r : Value} (hr : Read (.symbolic ⟨0⟩ ⟨false, .bool false⟩) Q r) :
      r = .symbolic ⟨0⟩ ⟨false, .bool false⟩ :=
    leaf_read (by intro e; simp [Value.childAt]) hr
  refine {
    sourceWf := by trivial
    targetWf := by trivial
    subtypeBack := ?_
    sharedView := fun hΓ hs => literal_symbolic_shared hs
    placeEval := ?_
    mutLoanTargets := ⟨?_⟩
    mutLoanOrigins := ⟨?_⟩
    mutBorrowTargets := ⟨?_⟩
    mutBorrowOrigins := ⟨?_⟩
    sharedLoanTargets := ⟨?_⟩
    sharedLoanOriginsOrFresh := ⟨?_⟩
    sharedBorrowOrigins := ⟨?_⟩
    cyclicLinks := ⟨?_, ?_, ?_, ?_⟩
    reservedRecords := ?_
    sharedLoanUnique := ?_
    borrowEdgeOrigin := ?_ }
  · simp only [Value.toBC]
    exact .symbolicElim rfl rfl
  · intro Ω π π_out P capa out hp hcap
    cases hp with
    | base hP hout =>
        subst out
        exact ⟨_, π, .base hP rfl, fun hw => ⟨⟨∅, by trivial⟩, literal_symbolic_shared⟩⟩
    | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
    | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv
    | enterVirtualMutLoan hv | enterFakeMutLoan hv | cyclicMutLoan hv
    | enterVirtualBottom hv | enterActivatedResBorrow hv | cyclicResBorrow hv
    | enterReservedLoan hv | enterActivatedResLoan hv | fieldTuple hv | fieldAdt hv => cases hv
  · intro Q vis ℓ a₀ a f fs hr
    cases source hr
  · intro Q vis ℓ a₀ a f fs hr
    cases target hr
  · intro Q ℓ a₀ a p c hr
    cases source hr
  · intro Q ℓ a₀ a p c hr
    cases target hr
  · intro Q vis ℓ a c hr husable
    cases source hr
  · intro Q vis ℓ a c hr
    cases target hr
  · intro Q ℓ P a₀ t₀ a t hr
    cases target hr
  · intro Q vis ℓ a f fs hr
    cases source hr
  · intro Q vis ℓ a f fs hr
    cases target hr
  · intro Q ℓ a p c v hr
    cases source hr
  · intro Q ℓ a p c v hr
    cases target hr
  · exact List.Forall₂.nil
  · intro h Q Q' vis vis' ℓ a a' c c' hr hr'
    cases target hr
  · intro h ℓ ℓ' he
    cases he with
    | mutLoan hr hi => cases target hr
    | mutBorrow hr hi => cases target hr

private def sourceEnv : Env :=
  ⟨[.binding (.named "x") (.lit ⟨false, .bool false⟩),
    .binding (.named "y") (.symbolic ⟨0⟩ ⟨false, .bool true⟩)]⟩

private theorem source_read {π : Path} {v : Value} (hr : EnvRead sourceEnv π v) :
    v = .lit ⟨false, .bool false⟩ ∨ v = .symbolic ⟨0⟩ ⟨false, .bool true⟩ := by
  cases hr with
  | base hl hi =>
      obtain ⟨binder, hm⟩ := Env.mem_bindings_of_lookup hl
      simp only [sourceEnv, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (leaf_read (by intro e; simp [Value.childAt]) hi)
      · exact Or.inr (leaf_read (by intro e; simp [Value.childAt]) hi)

private theorem source_wellFormed (Γ : BC.LftCtx) :
    Env.WellFormed BC.DeclCtx.empty TyVarCtx.empty Γ sourceEnv true := by
  refine {
    declsWf := empty_declarations
    tyVarsWf := TyVarCtx.WellFormed.empty _ _
    bindingsWf := ?_
    mlToMb := ?_
    mbToMl := ?_
    cmlToCmb := ?_
    cmbToCml := ?_
    rlToRb := ?_
    rbToRl := ?_
    crlToCrb := ?_
    crbToCrl := ?_
    loanUnique := ?_
    borrowUnique := ?_
    sbToSl := ?_
    symbolicAgreement := ?_
    symbolicConditionalAgreement := ?_ }
  · intro p hp
    simp only [sourceEnv, Env.bindings, List.filterMap_cons, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · trivial
    · trivial
  · intro π vis ℓ a₀ a f fs hr
    have hh := source_read hr
    simp only [reduceCtorEq, or_self] at hh
  · intro π ℓ a₀ a p c hr
    have hh := source_read hr
    simp only [reduceCtorEq, or_self] at hh
  · intro π vis ℓ a f fs hr
    have hh := source_read hr
    simp only [reduceCtorEq, or_self] at hh
  · intro π ℓ b p c v hr
    have hh := source_read hr
    simp only [reduceCtorEq, or_self] at hh
  · intro π res vis ℓ a₀ b₀ b a p f fs c hr
    have hh := source_read hr
    simp only [reduceCtorEq, or_self] at hh
  · intro π res ℓ a₀ a b₀ b p f fs hr
    have hh := source_read hr
    simp only [reduceCtorEq, or_self] at hh
  · intro π vis ℓ b₀ b f fs c hr
    have hh := source_read hr
    simp only [reduceCtorEq, or_self] at hh
  · intro π ℓ b₀ b f p fs hr
    have hh := source_read hr
    simp only [reduceCtorEq, or_self] at hh
  · intro π π' ℓ v v' hr hr' hi hi'
    rcases source_read hr with rfl | rfl
    · cases hi
    · cases hi
  · intro π π' ℓ v v' hr hr' hi hi'
    rcases source_read hr with rfl | rfl
    · cases hi
    · cases hi
  · intro π ℓ P a₀ t₀ a t hr
    have hh := source_read hr
    simp only [reduceCtorEq, or_self] at hh
  · intro π π' s lv lv' hr hr'
    rcases source_read hr with he | he
    · cases he
    · cases he
      rcases source_read hr' with he' | he'
      · cases he'
      · cases he'; rfl
  · intro π π' s lv b v τ hr hr'
    have hh := source_read hr'
    simp only [reduceCtorEq, or_self] at hh

/-- Every original RootEndTransform preservation hypothesis holds, but a new
    physical symbol can conflict with an unchanged binding. Local target WF,
    all old link fields, shared-view transport and place transport do not
    constrain symbol identity/origin. -/
theorem wellFormed_counterexample :
    ∃ (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω Ω' : Env),
      Env.RootEndTransform BC.DeclCtx.empty TyVarCtx.empty (Γ.killSet Alpha)
        Ω Ω' 0 (.named "x") (.lit ⟨false, .bool false⟩)
        (.symbolic ⟨0⟩ ⟨false, .bool false⟩) ∧
      Env.WellFormed BC.DeclCtx.empty TyVarCtx.empty (Γ.killSet Alpha) Ω true ∧
      Ω.NoHardShrBorrow (Γ.killSet Alpha) ∧
      ¬ Env.WellFormed BC.DeclCtx.empty TyVarCtx.empty (Γ.killSet Alpha) Ω' true := by
  refine ⟨BC.LftCtx.empty, ∅, sourceEnv,
    sourceEnv.update 0 (.symbolic ⟨0⟩ ⟨false, .bool false⟩),
    ⟨rfl, rfl, literal_symbolic_transform _ _⟩, source_wellFormed _, ?_, ?_⟩
  · intro π ℓ P a₀ t₀ a t hr
    have hh := source_read hr
    simp only [reduceCtorEq, or_self] at hh
  · intro hw
    have h₀ : EnvRead (sourceEnv.update 0 (.symbolic ⟨0⟩ ⟨false, .bool false⟩))
        ⟨0, []⟩ (.symbolic ⟨0⟩ ⟨false, .bool false⟩) := .base rfl (.base rfl rfl)
    have h₁ : EnvRead (sourceEnv.update 0 (.symbolic ⟨0⟩ ⟨false, .bool false⟩))
        ⟨1, []⟩ (.symbolic ⟨0⟩ ⟨false, .bool true⟩) := .base rfl (.base rfl rfl)
    have hbad := hw.symbolicAgreement h₀ h₁
    cases hbad

end RootEndTransformCounterexample

private theorem PlaceEval.retargetEndEnv {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω true)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (htransform : Env.RootEndTransform D Δ
      (Γ.killSet Alpha) Ω Ω'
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
        out.WellFormed D Δ (Γ.killSet Alpha) Α₀ true →
        (∃ Α' : BC.LftSet,
          out'.WellFormed D Δ (Γ.killSet Alpha) Α' true) ∧
        ∀ {τ : BC.Value},
          SharedSubtypeVT D Δ (Γ.killSet Alpha) out τ →
          SharedSubtypeVT D Δ (Γ.killSet Alpha) out' τ) := by
  induction hpe generalizing ρ pre' with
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
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ
      (Γ.killSet Alpha) Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω true)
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
        SharedSubtypeVT D Δ (Γ.killSet Alpha) v_a' τ₀ := by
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

theorem Env.RootEndTransform.wellFormed {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ
      (Γ.killSet Alpha) Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω true)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    Env.WellFormed D Δ (Γ.killSet Alpha) Ω' true := by
  /- TODO(Env.RootEndTransform.wellFormed):
     RootEndTransformCounterexample.wellFormed_counterexample satisfies every
     original premise. A locally well-formed literal-to-symbolic root transform
     preserves all shared views, actual Place evaluations and all loan/borrow
     linkage fields, but introduces ID0=false beside unchanged ID0=true.
     The frozen EndTransform contract has no physical symbol-origin/agreement
     obligation, so the target violates symbolicAgreement. Strengthening the
     contract requires owner approval; no invariant is changed here. -/
  sorry

private theorem Env.RootEndTransform.sourceRootMutBorrowUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω) :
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
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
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
