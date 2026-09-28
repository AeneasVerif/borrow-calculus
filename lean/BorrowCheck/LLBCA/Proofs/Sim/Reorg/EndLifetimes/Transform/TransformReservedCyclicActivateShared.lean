module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedCyclicActivate

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Read.activationRb_not_prefix {source v : Value} {P Q : PathElems}
    {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {p f : BC.Value} {ts : List BC.Value}
    (hb : Read source P (.resBorrow res_b ℓ α₀ α p ts β₀ β f))
    (hr : Read source Q v) (hne : v ≠ .resBorrow res_b ℓ α₀ α p ts β₀ β f) : ¬ P <+: Q := by
  rintro ⟨S, rfl⟩
  obtain ⟨root, hroot, hi⟩ := hr.split
  have he := hroot.det hb
  subst root
  cases S with
  | nil => exact hne (hi.det (.base rfl rfl))
  | cons e S =>
      obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hi
      cases e with
      | var | deref | loan | cycle | bot | field => cases hc

private theorem Read.activationCyclic_inner {res vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value}
    {cut v : Value} {Q : PathElems}
    (hr : Read (if res then
      .activatedResLoan α_l p_l cut.toBC (some β_l) (latestFuture f_l ts_l)
        (.cyclicResLoan vis ℓ β₀ β_l f_l ts_l cut)
      else .cyclicResLoan vis ℓ β₀ β_l f_l ts_l cut) Q v)
    (hnl : v ≠ .cyclicResLoan vis ℓ β₀ β_l f_l ts_l cut)
    (hnw : v ≠ .activatedResLoan α_l p_l cut.toBC (some β_l) (latestFuture f_l ts_l)
      (.cyclicResLoan vis ℓ β₀ β_l f_l ts_l cut)) :
    ∃ R, Read cut R v := by
  have hinner : ∀ {P}, Read (.cyclicResLoan vis ℓ β₀ β_l f_l ts_l cut) P v →
      ∃ R, Read cut R v := by
    intro P hr
    rcases hr.single_child (Value.single_child_of_equations (e := .loan) (inner := cut)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field => rfl)) with
      ⟨hP, he⟩ | ⟨R, hP, hi⟩
    · exact (hnl he.symm).elim
    · exact ⟨R, hi⟩
  cases res with
  | false => exact hinner hr
  | true =>
      rcases hr.single_child (Value.single_child_of_equations (e := .loan)
          (inner := .cyclicResLoan vis ℓ β₀ β_l f_l ts_l cut)
          (by intro e; cases e with | var | deref | loan | cycle | bot | field => rfl)) with
        ⟨hQ, he⟩ | ⟨P, hQ, hi⟩
      · exact (hnw he.symm).elim
      · exact hinner hi

section Nested

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
  {π_l : Path} {P : PathElems} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ β_l : Lifetime}
  {α_l β_b : Option Lifetime} {p_l f_l p_b f_b : BC.Value} {ts_l ts_b : List BC.Value}
  {current cut : Value}
  (hwf : Env.WellFormed D Δ Γ Ω true)
  (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
  (hborrow : Read current P (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b))
  (hcut : Write current P
    (if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.cyclicResBorrow ℓ β₀ β_b f_b p_b ts_b)
    else .cyclicResBorrow ℓ β₀ β_b f_b p_b ts_b) cut)
  (hto : cut.toBC = current.toBC)
  (hwrite : EnvWrite Ω π_l
    (if res then .activatedResLoan α_l p_l cut.toBC (some β_l) (latestFuture f_l ts_l)
      (.cyclicResLoan vis ℓ β₀ β_l f_l ts_l cut)
    else .cyclicResLoan vis ℓ β₀ β_l f_l ts_l cut) Ω')
  (hwCut : cut.WellFormed D Δ Γ ∅ true)
  (hbindings : ∀ b ∈ Ω'.bindings, b.2.WellFormed D Δ Γ ∅ true)
  (hlocalCut : Value.SharedTransform D Δ Γ
    (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b)
    (if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.cyclicResBorrow ℓ β₀ β_b f_b p_b ts_b)
    else .cyclicResBorrow ℓ β₀ β_b f_b p_b ts_b))
  (hlocalRoot : Value.SharedTransform D Δ Γ
    (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)
    (if res then .activatedResLoan α_l p_l cut.toBC (some β_l) (latestFuture f_l ts_l)
      (.cyclicResLoan vis ℓ β₀ β_l f_l ts_l cut)
    else .cyclicResLoan vis ℓ β₀ β_l f_l ts_l cut))

include hwf hloan hborrow hcut hwrite hwCut hbindings hlocalCut hlocalRoot in
private theorem cyclicActivation_sharedLoan_target
    {π : Path} {visible : Bool} {k : LoanId} {a : Option Lifetime} {inner : Value}
    (hr : EnvRead Ω π (.shrLoan visible k a inner)) :
    ∃ π' inner', EnvRead Ω' π' (.shrLoan visible k a inner') ∧
      Value.SharedTransform D Δ Γ inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field => rfl)
      (by intro he; cases he)
    have hn := hborrow.activationRb_not_prefix hi (by intro he; cases he)
    have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hloan).2.2.2.1
    obtain ⟨inner', ht, hrel⟩ := hcut.sharedLoanTarget_shared hwf.declsWf hwCurrent hwCut
      hborrow hlocalCut hi hn
    exact ⟨π_l ++ (activationCurrentPrefix res ++ Q), inner',
      hwrite.read_written.append ht.activationCyclic_wrap, hrel⟩
  · obtain ⟨inner', ht, hrel⟩ := hwrite.sharedLoanTarget_outside hwf.declsWf hwf.bindingsWf
      hloan hlocalRoot (hwrite.return_targetRoot_wf hbindings) hr hp
    exact ⟨π, inner', ht, hrel⟩

include hwf hloan hborrow hcut hwrite hwCut hbindings hlocalCut hlocalRoot in
private theorem cyclicActivation_cmb_target
    {π : Path} {k : LoanId} {a : Option Lifetime} {promise stored : BC.Value} {inner : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow k a promise stored inner)) :
    ∃ π' inner', EnvRead Ω' π' (.cyclicMutBorrow k a promise stored inner') ∧
      Value.SharedTransform D Δ Γ inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field => rfl)
      (by intro he; cases he)
    have hn := hborrow.activationRb_not_prefix hi (by intro he; cases he)
    have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hloan).2.2.2.1
    obtain ⟨inner', ht, hrel⟩ := hcut.cmbTarget_shared hwf.declsWf hwCurrent hwCut
      hborrow hlocalCut hi hn
    exact ⟨π_l ++ (activationCurrentPrefix res ++ Q), inner',
      hwrite.read_written.append ht.activationCyclic_wrap, hrel⟩
  · obtain ⟨inner', ht, hrel⟩ := hwrite.cyclicMutBorrowTarget_outside hwf.declsWf hwf.bindingsWf
      hloan hlocalRoot (hwrite.return_targetRoot_wf hbindings) hr hp
    exact ⟨π, inner', ht, hrel⟩

include hwf hloan hborrow hcut hwrite hwCut hbindings hlocalCut hlocalRoot in
private theorem cyclicActivation_crl_target
    {π : Path} {visible : Bool} {k : LoanId} {a₀ a : Lifetime}
    {future : BC.Value} {suffix : List BC.Value} {inner : Value}
    (hr : EnvRead Ω π (.cyclicResLoan visible k a₀ a future suffix inner)) :
    ∃ π' inner', EnvRead Ω' π' (.cyclicResLoan visible k a₀ a future suffix inner') ∧
      Value.SharedTransform D Δ Γ inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field => rfl)
      (by intro he; cases he)
    have hn := hborrow.activationRb_not_prefix hi (by intro he; cases he)
    have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hloan).2.2.2.1
    obtain ⟨inner', ht, hrel⟩ := hcut.crlTarget_shared hwf.declsWf hwCurrent hwCut
      hborrow hlocalCut hi hn
    exact ⟨π_l ++ (activationCurrentPrefix res ++ Q), inner',
      hwrite.read_written.append ht.activationCyclic_wrap, hrel⟩
  · obtain ⟨inner', ht, hrel⟩ := hwrite.cyclicResLoanTarget_outside hwf.declsWf hwf.bindingsWf
      hloan hlocalRoot (hwrite.return_targetRoot_wf hbindings) hr hp
    exact ⟨π, inner', ht, hrel⟩

include hloan hcut hwrite in
private theorem cyclicActivation_sharedBorrow_origin
    {π : Path} {k : LoanId} {Q : Projs} {a₀ : Lifetime}
    {initial t : BC.Value} {b : Option Lifetime}
    (hr : EnvRead Ω' π (.shrBorrow k Q a₀ initial b t)) :
    ∃ π₀, EnvRead Ω π₀ (.shrBorrow k Q a₀ initial b t) := by
  rcases hwrite.read_cases hr with ⟨hd, hs⟩ | ⟨R, hπ, hs⟩ | ⟨R, hπ, hn, old, hs, hw⟩
  · exact ⟨π, hs⟩
  · obtain ⟨S, hi⟩ := hs.activationCyclic_inner (by intro he; cases he) (by intro he; cases he)
    rcases hcut.read_cases hi with ⟨hd, ho⟩ | ⟨T, hS, ho⟩ | ⟨T, hP, hn, old, ho, hw⟩
    · exact ⟨π_l ++ (.loan :: S), hloan.append (.resLoan rfl rfl ho)⟩
    · have hinner : ∃ U, Read (.cyclicResBorrow ℓ β₀ β_b f_b p_b ts_b) U
          (.shrBorrow k Q a₀ initial b t) := by
        cases res_b with
        | false => exact ⟨T, ho⟩
        | true =>
            rcases ho.single_child (Value.single_child_of_equations (e := .loan)
                (inner := .cyclicResBorrow ℓ β₀ β_b f_b p_b ts_b)
                (by intro e; cases e with | var | deref | loan | cycle | bot | field => rfl)) with
              ⟨hT, he⟩ | ⟨U, hT, hi⟩
            · cases he
            · exact ⟨U, hi⟩
      obtain ⟨U, hi⟩ := hinner
      cases hi with
      | base hp hv => cases hv
      | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv | deadShrBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | bot hv | fieldTuple hv | fieldAdt hv => cases hv
    · exact (hw.shrBorrow_not_ancestor hn).elim
  · exact (hw.shrBorrow_not_ancestor hn).elim

include hwf hloan hborrow hcut hto hwrite hwCut hbindings in
theorem Env.activateCyclic_wellFormed
    (hdead : BC.LftDead Γ (some α₀))
    (hcurrent : HasType D Δ Γ ∅ current p_b)
    (hfuture : BC.Subtype D Δ.toBC Γ ∅ f_b f_l)
    (hforget : Forgettable D Δ Γ ∅ true current)
    (hnosb : Ω.NoHardShrBorrow Γ) : Env.WellFormed D Δ Γ Ω' true := by
  have hD := hwf.declsWf
  have hwLoan := Env.wellFormed_read_at hwf.bindingsWf hloan
  have hwCurrent := hwLoan.2.2.2.1
  have hwBorrow := hwCurrent.read_at hborrow
  have hlocalCut : Value.SharedTransform D Δ Γ
      (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b)
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.cyclicResBorrow ℓ β₀ β_b f_b p_b ts_b)
      else .cyclicResBorrow ℓ β₀ β_b f_b p_b ts_b) := by
    apply Value.SharedTransform.activate_resBorrow hD hwBorrow
    · obtain ⟨hα, hβ, hαβ, hres, hseq, hc, hwp, hwf, hwts⟩ := hwBorrow
      cases res_b with
      | false => exact ⟨hβ, hc.symm, hseq, hwf, hwp, hwts⟩
      | true =>
          refine ⟨BC.Value.WellFormed.resBorrow_iff.mpr
            ⟨hc, BC.Value.WellFormed.latestFuture hwp hwts, hwf⟩,
            ⟨hβ, hc.symm, hseq, hwf, hwp, hwts⟩, ?_⟩
          exact .refl (by simp only [Value.toBC])
    · intro Γ' b t f' hΓ hge hm hc
      exact .cyclicResBorrow rfl rfl hge hm hc (.refl rfl)
  have hnRoot := Value.resLoan_cyclic_wf hwLoan hdead hwCut hto
  have hrootImage :
      (if res then Value.activatedResLoan α_l p_l cut.toBC (some β_l) (latestFuture f_l ts_l)
        (.cyclicResLoan vis ℓ β₀ β_l f_l ts_l cut)
      else .cyclicResLoan vis ℓ β₀ β_l f_l ts_l cut).toBC =
        (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).toBC := by
    cases res with
    | false =>
        cases vis with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC]
        | true => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC]
    | true => simp only [↓reduceIte, Value.toBC, hto]
  have hlocalRoot : Value.SharedTransform D Δ Γ
      (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)
      (if res then .activatedResLoan α_l p_l cut.toBC (some β_l) (latestFuture f_l ts_l)
        (.cyclicResLoan vis ℓ β₀ β_l f_l ts_l cut)
      else .cyclicResLoan vis ℓ β₀ β_l f_l ts_l cut) := by
    apply Value.SharedTransform.activate_resLoan hD hwLoan hnRoot hrootImage hdead
    intro Γ' b t hΓ hle hm
    cases res with
    | false => exact .cyclicResLoan rfl hle hm (.refl rfl)
    | true => exact .activatedResLoanSkip rfl (.cyclicResLoan rfl hle hm (.refl rfl))
  have hreserved :=
    Env.activateCyclic_reservedPairs hloan hborrow hcut hto hwrite hwf hcurrent hfuture
  refine {
    declsWf := hD
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := hbindings
    mlToMb := Env.activateCyclic_mlToMb hloan hborrow hcut hto hwrite hwf
    mbToMl := Env.activateCyclic_mbToMl hloan hborrow hcut hto hwrite hwf
    cmlToCmb := Env.activateCyclic_cmlToCmb hloan hborrow hcut hto hwrite hwf
    cmbToCml := Env.activateCyclic_cmbToCml hloan hborrow hcut hto hwrite hwf
    rlToRb := hreserved.rlToRb
    rbToRl := hreserved.rbToRl
    crlToCrb := hreserved.crlToCrb
    crbToCrl := hreserved.crbToCrl
    crlCurrentForgettable := by
      intro π visible k b₀ b f ts c hr
      rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr
        (by simp [Value.activationEndpoint]) with he | he | ⟨π₀, before, hs, he⟩
      · cases he
        exact Forgettable.of_toBC hD hwCut hto (hforget.toBC hwCurrent)
      · cases he
      · obtain ⟨c₀, rfl, hc⟩ := Value.activationEndpoint_cyclicResLoan he
        exact hwf.forgettable_of_crlCurrent_subtype hs
          (Env.wellFormed_read_at hbindings hr).2.2.2.1 (.refl hc.symm)
    loanUnique := Env.activateCyclic_ownerUnique hloan hborrow hcut hto hwrite hwf true
    borrowUnique := Env.activateCyclic_ownerUnique hloan hborrow hcut hto hwrite hwf false
    sbToSl := ?_ }
  apply Env.sbToSl_of_live_targets
  · intro π visible k a inner hr hu
    obtain ⟨π', inner', ht, hrel⟩ := cyclicActivation_sharedLoan_target hwf hloan hborrow hcut hwrite
      hwCut hbindings hlocalCut hlocalRoot hr
    exact ⟨π', visible, a, inner', ht, .refl rfl, hrel⟩
  · intro π k a p t inner hr
    obtain ⟨π', inner', ht, hrel⟩ := cyclicActivation_cmb_target hwf hloan hborrow hcut hwrite
      hwCut hbindings hlocalCut hlocalRoot hr
    exact ⟨π', a, p, t, inner', ht, hrel⟩
  · intro π visible k b₀ b f ts inner hr hlive
    obtain ⟨π', inner', ht, hrel⟩ := cyclicActivation_crl_target hwf hloan hborrow hcut hwrite
      hwCut hbindings hlocalCut hlocalRoot hr
    exact ⟨π', visible, b, ts, inner', ht, hrel⟩
  · intro π k Q a₀ initial b t hr
    obtain ⟨π₀, hs⟩ := cyclicActivation_sharedBorrow_origin hloan hcut hwrite hr
    exact ⟨π₀, b, t, hs⟩
  · exact hwf
  · intro π π' k Q a₀ initial a a' t t' hs ht
    exact hnosb hs

end Nested

end BorrowCheck.LLBCA

end
