module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedCyclicActivate
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

@[expose] public section

namespace BorrowCheck.LLBCA

open private ReturnObservation ReturnObservation.At Value.returnObservations
  Value.returnObservations_read Read.returnObservations ReturnObservation.mem_head
  Write.returnObservation_head EnvWrite.returnObservation_origin
  ReturnObservation.symbolic_at ReturnObservation.conditional_at
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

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
      | var | deref | loan | cycle | bot | field | ifThenElse => cases hc

private theorem Read.activationCyclic_inner {res vis : Bool} {ℓ : LoanId} {β₀ : Lifetime}
    {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value}
    {cut v : Value} {Q : PathElems}
    (hr : Read (if res then
      .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ β₀ β_l f_l ts_l cut)
      else .activationCyclicResLoan vis ℓ β₀ β_l f_l ts_l cut) Q v)
    (hnl : v ≠ .cyclicResLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) f_l ts_l cut)
    (hnw : v ≠ .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
      (.activationCyclicResLoan vis ℓ β₀ β_l f_l ts_l cut))
    (hnf : v ≠ .fakeMutLoan none
      (.cyclicResLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) f_l ts_l cut)) :
    ∃ R, Read cut R v := by
  obtain ⟨P, hQ, hi⟩ := Read.reservedLoanActivation_payload
    (inner := .cyclicResLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) f_l ts_l cut)
    hr hnw hnf
  rcases hi.single_child (Value.single_child_of_equations (e := .loan) (inner := cut)
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
    ⟨hP, he⟩ | ⟨R, hP, hread⟩
  · exact (hnl he.symm).elim
  · exact ⟨R, hread⟩

section Nested

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
  {π_l : Path} {P : PathElems} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
  {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b : BC.Value} {ts_l ts_b : List BC.Value}
  {current cut : Value}
  (hwf : Env.WellFormed D Δ Γ S Ω true)
  (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
  (hborrow : Read current P (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b))
  (hcut : Write current P
    (if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.cyclicResBorrow ℓ β₀ β_b f_b p_b ts_b)
    else .cyclicResBorrow ℓ β₀ β_b f_b p_b ts_b) cut)
  (hto : cut.toBC = current.toBC)
  (hwrite : EnvWrite Ω π_l
    (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
      (.activationCyclicResLoan vis ℓ β₀ β_l f_l ts_l cut)
    else .activationCyclicResLoan vis ℓ β₀ β_l f_l ts_l cut) Ω')
  (hwCut : cut.WellFormed D Δ Γ S ∅ true)
  (hbindings : ∀ b ∈ Ω'.bindings, b.2.WellFormed D Δ Γ S ∅ true)
  (hlocalCut : Value.SharedTransform D Δ Γ S
    (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b)
    (if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.cyclicResBorrow ℓ β₀ β_b f_b p_b ts_b)
    else .cyclicResBorrow ℓ β₀ β_b f_b p_b ts_b))
  (hlocalRoot : Value.SharedTransform D Δ Γ S
    (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)
    (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
      (.activationCyclicResLoan vis ℓ β₀ β_l f_l ts_l cut)
    else .activationCyclicResLoan vis ℓ β₀ β_l f_l ts_l cut))

include hwf hloan hborrow hcut hwrite hwCut hbindings hlocalCut hlocalRoot in
private theorem cyclicActivation_sharedLoan_target
    {π : Path} {visible : Bool} {k : LoanId} {a : Option Lifetime} {inner : Value}
    (hr : EnvRead Ω π (.shrLoan visible k a inner)) :
    ∃ π' inner', EnvRead Ω' π' (.shrLoan visible k a inner') ∧
      Value.SharedTransform D Δ Γ S inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    have hn := hborrow.activationRb_not_prefix hi (by intro he; cases he)
    have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hloan).2.2.2.1
    obtain ⟨inner', ht, hrel⟩ := hcut.sharedLoanTarget_shared hwf.declsWf hwCurrent hwCut
      hborrow hlocalCut hi hn
    exact ⟨π_l ++ (activationCurrentPrefix res vis β_l ++ Q), inner',
      hwrite.read_written.append ht.activationCyclic_wrap, hrel⟩
  · obtain ⟨inner', ht, hrel⟩ := hwrite.sharedLoanTarget_outside hwf.declsWf hwf.bindingsWf
      hloan hlocalRoot (hwrite.return_targetRoot_wf hbindings) hr hp
    exact ⟨π, inner', ht, hrel⟩

include hwf hloan hborrow hcut hwrite hwCut hbindings hlocalCut hlocalRoot in
private theorem cyclicActivation_cmb_target
    {π : Path} {k : LoanId} {a : Option Lifetime} {promise stored : BC.Value} {inner : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow k a promise stored inner)) :
    ∃ π' inner', EnvRead Ω' π' (.cyclicMutBorrow k a promise stored inner') ∧
      Value.SharedTransform D Δ Γ S inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    have hn := hborrow.activationRb_not_prefix hi (by intro he; cases he)
    have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hloan).2.2.2.1
    obtain ⟨inner', ht, hrel⟩ := hcut.cmbTarget_shared hwf.declsWf hwCurrent hwCut
      hborrow hlocalCut hi hn
    exact ⟨π_l ++ (activationCurrentPrefix res vis β_l ++ Q), inner',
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
      Value.SharedTransform D Δ Γ S inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    have hn := hborrow.activationRb_not_prefix hi (by intro he; cases he)
    have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hloan).2.2.2.1
    obtain ⟨inner', ht, hrel⟩ := hcut.crlTarget_shared hwf.declsWf hwCurrent hwCut
      hborrow hlocalCut hi hn
    exact ⟨π_l ++ (activationCurrentPrefix res vis β_l ++ Q), inner',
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
  · obtain ⟨S, hi⟩ := hs.activationCyclic_inner
      (by intro he; cases he) (by intro he; cases he) (by intro he; cases he)
    rcases hcut.read_cases hi with ⟨hd, ho⟩ | ⟨T, hS, ho⟩ | ⟨T, hP, hn, old, ho, hw⟩
    · exact ⟨π_l ++ (.loan :: S), hloan.append (.resLoan rfl rfl ho)⟩
    · have hinner : ∃ U, Read (.cyclicResBorrow ℓ β₀ β_b f_b p_b ts_b) U
          (.shrBorrow k Q a₀ initial b t) := by
        cases res_b with
        | false => exact ⟨T, ho⟩
        | true =>
            rcases ho.single_child (Value.single_child_of_equations (e := .loan)
                (inner := .cyclicResBorrow ℓ β₀ β_b f_b p_b ts_b)
                (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
              ⟨hT, he⟩ | ⟨U, hT, hi⟩
            · cases he
            · exact ⟨U, hi⟩
      obtain ⟨U, hi⟩ := hinner
      cases hi with
      | ifThenElse hv => cases hv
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
    (hnosb : Ω.NoHardShrBorrow Γ) : Env.WellFormed D Δ Γ S Ω' true := by
  have hD := hwf.declsWf
  have hwLoan := Env.wellFormed_read_at hwf.bindingsWf hloan
  have hwCurrent := hwLoan.2.2.2.1
  have hwBorrow := hwCurrent.read_at hborrow
  have hlocalCut : Value.SharedTransform D Δ Γ S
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
    · intro Γ' b t f' hΓ hge hm hcf
      obtain ⟨-, -, -, -, hseq, hc, hwp, hwf, hwts⟩ := hwBorrow
      have hwt : BC.Value.WellFormed D Δ.toBC t := by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hwp
        · exact hwts t hm'
      have hlatest := (hseq.mem_subtype (latestFuture_mem p_b ts_b)).toCompat hD hwp
      have hview := (hseq.mem_subtype hm).toCompat hD hwp
      exact .cyclicResBorrow rfl rfl hge hm hcf (.refl rfl)
        (BC.Value.WellFormed.mutBorrow_iff.mpr
          ⟨hcf.symm.trans (hc.symm.trans (hlatest.symm.trans hview)),
            (BC.Compat.wellFormed_iff hD hcf).mp hwf, hwt⟩)
    · exact Value.GuardsKnown.leaf (by intro s b u τ h; cases h)
        (by
          intro e c hc
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc)
  have hforgetCut := transportForgettableBackward hD hwCut hto (hforget.toBC hwCurrent)
  have hnRoot := Value.resLoan_cyclic_wf hwLoan hdead hwCut hto hforgetCut
  have hrootImage :
      (if res then Value.activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ β₀ β_l f_l ts_l cut)
      else .activationCyclicResLoan vis ℓ β₀ β_l f_l ts_l cut).toBC =
        (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).toBC := by
    cases res with
    | false =>
        cases vis with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationCyclicResLoan_toBC]
        | true => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationCyclicResLoan_toBC]
    | true => simp only [↓reduceIte, Value.toBC, hto]
  have hcutOrigin {Q w} {a : ReturnObservation} (hr : Read cut Q w) (ha : a.At w) :
      ∃ R u, Read current R u ∧ a.At u := by
    rcases hcut.read_cases hr with ⟨hd, hs⟩ | ⟨R, he, hi⟩ |
      ⟨R, he, hn, old, hs, hi⟩
    · exact ⟨Q, w, hs, ha⟩
    · have hm := Read.returnObservations hi (ReturnObservation.mem_head ha)
      cases res_b with
      | false => simp only [Bool.false_eq_true, if_false, Value.returnObservations, List.not_mem_nil] at hm
      | true => simp only [if_true, Value.returnObservations, List.not_mem_nil] at hm
    · exact ⟨Q, old, hs, Write.returnObservation_head hi hn ha⟩
  have hlocalRoot : Value.SharedTransform D Δ Γ S
      (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)
      (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ β₀ β_l f_l ts_l cut)
      else .activationCyclicResLoan vis ℓ β₀ β_l f_l ts_l cut) := by
    have hfutureWf : ∀ t ∈ f_l :: ts_l, BC.Value.WellFormed D Δ.toBC t := by
      intro t hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hwLoan.2.2.2.2.2.2.2.2.2.2.1
      · exact hwLoan.2.2.2.2.2.2.2.2.2.2.2 t hm
    apply Value.SharedTransform.activate_resLoan hD hwLoan hnRoot hrootImage hdead
    · intro Γ' b t hΓ hle hm
      cases res with
      | false =>
          exact .activationCyclicResLoan hle hm
            (BC.Value.WellFormed.mutLoan_iff.mpr (hfutureWf t hm))
      | true =>
          exact .activatedResLoanSkip rfl (.activationCyclicResLoan hle hm
            (BC.Value.WellFormed.mutLoan_iff.mpr (hfutureWf t hm)))
    · intro Q s b v' τ hr
      obtain ⟨R, hi⟩ := Read.activationCyclic_inner hr
        (by intro he; cases he) (by intro he; cases he) (by intro he; cases he)
      obtain ⟨R', u, hu, ha⟩ := hcutOrigin (a := .conditional s b) hi ⟨rfl, rfl⟩
      obtain ⟨child₀, other₀, rfl⟩ := ReturnObservation.conditional_at ha
      simp only [SymbolFacts.guard, hwf.guardFacts (hloan.append (.resLoan rfl rfl hu))]
  have hreserved :=
    Env.activateCyclic_reservedPairs hloan hborrow hcut hto hwrite hwf hcurrent hfuture
  have horigin : ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω' ρ v → a.At v →
      (∃ σ w, EnvRead Ω σ w ∧ a.At w) ∨ a.Known S := by
    apply EnvWrite.returnObservation_origin hwrite (fun hr ha => .inl ⟨_, _, hr, ha⟩)
    intro a ha
    have ha' : a ∈ cut.returnObservations := by
      cases res with
      | false | true =>
          cases vis with
          | false | true =>
              cases β_l with
              | none | some β =>
                  simpa [Value.activationCyclicResLoan, Value.reservedFutureView,
                    Value.returnObservations] using ha
    obtain ⟨Q, w, hr, ha⟩ := Value.returnObservations_read ha'
    obtain ⟨R, u, hu, ha⟩ := hcutOrigin hr ha
    exact .inl ⟨π_l ++ (.loan :: R), u, hloan.append (.resLoan rfl rfl hu), ha⟩
  have hsymOrigin {ρ s transparent lv}
      (hr : EnvRead Ω' ρ (.lit (some (s, transparent)) lv)) :
      ∃ ρ₀ transparent₀ lv₀,
        EnvRead Ω ρ₀ (.lit (some (s, transparent₀)) lv₀) ∧ lv₀.lit = lv.lit := by
    rcases horigin hr
      (show (ReturnObservation.symbolic s lv.lit).At
        (.lit (some (s, transparent)) lv) from ⟨rfl, rfl⟩) with ⟨ρ₀, w, hs, ha⟩ | hk
    · obtain ⟨transparent₀, lv₀, rfl, he⟩ := ReturnObservation.symbolic_at ha
      exact ⟨ρ₀, transparent₀, lv₀, hs, he.symm⟩
    · exact hk.elim
  have hguardFacts {ρ s b child other} (hr : EnvRead Ω' ρ (.ifThenElse s b child other)) :
      S.lookup s = some (.bool b) := by
    rcases horigin hr
      (show (ReturnObservation.conditional s b).At (.ifThenElse s b child other) from ⟨rfl, rfl⟩)
      with ⟨ρ₀, w, hs, ha⟩ | hk
    · obtain ⟨child₀, other₀, rfl⟩ := ReturnObservation.conditional_at ha
      exact hwf.guardFacts hs
    · exact SymbolFacts.lookup_of_guard hk
  have hsymbolFacts {ρ s transparent lv}
      (hr : EnvRead Ω' ρ (.lit (some (s, transparent)) lv)) : S.lookup s = some lv.lit := by
    obtain ⟨ρ₀, transparent₀, lv₀, hs, he⟩ := hsymOrigin hr
    rw [← he]
    exact hwf.symbolFacts hs
  refine {
    declsWf := hD
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := hbindings
    symbolicAgreement := fun hr hr' => by
      obtain ⟨ρ, transparent, lv, hs, he⟩ := hsymOrigin hr
      obtain ⟨ρ', transparent', lv', hs', he'⟩ := hsymOrigin hr'
      exact he.symm.trans ((hwf.symbolicAgreement hs hs').trans he')
    symbolicConditionalAgreement := fun hr hr' =>
      Option.some.inj ((hsymbolFacts hr).symm.trans (hguardFacts hr'))
    conditionalAgreement := fun hr hr' => by
      have he := Option.some.inj ((hguardFacts hr).symm.trans (hguardFacts hr'))
      injection he
    symbolFacts := hsymbolFacts
    guardFacts := hguardFacts
    mlToMb := Env.activateCyclic_mlToMb hloan hborrow hcut hto hwrite hwf
    mbToMl := Env.activateCyclic_mbToMl hloan hborrow hcut hto hwrite hwf
    cmlToCmb := Env.activateCyclic_cmlToCmb hloan hborrow hcut hto hwrite hwf
    cmbToCml := Env.activateCyclic_cmbToCml hloan hborrow hcut hto hwrite hwf
    rlToRb := hreserved.rlToRb
    rbToRl := hreserved.rbToRl
    crlToCrb := hreserved.crlToCrb
    crbToCrl := hreserved.crbToCrl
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
