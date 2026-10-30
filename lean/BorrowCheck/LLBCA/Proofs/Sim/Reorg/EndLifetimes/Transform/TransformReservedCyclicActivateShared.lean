module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedCyclicActivate
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableNative
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

@[expose] public section

namespace BorrowCheck.LLBCA

open private ReturnObservation ReturnObservation.At Value.returnObservations
  Value.returnObservations_read Read.returnObservations ReturnObservation.mem_head
  Write.returnObservation_head EnvWrite.returnObservation_origin
  ReturnObservation.symbolic_at ReturnObservation.conditional_at
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

private theorem Read.activationRb_not_prefix {source v : Value} {P Q : PathElems}
    {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (hb : Read source P (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f))
    (hr : Read source Q v) (hne : v ≠ .resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f) : ¬ P <+: Q := by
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
    {ηs : List Lifetime} {cut v : Value} {Q : PathElems}
    (hr : Read (if res then
      .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) ηs
      else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) Q v)
    (hnl : v ≠ .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) f_l ts_l cut)
    (hnw : v ≠ .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
      (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) ηs)
    (hnf : v ≠ .fakeMutLoan none
      (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) f_l ts_l cut)) :
    ∃ R, Read cut R v := by
  obtain ⟨P, hQ, hi⟩ := Read.reservedLoanActivation_payload
    (inner := .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) f_l ts_l cut)
    hr hnw hnf
  rcases hi.single_child (Value.single_child_of_equations (e := .loan) (inner := cut)
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
    ⟨hP, he⟩ | ⟨R, hP, hread⟩
  · exact (hnl he.symm).elim
  · exact ⟨R, hread⟩

/-- A write leaves the descent index along its own path unchanged: every node above
    the written subtree is rebuilt with the same head. -/
private theorem Value.alphaAt_write_self {Γ : LftCtx} {Α : BC.LftSet}
    {w new out : Value} {P : PathElems} (hwrite : Write w P new out) :
    Value.alphaAt Γ Α out P = Value.alphaAt Γ Α w P := by
  induction hwrite generalizing Α with
  | base hP _ => subst hP; rfl
  | ifThenElse hv hp ho _ ih => subst hv; subst hp; subst ho; exact ih
  | resLoan hv hp ho _ ih => subst hv; subst hp; subst ho; exact ih
  | activatedResLoan hv hp ho _ ih => subst hv; subst hp; subst ho; exact ih
  | ghost hv hp ho _ ih => subst hv; subst hp; subst ho; exact ih
  | activatedResBorrow hv hp ho _ ih => subst hv; subst hp; subst ho; exact ih
  | cyclicResLoan hv hp ho _ ih => subst hv; subst hp; subst ho; exact ih
  | var hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | derefBox hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | derefMutBorrow hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | cyclicMutBorrow hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | virtualMutLoan hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | fakeMutLoan hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | bot hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | shrLoan hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | @fieldTuple _ _ _ vi vi' vs i _ _ hv hlookup hP hout _ ih =>
      subst hv; subst hP; subst hout
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hset : (vs.set i vi')[i]? = some vi' := by simp [hi]
      simp only [Value.alphaAt, hlookup, hset]
      exact ih
  | @fieldAdt _ _ _ vi vi' T n? cons αs τs vs ηs i _ _
      hv hlookup hP hout _ ih =>
      subst hv; subst hP; subst hout
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hset : (vs.set i vi')[i]? = some vi' := by simp [hi]
      simp only [Value.alphaAt, hlookup, hset]
      exact ih

section Nested

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
  {π_l : Path} {P : PathElems} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
  {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
  {current cut : Value}
  (hwf : Env.WellFormed D Δ Γ Ω true)
  (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
  (hborrow : Read current P (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
  (hcut : Write current P
    (if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
    else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b) cut)
  (hto : cut.toBC = current.toBC)
  (hwrite : EnvWrite Ω π_l
    (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
      (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) current.hiddenOf.toList
    else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) Ω')
  (hwCut : cut.WellFormed D Δ Γ ∅ true)
  (hbindings : ∀ b ∈ Ω'.bindings, b.2.WellFormed D Δ Γ ∅ true)
  (hlocalCut : Value.SharedTransform D Δ Γ
    (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b)
    (if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
    else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b))
  (hlocalRoot : Value.SharedTransform D Δ Γ
    (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)
    (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
      (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) current.hiddenOf.toList
    else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut))

include hwf hloan hborrow hcut hwrite hwCut hbindings hlocalCut hlocalRoot in
private theorem cyclicActivation_sharedLoan_target
    {π : Path} {visible : Bool} {k : LoanId} {a : Option Lifetime} {inner : Value}
    (hdead : BC.LftDead Γ (some α₀))
    (hr : EnvRead Ω π (.shrLoan visible k a inner)) :
    ∃ π' inner', EnvRead Ω' π' (.shrLoan visible k a inner') ∧
      Value.SharedTransform D Δ Γ inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    have hn := hborrow.activationRb_not_prefix hi (by intro he; cases he)
    have hwCurrent : current.WellFormed D Δ Γ ∅ true :=
      (Env.wellFormed_read_at hwf.bindingsWf hloan hwf.declsWf).2.2.2.1.to_empty_alpha
        (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
    obtain ⟨inner', ht, hrel⟩ := hcut.sharedLoanTarget_shared hwf.declsWf hwCurrent hwCut
      hborrow hlocalCut hi hn
    exact ⟨π_l ++ (activationCurrentPrefix res vis β_l ++ Q), inner',
      hwrite.read_written.append ht.activationCyclic_wrap, hrel⟩
  · obtain ⟨inner', ht, hrel⟩ := hwrite.sharedLoanTarget_outside hwf.declsWf hwf.bindingsWf
      hloan hlocalRoot (fun hl hv => hwrite.return_targetRoot_wf hbindings hl hv hwf.declsWf) hr hp
    exact ⟨π, inner', ht, hrel⟩

include hloan hcut hwrite in
private theorem cyclicActivation_sharedBorrow_origin
    {π : Path} {k : LoanId} {a₀ : Lifetime}
    {initial t : BC.Value} {b : Option Lifetime}
    (hr : EnvRead Ω' π (.shrBorrow k a₀ initial b t)) :
    ∃ π₀, EnvRead Ω π₀ (.shrBorrow k a₀ initial b t) := by
  rcases hwrite.read_cases hr with ⟨hd, hs⟩ | ⟨R, hπ, hs⟩ | ⟨R, hπ, hn, old, hs, hw⟩
  · exact ⟨π, hs⟩
  · obtain ⟨S, hi⟩ := hs.activationCyclic_inner
      (by intro he; cases he) (by intro he; cases he) (by intro he; cases he)
    rcases hcut.read_cases hi with ⟨hd, ho⟩ | ⟨T, hS, ho⟩ | ⟨T, hP, hn, old, ho, hw⟩
    · exact ⟨π_l ++ (.loan :: S), hloan.append (.resLoan rfl rfl ho)⟩
    · have hinner : ∃ U, Read (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b) U
          (.shrBorrow k a₀ initial b t) := by
        cases res_b with
        | false => exact ⟨T, ho⟩
        | true =>
            rcases ho.single_child (Value.single_child_of_equations (e := .loan)
                (inner := .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
                (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
              ⟨hT, he⟩ | ⟨U, hT, hi⟩
            · cases he
            · exact ⟨U, hi⟩
      obtain ⟨U, hi⟩ := hinner
      cases hi with
      | ifThenElse hv => cases hv
      | base hp hv => cases hv
      | var hv | derefBox hv | derefMutBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | bot hv | fieldTuple hv | fieldAdt hv | ghost hv => cases hv
    · exact (hw.shrBorrow_not_ancestor hn).elim
  · exact (hw.shrBorrow_not_ancestor hn).elim

include hwf hloan hborrow hcut hto hwrite hwCut hbindings in
/-- Activating a cyclic reserved borrow keeps the environment well formed. -/
theorem Env.activateCyclic_wellFormed
    (hdead : BC.LftDead Γ (some α₀))
    (hcurrent : HasType D Δ Γ ∅ current p_b)
    (hfuture : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f_b f_l)
    (hforget : Forgettable₀ D Δ (.ext Γ) ∅ true current)
    (hnosb : Ω.NoHardShrBorrow Γ) :
    Env.WellFormed D Δ Γ Ω' true := by
  have hD := hwf.declsWf
  have hwLoan := Env.wellFormed_read_at hwf.bindingsWf hloan hwf.declsWf
  have hwCurrent : current.WellFormed D Δ Γ ∅ true :=
    hwLoan.2.2.2.1.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
  have hwBorrow := hwCurrent.read_at hborrow
  have hlocalCut : Value.SharedTransform D Δ Γ
      (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b)
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b) := by
    apply Value.SharedTransform.activate_resBorrow hD hwBorrow
    · obtain ⟨hα, hβ, hαβ, hres, hseqRB, hc, hpin, hwp, hwf, hwts⟩ := hwBorrow
      have hseq : subtypeSequence D Δ (.ext Γ) (BC.LftSet.filterLe Γ (some β₀)
          (Value.alphaAt Γ ∅ current P))
          p_b ts_b := hseqRB
      have hwNew := hwCut.read_at hcut.readback
      rw [Value.alphaAt_write_self hcut] at hwNew
      cases res_b with
      | false => exact ⟨hβ, hwNew.2.1, hc.symm, hpin, hseq, hwf, hwp, hwts⟩
      | true =>
          refine ⟨.resBorrow rfl hc (BC.Value.WellFormed.latestFuture hwp hwts) hwf,
            ⟨hβ, ?_, hc.symm, hpin, hseq, hwf, hwp, hwts⟩, ?_⟩
          · exact hwNew.2.1.2.1
          · exact HasType.of_subtype (.refl (by simp only [Value.toBC]))
    · intro U' Γ' m b t f' hmI hΓ hge hm hc
      exact .cyclicResBorrow rfl rfl hge hm hc (BC.ExtSubtype.refl_ext _)
  have hforgetCut : Forgettable₀ D Δ (.ext Γ) ∅ true cut := by
    cases res_b with
    | false =>
        exact Forgettable.of_hiddenOf_eq (w := current)
          (Forgettable.write hcut hborrow (by simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC])
            (by simp [Value.hiddenAdt]) (by simp [Value.retained])
            (fun hf => hf.resBorrow_makeCyclic) hforget)
          (hcut.hiddenOf_congr hborrow (by simp [Value.hiddenAdt]) (by simp [Value.retained]))
    | true =>
        exact Forgettable.of_hiddenOf_eq (w := current)
          (ForgettableU.write_extLike hcut hborrow (by simp only [↓reduceIte, Value.toBC]; rfl)
            (by simp [Value.hiddenAdt]) (by simp [Value.retained])
            (fun _ _ hf => hf.resBorrow_makeCyclic)
            rfl rfl hforget)
          (hcut.hiddenOf_congr hborrow (by simp [Value.hiddenAdt]) (by simp [Value.retained]))
  have hnRoot := Value.resLoan_cyclic_wf (Α_c := Α_c) hD hwLoan hdead hwCut hto hforgetCut
  have hrootImage :
      (if res then Value.activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) current.hiddenOf.toList
      else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut).toBC =
        (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).toBC := by
    cases res with
    | false =>
        cases vis with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationCyclicResLoan_toBC]
        | true => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationCyclicResLoan_toBC]
    | true => simp only [↓reduceIte, Value.toBC, hto]
  have hlocalRoot : Value.SharedTransform D Δ Γ
      (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)
      (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) current.hiddenOf.toList
      else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) := by
    apply Value.SharedTransform.activate_resLoan hD hwLoan hnRoot hrootImage hdead
    · intro Γ' m
      cases res with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte,
            Value.sharedHiddenConstraints_activationCyclicResLoan]
      | true =>
          simp only [↓reduceIte, Value.sharedHiddenConstraints_activatedResLoan,
            Value.sharedHiddenConstraints_activationCyclicResLoan]
    intro U' Γ' m b t hmI hΓ hle hm
    have hbase : SharedSubtypeVTB D Δ U' Γ' m
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) (.mutLoan b t) := by
      unfold Value.activationCyclicResLoan
      rcases hle with hle | ⟨ρ, hρ, hle⟩
      · exact (SharedSubtypeVTB.cyclicResLoan rfl hle hm
          (BC.ExtSubtype.refl_ext _)).reservedFutureView
      · exact (SharedSubtypeVTB.cyclicResLoanExists rfl hρ hle hm
          (BC.ExtSubtype.refl_ext _)).reservedFutureView
    cases res with
    | false => exact hbase
    | true => exact .activatedResLoanSkip rfl hbase
  have hcontents : Ω'.CyclicContents D Δ Γ := by
    -- TODO(exadt-w3): the content conjuncts of `Env.WellFormed` (P-SHV) after activating a
    -- cyclic reserved borrow: the activated pair's retained value `cut` is typed at `p_b`
    -- (`HasType.write_congr`, as in `Env.activateCyclic_reservedPairs`); every other retained
    -- value (cyclic mutable borrow / cyclic reserved loan) is rewritten by
    -- `Value.activationEndpoint` only up to its image (`c'.toBC = c.toBC`), so its typing at the
    -- loan's base future type / borrow's promised type needs a transport keeping the hidden
    -- lifetimes (`c.hiddenOf ≤ c'.hiddenOf`, `HasType.ofSubtypeBack_at`).
    sorry
  have hreserved :=
    Env.activateCyclic_reservedPairs hloan hborrow hcut hto hwrite hwf hcurrent hfuture hcontents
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
  have horigin : ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω' ρ v → a.At v →
      ∃ σ w, EnvRead Ω σ w ∧ a.At w := by
    apply EnvWrite.returnObservation_origin hwrite (fun hr ha => ⟨_, _, hr, ha⟩)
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
    exact ⟨π_l ++ (.loan :: R), u, hloan.append (.resLoan rfl rfl hu), ha⟩
  have hsymOrigin {ρ s visible lv} (hr : EnvRead Ω' ρ (.lit (some (s, visible)) lv)) :
      ∃ ρ₀ visible₀ lv₀, EnvRead Ω ρ₀ (.lit (some (s, visible₀)) lv₀) ∧ lv.lit = lv₀.lit := by
    obtain ⟨ρ₀, w, hs, ha⟩ := horigin (a := .symbolic s lv.lit) hr ⟨rfl, rfl⟩
    obtain ⟨visible₀, lv₀, rfl, he⟩ := ReturnObservation.symbolic_at ha
    exact ⟨ρ₀, visible₀, lv₀, hs, he⟩
  have hcondOrigin {ρ s b child pin other} (hr : EnvRead Ω' ρ (.ifThenElse s b child pin other)) :
      ∃ ρ₀ child₀ pin₀ other₀, EnvRead Ω ρ₀ (.ifThenElse s b child₀ pin₀ other₀) := by
    obtain ⟨ρ₀, w, hs, ha⟩ := horigin (a := .conditional s b) hr ⟨rfl, rfl⟩
    obtain ⟨child₀, pin₀, other₀, rfl⟩ := ReturnObservation.conditional_at ha
    exact ⟨ρ₀, child₀, pin₀, other₀, hs⟩
  refine {
    declsWf := hD
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := hbindings
    symbolicAgreement := fun hr hr' => by
      obtain ⟨ρ, visible, lv, hs, he⟩ := hsymOrigin hr
      obtain ⟨ρ', visible', lv', hs', he'⟩ := hsymOrigin hr'
      exact he.trans ((hwf.symbolicAgreement hs hs').trans he'.symm)
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, visible, lv, hs, he⟩ := hsymOrigin hr
      obtain ⟨ρ', child, pin, other, hs'⟩ := hcondOrigin hr'
      exact he.trans (hwf.symbolicConditionalAgreement hs hs')
    conditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, child, pin, other, hs⟩ := hcondOrigin hr
      obtain ⟨ρ', child', pin', other', hs'⟩ := hcondOrigin hr'
      exact hwf.conditionalAgreement hs hs'
    mlToMb := Env.activateCyclic_mlToMb hloan hborrow hcut hto hwrite hwf
    mbToMl := Env.activateCyclic_mbToMl hloan hborrow hcut hto hwrite hwf
    cmlToCmb := Env.activateCyclic_cmlToCmb hloan hborrow hcut hto hwrite hwf
    cmbToCml := Env.activateCyclic_cmbToCml hloan hborrow hcut hto hwrite hwf
    rlToRb := hreserved.rlToRb
    rbToRl := hreserved.rbToRl
    crlToCrb := hreserved.crlToCrb
    crbToCrl := hreserved.crbToCrl
    cmbContent := hcontents.1
    crlContent := hcontents.2
    loanUnique := Env.activateCyclic_ownerUnique hloan hborrow hcut hto hwrite hwf true
    borrowUnique := Env.activateCyclic_ownerUnique hloan hborrow hcut hto hwrite hwf false
    sbToSl := ?_ }
  apply Env.sbToSl_of_live_targets_seg
  · intro π visible k a inner hr hu
    obtain ⟨π', inner', ht, hrel⟩ := cyclicActivation_sharedLoan_target hwf hloan hborrow hcut hwrite
      hwCut hbindings hlocalCut hlocalRoot hdead hr
    exact ⟨π', visible, a, inner', ht, .refl rfl, hrel⟩
  · intro π k a₀ initial b t hr
    obtain ⟨π₀, hs⟩ := cyclicActivation_sharedBorrow_origin hloan hcut hwrite hr
    exact ⟨π₀, b, t, hs⟩
  · intro π k Α β τ_p_0 τ_p τ_c_0 τ_c v_c hb
    by_cases hp : Path.IsPrefix π_l π
    · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current)
        hloan hb hp
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (by intro he; cases he)
      have hn := hborrow.activationRb_not_prefix hi (by intro he; cases he)
      obtain ⟨c', ht, hrel⟩ := hcut.cmbTarget_shared hD hwCurrent hwCut hborrow hlocalCut hi hn
      exact ⟨_, Α, β, τ_p_0, τ_p, τ_c_0, τ_c, c',
        hwrite.read_written.append ht.activationCyclic_wrap, hrel.segLive⟩
    · obtain ⟨c', ht, hrel⟩ := hwrite.cyclicMutBorrowTarget_outside hD hwf.bindingsWf
        hloan hlocalRoot (fun hl hv => hwrite.return_targetRoot_wf hbindings hl hv hD) hb hp
      exact ⟨π, Α, β, τ_p_0, τ_p, τ_c_0, τ_c, c', ht, hrel.segLive⟩
  · intro π vis' k Α b₀ b τ_f τs c hl _
    by_cases hp : Path.IsPrefix π_l π
    · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current)
        hloan hl hp
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (by intro he; cases he)
      have hn := hborrow.activationRb_not_prefix hi (by intro he; cases he)
      obtain ⟨c', ht, hrel⟩ := hcut.crlTarget_shared hD hwCurrent hwCut hborrow hlocalCut hi hn
      exact ⟨_, vis', Α, b, τ_f, τs, c',
        hwrite.read_written.append ht.activationCyclic_wrap, hrel.segLive⟩
    · obtain ⟨c', ht, hrel⟩ := hwrite.cyclicResLoanTarget_outside hD hwf.bindingsWf
        hloan hlocalRoot (fun hl hv => hwrite.return_targetRoot_wf hbindings hl hv hD) hl hp
      exact ⟨π, vis', Α, b, τ_f, τs, c', ht, hrel.segLive⟩
  · intro π π' vis vis' k a a' v v' hl hl'
    exact Env.activateCyclic_ownerUnique hloan hborrow hcut hto hwrite hwf true hl hl' rfl rfl
  · exact hwf
  · intro π π' k a₀ initial a a' t t' hs ht
    exact hnosb hs

end Nested

end BorrowCheck.LLBCA

end
