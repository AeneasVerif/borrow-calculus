module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Read.tuple_root_or_field
    {vs : List Value} {r : Value} {Q : PathElems}
    (hread : Read (.tuple vs) Q r) :
    (Q = [] ∧ r = .tuple vs) ∨
    ∃ i component R,
      vs[i]? = some component ∧
      Q = .field i :: R ∧ Read component R r := by
  cases Q with
  | nil =>
      exact Or.inl ⟨rfl, Read.det hread (.base rfl rfl)⟩
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ := Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild
      | ifThenElse => simp [Value.childAt] at hchild
      | field i =>
          exact Or.inr ⟨i, child, R, hchild, rfl, hinner⟩

private theorem Value.EndTransform.tuple_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {vs : List Value} {i : Nat}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (hlookup : vs[i]? = some source)
    (htargetWf : (Value.tuple (vs.set i target)).WellFormed D Δ Γ Α true) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      Value.SatBelowModeB Γ' U m (.tuple vs) →
      SharedSubtypeVTB D Δ U Γ' m (.tuple vs) τ →
      SharedSubtypeVTB D Δ U Γ' m (.tuple (vs.set i target)) τ := by
  intro U Γ' m τ hm hΓΓ' hsat hview
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.tuple vs) σ →
      CompatType D (.tuple (vs.set i target)) σ := by
    intro σ hcompat
    have hback :
        BC.Subtype D Δ.toBC Γ ∅
          (Value.tuple (vs.set i target)).toBC
          (Value.tuple vs).toBC := by
      simp only [Value.toBC]
      exact .tuple rfl rfl (by simp) (fun j hj => by
        by_cases hji : j = i
        · subst j
          simpa [List.getElem_map, List.getElem_set, hi, hget] using
            h.subtypeBack
        · exact .refl (by
            simp [List.getElem_map,
              List.getElem_set_ne (fun heq => hji heq.symm)]))
    exact BC.Compat.trans (hback.toCompatRec hD htargetWf.toBC htargetWf.toBC_closed) hcompat
  generalize hsrc : Value.tuple vs = w at hview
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
  | tuple hsource hτ hlen hcomponents =>
      subst hsource
      injection hsrc with hvalues
      subst hvalues
      exact .tuple rfl hτ (by simpa using hlen) (fun j hj => by
        have hjSource : j < vs.length := by simpa using hj
        by_cases hji : j = i
        · subst j
          have hcomponent := hcomponents i hi
          rw [hget] at hcomponent
          simpa [List.getElem_set, hi] using
            h.sharedView hm hΓΓ'
              (hsat.sub (fun _ => hget ▸ Value.sharedHiddenConstraints_tuple_subset i hi))
              hcomponent
        · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
            hcomponents j hjSource)
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv
  | deadMutBorrowExists hv | shrBorrow hv | deadShrBorrow hv | mutLoan hv | mutLoanExists hv
  | virtualMutLoan hv | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv
  | fakeMutLoanExists hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | resBorrow hv | resBorrowExists hv | cyclicResBorrow hv | cyclicResBorrowExists hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv
  | cyclicResLoan hv | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv
  | box hv | fnPtr hv | botBot hv | botEnter hv | shrLoanLeft hv | adt hv
  | adtView hv | cons hv | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ghost hv =>
      subst hv
      cases hsrc

private theorem List.set_lookup_cases
    {vs : List Value} {i j : Nat} {target component : Value}
    (hi : i < vs.length)
    (hlookup : (vs.set i target)[j]? = some component) :
    (j = i ∧ component = target) ∨
    (j ≠ i ∧ vs[j]? = some component) := by
  by_cases hji : j = i
  · subst j
    left
    have heq : some target = some component := by
      simpa [hi] using hlookup
    exact ⟨rfl, (Option.some.inj heq).symm⟩
  · right
    refine ⟨hji, ?_⟩
    obtain ⟨hj, hget⟩ :=
      List.getElem?_eq_some_iff.mp hlookup
    have hjSource : j < vs.length := by simpa using hj
    rw [List.getElem_set_ne (fun heq => hji heq.symm)] at hget
    exact List.getElem?_eq_some_iff.mpr ⟨hjSource, hget⟩

theorem Value.EndTransform.tuple {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {vs : List Value} {i : Nat}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (hlookup : vs[i]? = some source)
    (hsourceLoans : (Value.tuple vs).loanSet ⊆ Λ)
    (hsourceWf : (Value.tuple vs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.tuple (vs.set i target)).WellFormed D Δ Γ Α true) :
    Value.EndTransform D Δ Γ Α Λ
      (.tuple vs) (.tuple (vs.set i target)) := by
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have htargetLookup :
      (vs.set i target)[i]? = some target := by
    simp [hi]
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := by
      simp only [Value.toBC]
      exact .tuple rfl rfl (by simp) (fun j hj => by
        by_cases hji : j = i
        · subst j
          simpa [List.getElem_set, hi, hget] using h.subtypeBack
        · exact .refl (by
            simp [List.getElem_set_ne (fun heq => hji heq.symm)]))
    hiddenGrows := Value.HiddenGrows.tuple_set hlookup h.hiddenGrows
    sharedView := h.tuple_sharedView hD hlookup htargetWf
    shcRev := h.shcRev.tupleSet hlookup
    placeEval := ?_
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    cyclicLinks := cyclicLinksR_fields
      (by
        intro e u hc
        cases e with
        | field j => exact ⟨j, rfl, hc⟩
        | _ => simp [Value.childAt] at hc)
      (by
        intro e u hc
        cases e with
        | field j => exact ⟨j, rfl, hc⟩
        | _ => simp [Value.childAt] at hc)
      (fun _ _ => rfl) (fun _ _ => rfl) trivial trivial (by simp)
      (fun j hj => by
        by_cases hji : j = i
        · subst j
          simpa [List.getElem_set, hi, hget] using h.cyclicLinks
        · exact (by
            simp only [List.getElem_set_ne (fun heq => hji heq.symm)]
            exact Value.CyclicLinksR.refl (fun _ => .refl)))
    sharedLoanUnique := ?_
    reservedRecords := by
      apply Values.reservedRecords_relR (by simp) _ 0
      intro j hj
      by_cases hji : j = i
      · subst j
        simpa only [List.getElem_set_self (by simpa using hi), hget] using h.reservedRecords
      · rw [List.getElem_set_ne (fun he => hji he.symm)]
        exact Value.ReservedRecordsR.refl (fun _ => .refl) _
    segLive := Value.SegLive.tupleSet hlookup h.segLive
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.tuple (vs.set i target), π, .base hP rfl,
          fun _ => ⟨⟨Α, htargetWf⟩,
            fun hm hview =>
              h.tuple_sharedView hD hlookup htargetWf hm
                (BC.Ctx.Le.refl Γ) hview⟩⟩
    | @fieldTuple _ _ _ component _ values j _ Q _
        hroot hcomponentLookup hP hinner =>
        injection hroot with hvalues
        subst values
        subst P
        by_cases hji : j = i
        · subst j
          have hcomponent :
              component = source :=
            Option.some.inj (hcomponentLookup.symm.trans hlookup)
          subst component
          obtain ⟨out', π', hinner', hpres⟩ :=
            h.placeEval hinner hcap
          exact ⟨out', π',
            .fieldTuple rfl htargetLookup rfl hinner', hpres⟩
        · obtain ⟨hj, hcomponent⟩ :=
            List.getElem?_eq_some_iff.mp hcomponentLookup
          have htargetComponent :
              (vs.set i target)[j]? = some component := by
            apply List.getElem?_eq_some_iff.mpr
            refine ⟨by simpa using hj, ?_⟩
            simpa [List.getElem_set_ne
              (fun heq => hji heq.symm)] using hcomponent
          exact ⟨out, π_out,
            .fieldTuple rfl htargetComponent rfl hinner,
            fun hwf => ⟨⟨_, hwf⟩, fun _ _ hview => hview⟩⟩
    | fieldAdt hroot hcomponentLookup hP hinner =>
        simp only [reduceCtorEq] at *
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | cyclicMutLoan hv hborrow hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
  · constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    rcases hread.tuple_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · by_cases hji : j = i
      · subst j
        have hcomponent :
            component = source :=
          Option.some.inj (hcomponentLookup.symm.trans hlookup)
        subst component
        obtain ⟨R', vis', β, τs', htarget, hbranches, hle, hsub⟩ :=
          h.mutLoanTargets.read hinner
        exact ⟨.field i :: R', vis', β, τs',
          .fieldTuple rfl htargetLookup rfl htarget,
          by simpa using hbranches, hle, hsub⟩
      · have htargetComponent :
            (vs.set i target)[j]? = some component := by
          obtain ⟨hj, hgetComponent⟩ :=
            List.getElem?_eq_some_iff.mp hcomponentLookup
          exact List.getElem?_eq_some_iff.mpr ⟨by simpa using hj, by
            simpa [List.getElem_set_ne
              (fun heq => hji heq.symm)] using hgetComponent⟩
        exact ⟨.field j :: R, vis, α, τs,
          .fieldTuple rfl htargetComponent rfl hinner,
          rfl, .refl rfl, ∅, BC.ExtSubtype.refl_ext _⟩
  · constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    rcases hread.tuple_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · rcases List.set_lookup_cases hi hcomponentLookup with
        ⟨hjiEq, hcomponentEq⟩ | ⟨hji, hsourceComponent⟩
      · subst j
        subst component
        obtain ⟨R₀, vis₀, β, τs₀, hsource, hbranches, hle, hsub⟩ :=
          h.mutLoanOrigins.read hinner
        exact ⟨.field i :: R₀, vis₀, β, τs₀,
          .fieldTuple rfl hlookup rfl hsource,
          by simpa using hbranches, hle, hsub⟩
      · exact ⟨.field j :: R, vis, α, τs,
          .fieldTuple rfl hsourceComponent rfl hinner,
          rfl, .refl rfl, ∅, BC.ExtSubtype.refl_ext _⟩
  · constructor
    intro Q ℓ α₀ α τ_p_0 τ_p current hread
    rcases hread.tuple_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · by_cases hji : j = i
      · subst j
        have hcomponent :
            component = source :=
          Option.some.inj (hcomponentLookup.symm.trans hlookup)
        subst component
        obtain ⟨R', β, τ'_p, current', htarget,
            htrace, hle, hpromise⟩ :=
          h.mutBorrowTargets.read hinner
        exact ⟨.field i :: R', β, τ'_p, current',
          .fieldTuple rfl htargetLookup rfl htarget,
          by simpa using htrace, hle, hpromise⟩
      · have htargetComponent :
            (vs.set i target)[j]? = some component := by
          obtain ⟨hj, hgetComponent⟩ :=
            List.getElem?_eq_some_iff.mp hcomponentLookup
          exact List.getElem?_eq_some_iff.mpr ⟨by simpa using hj, by
            simpa [List.getElem_set_ne
              (fun heq => hji heq.symm)] using hgetComponent⟩
        exact ⟨.field j :: R, α, τ_p, current,
          .fieldTuple rfl htargetComponent rfl hinner,
          rfl, .refl rfl, BC.ExtSubtype.refl_ext _⟩
  · constructor
    intro Q ℓ α₀ α τ_p_0 τ_p current hread
    rcases hread.tuple_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · rcases List.set_lookup_cases hi hcomponentLookup with
        ⟨hjiEq, hcomponentEq⟩ | ⟨hji, hsourceComponent⟩
      · subst j
        subst component
        obtain ⟨R₀, β₀, β, σ_p, sourceCurrent,
          hsource, htrace⟩ :=
          h.mutBorrowOrigins.read hinner
        exact ⟨.field i :: R₀, β₀, β, σ_p, sourceCurrent,
          .fieldTuple rfl hlookup rfl hsource,
          by simpa using htrace⟩
      · exact ⟨.field j :: R, α₀, α, τ_p, current,
          .fieldTuple rfl hsourceComponent rfl hinner, rfl⟩
  · constructor
    intro Q visR ℓ α inner hread husable
    rcases hread.tuple_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · by_cases hji : j = i
      · subst j
        have hcomponent :
            component = source :=
          Option.some.inj (hcomponentLookup.symm.trans hlookup)
        subst component
        obtain ⟨R', visT, β, inner', htarget, hbranches,
            hle, hview, hplace⟩ :=
          h.sharedLoanTargets.read hinner husable
        exact ⟨.field i :: R', visT, β, inner',
          .fieldTuple rfl htargetLookup rfl htarget,
          by simpa using hbranches, hle, hview, hplace⟩
      · have htargetComponent :
            (vs.set i target)[j]? = some component := by
          obtain ⟨hj, hgetComponent⟩ :=
            List.getElem?_eq_some_iff.mp hcomponentLookup
          exact List.getElem?_eq_some_iff.mpr ⟨by simpa using hj, by
            simpa [List.getElem_set_ne
              (fun heq => hji heq.symm)] using hgetComponent⟩
        exact ⟨.field j :: R, visR, α, inner,
          .fieldTuple rfl htargetComponent rfl hinner,
          rfl, .refl rfl, Value.LoanViewTransport.refl _,
          fun hpe hcap => ⟨_, _, hpe,
            fun hwf => ⟨⟨_, hwf⟩, fun _ _ hview => hview⟩⟩⟩
  · constructor
    intro Q visR ℓ α inner hread
    rcases hread.tuple_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · rcases List.set_lookup_cases hi hcomponentLookup with
        ⟨hjiEq, hcomponentEq⟩ | ⟨hji, hsourceComponent⟩
      · subst j
        subst component
        rcases h.sharedLoanOriginsOrFresh.read hinner with
          ⟨R₀, vis₀, β, sourceInner, hsource, hbranches⟩ | hfresh
        · exact Or.inl ⟨.field i :: R₀, vis₀, β, sourceInner,
            .fieldTuple rfl hlookup rfl hsource,
            by simpa using hbranches⟩
        · exact Or.inr hfresh
      · exact Or.inl ⟨.field j :: R, visR, α, inner,
          .fieldTuple rfl hsourceComponent rfl hinner, rfl⟩
  · constructor
    intro Q ℓ α₀ τ₀ α τ hread
    rcases hread.tuple_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · rcases List.set_lookup_cases hi hcomponentLookup with
        ⟨hjiEq, hcomponentEq⟩ | ⟨hji, hsourceComponent⟩
      · subst j
        subst component
        obtain ⟨R₀, β, σ, hsource, hbranches, hle, hsub⟩ :=
          h.sharedBorrowOrigins.read hinner
        exact ⟨.field i :: R₀, β, σ,
          .fieldTuple rfl hlookup rfl hsource,
          by simpa using hbranches, hle, hsub⟩
      · exact ⟨.field j :: R, α, τ,
          .fieldTuple rfl hsourceComponent rfl hinner,
          rfl, .refl rfl, .refl⟩
  · intro huniq Q Q' visR visR' ℓ α α' inner inner' hread hread'
    have hsourceUnique : source.SharedLoanUnique := by
      intro R R' visS visS' k β β' value value' hsource hsource'
      have hpath := huniq
        (.fieldTuple rfl hlookup rfl hsource)
        (.fieldTuple rfl hlookup rfl hsource')
      exact (List.cons.inj hpath).2
    have htargetUnique : target.SharedLoanUnique :=
      h.sharedLoanUnique hsourceUnique
    rcases hread.tuple_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · rcases hread'.tuple_root_or_field with
        ⟨rfl, hroot'⟩ | ⟨j', component', R',
          hcomponentLookup', rfl, hinner'⟩
      · simp at hroot'
      · rcases List.set_lookup_cases hi hcomponentLookup with
          ⟨hjiEq, hcomponentEq⟩ | ⟨hji, hsourceComponent⟩
        · subst j
          subst component
          rcases List.set_lookup_cases hi hcomponentLookup' with
            ⟨hj'iEq, hcomponent'Eq⟩ | ⟨hj'i, hsourceComponent'⟩
          · rw [hj'iEq]
            subst component'
            exact congrArg (fun S => PathElem.field i :: S)
              (htargetUnique hinner hinner')
          · rcases h.sharedLoanOriginsOrFresh.read hinner with
              ⟨S, visS, β, value, hsource, hbranches⟩ | hfresh
            · have hpath := huniq
                (.fieldTuple rfl hlookup rfl hsource)
                (.fieldTuple rfl hsourceComponent' rfl hinner')
              injection hpath with hhead
              injection hhead with hindex
              exact (hj'i hindex).elim
            · have hmem :
                  ℓ ∈ (Value.tuple vs).loanSet :=
                by
                  have hmemList :=
                    (Read.fieldTuple rfl hsourceComponent' rfl hinner'
                      ).loans_subset ℓ (by simp [Value.loans])
                  simpa [Value.loanSet] using hmemList
              exact (hfresh (hsourceLoans hmem)).elim
        · rcases List.set_lookup_cases hi hcomponentLookup' with
            ⟨hj'iEq, hcomponent'Eq⟩ | ⟨hj'i, hsourceComponent'⟩
          · subst j'
            subst component'
            rcases h.sharedLoanOriginsOrFresh.read hinner' with
              ⟨S, visS, β, value, hsource, hbranches⟩ | hfresh
            · have hpath := huniq
                (.fieldTuple rfl hsourceComponent rfl hinner)
                (.fieldTuple rfl hlookup rfl hsource)
              injection hpath with hhead
              injection hhead with hindex
              exact (hji hindex.symm).elim
            · have hmem :
                  ℓ ∈ (Value.tuple vs).loanSet :=
                by
                  have hmemList :=
                    (Read.fieldTuple rfl hsourceComponent rfl hinner
                      ).loans_subset ℓ (by simp [Value.loans])
                  simpa [Value.loanSet] using hmemList
              exact (hfresh (hsourceLoans hmem)).elim
          · exact huniq
              (.fieldTuple rfl hsourceComponent rfl hinner)
              (.fieldTuple rfl hsourceComponent' rfl hinner')
  · intro huniq sourceId targetId hedge
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k α₀ α'₀ α α' τ_p_0 τ'_p_0 τ_p τ'_p
          current current' hread hread'
      have hpath := huniq
        (.fieldTuple rfl hlookup rfl hread)
        (.fieldTuple rfl hlookup rfl hread')
      exact (List.cons.inj hpath).2
    cases hedge with
    | @mutLoan Q R vis α₀ α τ_p_0 τ_p current
        β₀ β τ_f τs houter hinner =>
        rcases houter.tuple_root_or_field with
          ⟨rfl, hroot⟩ | ⟨j, component, S,
            hcomponentLookup, rfl, houterInner⟩
        · simp at hroot
        · rcases List.set_lookup_cases hi hcomponentLookup with
            ⟨hjiEq, hcomponentEq⟩ | ⟨hji, hsourceComponent⟩
          · subst j
            subst component
            have hedgeInner :
                target.BorrowEdge sourceId targetId :=
              .mutLoan houterInner hinner
            cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
            | @mutLoan U V vis_s γ₀ γ σ_p_0 σ_p sourceCurrent
                δ₀ δ σ_f σs hsourceOuter hsourceInner =>
                exact .mutLoan
                  (.fieldTuple rfl hlookup rfl hsourceOuter)
                  hsourceInner
            | @mutBorrow U V γ₀ δ₀ γ δ σ_p_0 θ_p_0 σ_p θ_p
                sourceCurrent sourceInner hsourceOuter hsourceInner =>
                exact .mutBorrow
                  (.fieldTuple rfl hlookup rfl hsourceOuter)
                  hsourceInner
          · exact .mutLoan
              (.fieldTuple rfl hsourceComponent rfl houterInner)
              hinner
    | @mutBorrow Q R α₀ β₀ α β τ_p_0 τ'_p_0 τ_p τ'_p
        current inner houter hinner =>
        rcases houter.tuple_root_or_field with
          ⟨rfl, hroot⟩ | ⟨j, component, S,
            hcomponentLookup, rfl, houterInner⟩
        · simp at hroot
        · rcases List.set_lookup_cases hi hcomponentLookup with
            ⟨hjiEq, hcomponentEq⟩ | ⟨hji, hsourceComponent⟩
          · subst j
            subst component
            have hedgeInner :
                target.BorrowEdge sourceId targetId :=
              .mutBorrow houterInner hinner
            cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
            | @mutLoan U V vis_s γ₀ γ σ_p_0 σ_p sourceCurrent
                δ₀ δ σ_f σs hsourceOuter hsourceInner =>
                exact .mutLoan
                  (.fieldTuple rfl hlookup rfl hsourceOuter)
                  hsourceInner
            | @mutBorrow U V γ₀ δ₀ γ δ σ_p_0 θ_p_0 σ_p θ_p
                sourceCurrent sourceInner hsourceOuter hsourceInner =>
                exact .mutBorrow
                  (.fieldTuple rfl hlookup rfl hsourceOuter)
                  hsourceInner
          · exact .mutBorrow
              (.fieldTuple rfl hsourceComponent rfl houterInner)
              hinner

private theorem Read.adt_root_or_field
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {r : Value} {Q : PathElems}
    (hread : Read (.adt T n? cons αs τs vs ηs) Q r) :
    (Q = [] ∧ r = .adt T n? cons αs τs vs ηs) ∨
    ∃ i component R,
      vs[i]? = some component ∧
      Q = .field i :: R ∧ Read component R r := by
  cases Q with
  | nil =>
      exact Or.inl ⟨rfl, Read.det hread (.base rfl rfl)⟩
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ := Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild
      | ifThenElse => simp [Value.childAt] at hchild
      | field i =>
          exact Or.inr ⟨i, child, R, hchild, rfl, hinner⟩

private theorem Value.EndTransform.adt_subtypeBack {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {i : Nat}
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (hlookup : vs[i]? = some source)
    {Γ' : LftCtx} (hΓΓ' : BC.Ctx.Le Γ Γ') :
    BC.Subtype D Δ.toBC Γ' ∅
      (Value.adt T n? cons αs τs (vs.set i target) ηs).toBC
      (Value.adt T n? cons αs τs vs ηs).toBC := by
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  /- `toBC`'s folded-ADT case discards the fields, so the two conversions are equal;
     only its constructor case has anything to compare. -/
  cases cons with
  | false =>
      cases αs with
      | none => exact .refl (by simp only [Value.toBC])
      | some lfts => exact .refl (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
        (by simp) (fun k hk => ?_)
      by_cases hki : k = i
      · subst k
        simpa [List.getElem_map, List.getElem_set, hi, hget] using
          h.subtypeBack.mono hΓΓ'
      · exact .refl (by
          simp [List.getElem_map,
            List.getElem_set_ne (fun heq => hki heq.symm)])

private theorem Value.EndTransform.adt_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {i : Nat}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (hlookup : vs[i]? = some source)
    (htargetWf :
      (Value.adt T n? cons αs τs
        (vs.set i target) ηs).WellFormed D Δ Γ Α true) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      Value.SatBelowModeB Γ' U m (.adt T n? cons αs τs vs ηs) →
      SharedSubtypeVTB D Δ U Γ' m (.adt T n? cons αs τs vs ηs) τ →
      SharedSubtypeVTB D Δ U Γ' m (.adt T n? cons αs τs (vs.set i target) ηs) τ := by
  intro U Γ' m τ hm hΓΓ' hsat hview
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.adt T n? cons αs τs vs ηs) σ →
      CompatType D (.adt T n? cons αs τs (vs.set i target) ηs) σ := by
    intro σ hcompat
    have hback :
        BC.Subtype D Δ.toBC Γ ∅
          (Value.adt T n? cons αs τs (vs.set i target) ηs).toBC
          (Value.adt T n? cons αs τs vs ηs).toBC :=
      Value.EndTransform.adt_subtypeBack h hlookup (BC.Ctx.Le.refl _)
    exact BC.Compat.trans (hback.toCompatRec hD htargetWf.toBC htargetWf.toBC_closed) hcompat
  have hfields : ∀ {Γ'' : LftCtx} {m'' : BC.ExtSubtypeMode} {τf : List BC.Value}
      {U'' : List (Option Lifetime)}
      (hlen : vs.length = τf.length), m''.IsShared → BC.Ctx.Le Γ Γ'' →
      Value.SatBelowModeB Γ'' U'' m'' (.adt T n? cons αs τs vs ηs) →
      (∀ k (hk : k < vs.length) (hk' : k < τf.length),
        SharedSubtypeVTB D Δ U'' Γ'' m'' vs[k] τf[k]) →
      ∀ k (hk : k < (vs.set i target).length) (hk' : k < τf.length),
        SharedSubtypeVTB D Δ U'' Γ'' m'' (vs.set i target)[k] τf[k] := by
    intro Γ'' m'' τf U'' hlen hm'' hΓΓ'' hsat'' hcomponents j hj hj'
    have hjSource : j < vs.length := by simpa using hj
    by_cases hji : j = i
    · subst j
      have hcomponent := hcomponents i hi hj'
      rw [hget] at hcomponent
      simpa [List.getElem_set, hi] using
        h.sharedView hm'' hΓΓ''
          (hsat''.sub (fun _ => hget ▸ Value.sharedHiddenConstraints_adt_subset i hi))
          hcomponent
    · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
        hcomponents j hjSource hj'
  generalize hsrc : Value.adt T n? cons αs τs vs ηs = w at hview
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
  | adt hsource hτv hd hα hlenτ hcompat hn hηs hηρ hfield hlen hcomponents =>
      subst hsource
      injection hsrc with e1 e2 e3 e4 e5 e6 e7
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7
      exact .adt rfl hτv hd hα hlenτ hcompat hn hηs
        hηρ hfield (by simpa using hlen)
        (hfields hlen hm hΓΓ' hsat hcomponents)
  | adtView hsource hτv hmρ hd hα hlenτ hcompat hn hfield hlen hcomponents =>
      subst hsource
      injection hsrc with e1 e2 e3 e4 e5 e6 e7
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7
      exact .adtView rfl hτv hmρ hd hα hlenτ hcompat hn hfield (by simpa using hlen)
        (hfields hlen hm hΓΓ' hsat hcomponents)
  | cons hsource hτv hlenτ hcompat hlen hcomponents =>
      subst hsource
      injection hsrc with e1 e2 e3 e4 e5 e6 e7
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7
      exact .cons rfl hτv hlenτ hcompat (by simpa using hlen)
        (fun k hk => hfields hlen hm hΓΓ' hsat (fun k hk _ => hcomponents k hk) k hk
          (by simpa [← hlen] using hk))
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv
  | deadMutBorrowExists hv | shrBorrow hv | deadShrBorrow hv | mutLoan hv | mutLoanExists hv
  | virtualMutLoan hv | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv
  | fakeMutLoanExists hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | resBorrow hv | resBorrowExists hv | cyclicResBorrow hv | cyclicResBorrowExists hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv
  | cyclicResLoan hv | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv
  | box hv | tuple hv | fnPtr hv | botBot hv | botEnter hv | shrLoanLeft hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ghost hv =>
      subst hv
      cases hsrc

theorem Value.EndTransform.adt {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {i : Nat}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (hlookup : vs[i]? = some source)
    (hsourceLoans : (Value.adt T n? cons αs τs vs ηs).loanSet ⊆ Λ)
    (hsourceWf :
      (Value.adt T n? cons αs τs vs ηs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.adt T n? cons αs τs
        (vs.set i target) ηs).WellFormed D Δ Γ Α true) :
    Value.EndTransform D Δ Γ Α Λ
      (.adt T n? cons αs τs vs ηs)
      (.adt T n? cons αs τs (vs.set i target) ηs) := by
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have htargetLookup :
      (vs.set i target)[i]? = some target := by
    simp [hi]
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack :=
      Value.EndTransform.adt_subtypeBack h hlookup (BC.Ctx.Le.refl Γ)
    hiddenGrows := Value.HiddenGrows.adt (Value.HiddenGrows.tuple_set hlookup h.hiddenGrows)
    sharedView := h.adt_sharedView hD hlookup htargetWf
    shcRev := h.shcRev.adtSet hlookup
    placeEval := ?_
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    cyclicLinks := cyclicLinksR_fields
      (by
        intro e u hc
        cases e with
        | field j => exact ⟨j, rfl, hc⟩
        | _ => simp [Value.childAt] at hc)
      (by
        intro e u hc
        cases e with
        | field j => exact ⟨j, rfl, hc⟩
        | _ => simp [Value.childAt] at hc)
      (fun _ _ => rfl) (fun _ _ => rfl) trivial trivial (by simp)
      (fun j hj => by
        by_cases hji : j = i
        · subst j
          simpa [List.getElem_set, hi, hget] using h.cyclicLinks
        · exact (by
            simp only [List.getElem_set_ne (fun heq => hji heq.symm)]
            exact Value.CyclicLinksR.refl (fun _ => .refl)))
    sharedLoanUnique := ?_
    reservedRecords := by
      apply Values.reservedRecords_relR (by simp) _ 0
      intro j hj
      by_cases hji : j = i
      · subst j
        simpa only [List.getElem_set_self (by simpa using hi), hget] using h.reservedRecords
      · rw [List.getElem_set_ne (fun he => hji he.symm)]
        exact Value.ReservedRecordsR.refl (fun _ => .refl) _
    segLive := Value.SegLive.adtSet hlookup h.segLive
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.adt T n? cons αs τs (vs.set i target) ηs, π,
          .base hP rfl,
          fun _ => ⟨⟨Α, htargetWf⟩,
            fun hm hview =>
              h.adt_sharedView hD hlookup htargetWf hm
                (BC.Ctx.Le.refl Γ) hview⟩⟩
    | @fieldAdt _ _ _ component _ _ _ _ _ _ values _ j _ Q _
        hroot hcomponentLookup hP hinner =>
        injection hroot with e1 e2 e3 e4 e5 e6 e7
        subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7
        subst P
        by_cases hji : j = i
        · subst j
          have hcomponent :
              component = source :=
            Option.some.inj (hcomponentLookup.symm.trans hlookup)
          subst component
          obtain ⟨out', π', hinner', hpres⟩ :=
            h.placeEval hinner hcap
          exact ⟨out', π',
            .fieldAdt rfl htargetLookup rfl hinner', hpres⟩
        · obtain ⟨hj, hcomponent⟩ :=
            List.getElem?_eq_some_iff.mp hcomponentLookup
          have htargetComponent :
              (vs.set i target)[j]? = some component := by
            apply List.getElem?_eq_some_iff.mpr
            refine ⟨by simpa using hj, ?_⟩
            simpa [List.getElem_set_ne
              (fun heq => hji heq.symm)] using hcomponent
          exact ⟨out, π_out,
            .fieldAdt rfl htargetComponent rfl hinner,
            fun hwf => ⟨⟨_, hwf⟩, fun _ _ hview => hview⟩⟩
    | fieldTuple hroot hcomponentLookup hP hinner =>
        simp only [reduceCtorEq] at *
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | cyclicMutLoan hv hborrow hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
  · constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    rcases hread.adt_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · by_cases hji : j = i
      · subst j
        have hcomponent :
            component = source :=
          Option.some.inj (hcomponentLookup.symm.trans hlookup)
        subst component
        obtain ⟨R', vis', β, τs', htarget, hbranches, hle, hsub⟩ :=
          h.mutLoanTargets.read hinner
        exact ⟨.field i :: R', vis', β, τs',
          .fieldAdt rfl htargetLookup rfl htarget,
          by simpa using hbranches, hle, hsub⟩
      · have htargetComponent :
            (vs.set i target)[j]? = some component := by
          obtain ⟨hj, hgetComponent⟩ :=
            List.getElem?_eq_some_iff.mp hcomponentLookup
          exact List.getElem?_eq_some_iff.mpr ⟨by simpa using hj, by
            simpa [List.getElem_set_ne
              (fun heq => hji heq.symm)] using hgetComponent⟩
        exact ⟨.field j :: R, vis, α, τs,
          .fieldAdt rfl htargetComponent rfl hinner,
          rfl, .refl rfl, ∅, BC.ExtSubtype.refl_ext _⟩
  · constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    rcases hread.adt_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · rcases List.set_lookup_cases hi hcomponentLookup with
        ⟨hjiEq, hcomponentEq⟩ | ⟨hji, hsourceComponent⟩
      · subst j
        subst component
        obtain ⟨R₀, vis₀, β, τs₀, hsource, hbranches, hle, hsub⟩ :=
          h.mutLoanOrigins.read hinner
        exact ⟨.field i :: R₀, vis₀, β, τs₀,
          .fieldAdt rfl hlookup rfl hsource,
          by simpa using hbranches, hle, hsub⟩
      · exact ⟨.field j :: R, vis, α, τs,
          .fieldAdt rfl hsourceComponent rfl hinner,
          rfl, .refl rfl, ∅, BC.ExtSubtype.refl_ext _⟩
  · constructor
    intro Q ℓ α₀ α τ_p_0 τ_p current hread
    rcases hread.adt_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · by_cases hji : j = i
      · subst j
        have hcomponent :
            component = source :=
          Option.some.inj (hcomponentLookup.symm.trans hlookup)
        subst component
        obtain ⟨R', β, τ'_p, current', htarget,
            htrace, hle, hpromise⟩ :=
          h.mutBorrowTargets.read hinner
        exact ⟨.field i :: R', β, τ'_p, current',
          .fieldAdt rfl htargetLookup rfl htarget,
          by simpa using htrace, hle, hpromise⟩
      · have htargetComponent :
            (vs.set i target)[j]? = some component := by
          obtain ⟨hj, hgetComponent⟩ :=
            List.getElem?_eq_some_iff.mp hcomponentLookup
          exact List.getElem?_eq_some_iff.mpr ⟨by simpa using hj, by
            simpa [List.getElem_set_ne
              (fun heq => hji heq.symm)] using hgetComponent⟩
        exact ⟨.field j :: R, α, τ_p, current,
          .fieldAdt rfl htargetComponent rfl hinner,
          rfl, .refl rfl, BC.ExtSubtype.refl_ext _⟩
  · constructor
    intro Q ℓ α₀ α τ_p_0 τ_p current hread
    rcases hread.adt_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · rcases List.set_lookup_cases hi hcomponentLookup with
        ⟨hjiEq, hcomponentEq⟩ | ⟨hji, hsourceComponent⟩
      · subst j
        subst component
        obtain ⟨R₀, β₀, β, σ_p, sourceCurrent,
          hsource, htrace⟩ :=
          h.mutBorrowOrigins.read hinner
        exact ⟨.field i :: R₀, β₀, β, σ_p, sourceCurrent,
          .fieldAdt rfl hlookup rfl hsource,
          by simpa using htrace⟩
      · exact ⟨.field j :: R, α₀, α, τ_p, current,
          .fieldAdt rfl hsourceComponent rfl hinner, rfl⟩
  · constructor
    intro Q visR ℓ α inner hread husable
    rcases hread.adt_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · by_cases hji : j = i
      · subst j
        have hcomponent :
            component = source :=
          Option.some.inj (hcomponentLookup.symm.trans hlookup)
        subst component
        obtain ⟨R', visT, β, inner', htarget, hbranches,
            hle, hview, hplace⟩ :=
          h.sharedLoanTargets.read hinner husable
        exact ⟨.field i :: R', visT, β, inner',
          .fieldAdt rfl htargetLookup rfl htarget,
          by simpa using hbranches, hle, hview, hplace⟩
      · have htargetComponent :
            (vs.set i target)[j]? = some component := by
          obtain ⟨hj, hgetComponent⟩ :=
            List.getElem?_eq_some_iff.mp hcomponentLookup
          exact List.getElem?_eq_some_iff.mpr ⟨by simpa using hj, by
            simpa [List.getElem_set_ne
              (fun heq => hji heq.symm)] using hgetComponent⟩
        exact ⟨.field j :: R, visR, α, inner,
          .fieldAdt rfl htargetComponent rfl hinner,
          rfl, .refl rfl, Value.LoanViewTransport.refl _,
          fun hpe hcap => ⟨_, _, hpe,
            fun hwf => ⟨⟨_, hwf⟩, fun _ _ hview => hview⟩⟩⟩
  · constructor
    intro Q visR ℓ α inner hread
    rcases hread.adt_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · rcases List.set_lookup_cases hi hcomponentLookup with
        ⟨hjiEq, hcomponentEq⟩ | ⟨hji, hsourceComponent⟩
      · subst j
        subst component
        rcases h.sharedLoanOriginsOrFresh.read hinner with
          ⟨R₀, vis₀, β, sourceInner, hsource, hbranches⟩ | hfresh
        · exact Or.inl ⟨.field i :: R₀, vis₀, β, sourceInner,
            .fieldAdt rfl hlookup rfl hsource,
            by simpa using hbranches⟩
        · exact Or.inr hfresh
      · exact Or.inl ⟨.field j :: R, visR, α, inner,
          .fieldAdt rfl hsourceComponent rfl hinner, rfl⟩
  · constructor
    intro Q ℓ α₀ τ₀ α τ hread
    rcases hread.adt_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · rcases List.set_lookup_cases hi hcomponentLookup with
        ⟨hjiEq, hcomponentEq⟩ | ⟨hji, hsourceComponent⟩
      · subst j
        subst component
        obtain ⟨R₀, β, σ, hsource, hbranches, hle, hsub⟩ :=
          h.sharedBorrowOrigins.read hinner
        exact ⟨.field i :: R₀, β, σ,
          .fieldAdt rfl hlookup rfl hsource,
          by simpa using hbranches, hle, hsub⟩
      · exact ⟨.field j :: R, α, τ,
          .fieldAdt rfl hsourceComponent rfl hinner,
          rfl, .refl rfl, .refl⟩
  · intro huniq Q Q' visR visR' ℓ α α' inner inner' hread hread'
    have hsourceUnique : source.SharedLoanUnique := by
      intro R R' visS visS' k β β' value value' hsource hsource'
      have hpath := huniq
        (.fieldAdt rfl hlookup rfl hsource)
        (.fieldAdt rfl hlookup rfl hsource')
      exact (List.cons.inj hpath).2
    have htargetUnique : target.SharedLoanUnique :=
      h.sharedLoanUnique hsourceUnique
    rcases hread.adt_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · rcases hread'.adt_root_or_field with
        ⟨rfl, hroot'⟩ | ⟨j', component', R',
          hcomponentLookup', rfl, hinner'⟩
      · simp at hroot'
      · rcases List.set_lookup_cases hi hcomponentLookup with
          ⟨hjiEq, hcomponentEq⟩ | ⟨hji, hsourceComponent⟩
        · subst j
          subst component
          rcases List.set_lookup_cases hi hcomponentLookup' with
            ⟨hj'iEq, hcomponent'Eq⟩ | ⟨hj'i, hsourceComponent'⟩
          · rw [hj'iEq]
            subst component'
            exact congrArg (fun S => PathElem.field i :: S)
              (htargetUnique hinner hinner')
          · rcases h.sharedLoanOriginsOrFresh.read hinner with
              ⟨S, visS, β, value, hsource, hbranches⟩ | hfresh
            · have hpath := huniq
                (.fieldAdt rfl hlookup rfl hsource)
                (.fieldAdt rfl hsourceComponent' rfl hinner')
              injection hpath with hhead
              injection hhead with hindex
              exact (hj'i hindex).elim
            · have hmem :
                  ℓ ∈ (Value.adt T n? cons αs τs vs ηs).loanSet :=
                by
                  have hreadRoot :
                      Read (Value.adt T n? cons αs τs vs ηs)
                        _ _ :=
                    Read.fieldAdt rfl hsourceComponent' rfl hinner'
                  have hmemList :=
                    hreadRoot.loans_subset ℓ (by simp [Value.loans])
                  simpa [Value.loanSet] using hmemList
              exact (hfresh (hsourceLoans hmem)).elim
        · rcases List.set_lookup_cases hi hcomponentLookup' with
            ⟨hj'iEq, hcomponent'Eq⟩ | ⟨hj'i, hsourceComponent'⟩
          · subst j'
            subst component'
            rcases h.sharedLoanOriginsOrFresh.read hinner' with
              ⟨S, visS, β, value, hsource, hbranches⟩ | hfresh
            · have hpath := huniq
                (.fieldAdt rfl hsourceComponent rfl hinner)
                (.fieldAdt rfl hlookup rfl hsource)
              injection hpath with hhead
              injection hhead with hindex
              exact (hji hindex.symm).elim
            · have hmem :
                  ℓ ∈ (Value.adt T n? cons αs τs vs ηs).loanSet :=
                by
                  have hreadRoot :
                      Read (Value.adt T n? cons αs τs vs ηs)
                        _ _ :=
                    Read.fieldAdt rfl hsourceComponent rfl hinner
                  have hmemList :=
                    hreadRoot.loans_subset ℓ (by simp [Value.loans])
                  simpa [Value.loanSet] using hmemList
              exact (hfresh (hsourceLoans hmem)).elim
          · exact huniq
              (.fieldAdt rfl hsourceComponent rfl hinner)
              (.fieldAdt rfl hsourceComponent' rfl hinner')
  · intro huniq sourceId targetId hedge
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k α₀ α'₀ α α' τ_p_0 τ'_p_0 τ_p τ'_p
          current current' hread hread'
      have hpath := huniq
        (.fieldAdt rfl hlookup rfl hread)
        (.fieldAdt rfl hlookup rfl hread')
      exact (List.cons.inj hpath).2
    cases hedge with
    | @mutLoan Q R vis α₀ α τ_p_0 τ_p current
        β₀ β τ_f τs houter hinner =>
        rcases houter.adt_root_or_field with
          ⟨rfl, hroot⟩ | ⟨j, component, S,
            hcomponentLookup, rfl, houterInner⟩
        · simp at hroot
        · rcases List.set_lookup_cases hi hcomponentLookup with
            ⟨hjiEq, hcomponentEq⟩ | ⟨hji, hsourceComponent⟩
          · subst j
            subst component
            have hedgeInner :
                target.BorrowEdge sourceId targetId :=
              .mutLoan houterInner hinner
            cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
            | @mutLoan U V vis_s γ₀ γ σ_p_0 σ_p sourceCurrent
                δ₀ δ σ_f σs hsourceOuter hsourceInner =>
                exact .mutLoan
                  (.fieldAdt rfl hlookup rfl hsourceOuter)
                  hsourceInner
            | @mutBorrow U V γ₀ δ₀ γ δ σ_p_0 θ_p_0 σ_p θ_p
                sourceCurrent sourceInner hsourceOuter hsourceInner =>
                exact .mutBorrow
                  (.fieldAdt rfl hlookup rfl hsourceOuter)
                  hsourceInner
          · exact .mutLoan
              (.fieldAdt rfl hsourceComponent rfl houterInner)
              hinner
    | @mutBorrow Q R α₀ β₀ α β τ_p_0 τ'_p_0 τ_p τ'_p
        current inner houter hinner =>
        rcases houter.adt_root_or_field with
          ⟨rfl, hroot⟩ | ⟨j, component, S,
            hcomponentLookup, rfl, houterInner⟩
        · simp at hroot
        · rcases List.set_lookup_cases hi hcomponentLookup with
            ⟨hjiEq, hcomponentEq⟩ | ⟨hji, hsourceComponent⟩
          · subst j
            subst component
            have hedgeInner :
                target.BorrowEdge sourceId targetId :=
              .mutBorrow houterInner hinner
            cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
            | @mutLoan U V vis_s γ₀ γ σ_p_0 σ_p sourceCurrent
                δ₀ δ σ_f σs hsourceOuter hsourceInner =>
                exact .mutLoan
                  (.fieldAdt rfl hlookup rfl hsourceOuter)
                  hsourceInner
            | @mutBorrow U V γ₀ δ₀ γ δ σ_p_0 θ_p_0 σ_p θ_p
                sourceCurrent sourceInner hsourceOuter hsourceInner =>
                exact .mutBorrow
                  (.fieldAdt rfl hlookup rfl hsourceOuter)
                  hsourceInner
          · exact .mutBorrow
              (.fieldAdt rfl hsourceComponent rfl houterInner)
              hinner

end BorrowCheck.LLBCA

end
