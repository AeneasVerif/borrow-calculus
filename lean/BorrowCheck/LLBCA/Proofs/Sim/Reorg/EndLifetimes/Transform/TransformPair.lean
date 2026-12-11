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
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} {vs : List Value} {i : Nat}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (hlookup : vs[i]? = some source)
    (htargetWf : (Value.tuple (vs.set i target)).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.tuple vs) τ →
      SharedSubtypeVT D Δ Γ' (.tuple (vs.set i target)) τ := by
  intro Γ' τ hΓΓ' hview
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.tuple vs) σ →
      CompatType D (.tuple (vs.set i target)) σ := by
    intro σ hcompat
    have hback :
        BC.Subtype D Δ.toBC Γ' ∅
          (Value.tuple (vs.set i target)).toBC
          (Value.tuple vs).toBC := by
      simp only [Value.toBC]
      exact .tuple rfl rfl (by simp) (fun j hj => by
        by_cases hji : j = i
        · subst j
          simpa [List.getElem_map, List.getElem_set, hi, hget] using
            h.subtypeBack.mono hΓΓ'
        · exact .reflOld (by
            simp [List.getElem_map,
              List.getElem_set_ne (fun heq => hji heq.symm)]))
    exact BC.Compat.trans (hback.toCompatRec hD htargetWf.toBC htargetWf.toBC_closed) hcompat
  cases hview with
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (h.tuple_sharedView hD hlookup htargetWf hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl
        (h.tuple_sharedView hD hlookup htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv => cases hv
  | var hv hτ hcontains => cases hv
  | tuple hsource hτ hlen hcomponents =>
      injection hsource with hvalues
      subst hvalues
      exact .tuple rfl hτ (by simpa) (fun j hj => by
        have hjSource : j < vs.length := by simpa using hj
        by_cases hji : j = i
        · subst j
          have hcomponent := hcomponents i hi
          rw [hget] at hcomponent
          simpa [List.getElem_set, hi] using
            h.sharedView hΓΓ' hcomponent
        · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
            hcomponents j hjSource)
  | bot hτ hc => exact .bot hτ (hcompatTarget hc)
  | mutBorrowDeadRight hτ hdeadR hc => exact .mutBorrowDeadRight hτ hdeadR (hcompatTarget hc)
  | shrBorrowDeadRight hτ hdeadR hc => exact .shrBorrowDeadRight hτ hdeadR (hcompatTarget hc)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.tuple_sharedView hD hlookup htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.tuple_sharedView hD hlookup htargetWf hΓΓ' hinner)
  | lit hv hτ => cases hv
  | mutBorrow hv hτ hle hp hinner => cases hv
  | deadMutBorrow hv hτ hle hp hc => cases hv
  | shrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrow hv hτ hle hshared => cases hv
  | adt hv hτ hshared => cases hv
  | cons hv hτ hshared hlen hfields => cases hv
  | mutLoan hv hle hmem hshared => cases hv
  | virtualMutLoan hv hle hmem hshared => cases hv
  | fakeMutLoan hv hτ hle hinner => cases hv
  | virtualMutLoanSkip hv hinner => cases hv
  | fakeMutLoanSkip hv hinner => cases hv
  | shrLoan hv hτ hinner => cases hv
  | box hv hτ hinner => cases hv
  | botBot hv hτ hc => cases hv
  | botEnter hv hinner => cases hv
  | deadMutBorrowEnter hv hinner => cases hv
  | deadShrBorrowEnter hv hinner => cases hv
  | cyclicMutBorrow hv hτ hle hp hc => cases hv
  | pinnedMutBorrow hv => cases hv
  | folded hv => cases hv
  | cyclicMutLoan hv hmem hshared => cases hv
  | shrLoanLeft hv hinner => cases hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | variants hv | consVariants hv | variantsAdt hv | variantsCons hv => cases hv
termination_by Γ' τ _ _ => sizeOf τ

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
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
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
    hiddenLive := Values.hiddenLive_set hlookup h.hiddenLive
    subtypeBack := by
      simp only [Value.toBC]
      exact .tuple rfl rfl (by simp) (fun j hj => by
        by_cases hji : j = i
        · subst j
          simpa [List.getElem_set, hi, hget] using h.subtypeBack
        · exact .reflOld (by
            simp [List.getElem_set_ne (fun heq => hji heq.symm)]))
    sharedView := h.tuple_sharedView hD hlookup htargetWf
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
    pinnedMutBorrowTargets := Value.PinnedMutBorrowTargets.ofChildren
      (by intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true])
      (fun e c hc => by
        cases e with
        | field j =>
            simp only [Value.childAt] at hc ⊢
            by_cases hji : j = i
            · subst j
              rw [hlookup] at hc
              cases hc
              exact ⟨target, by simp [hi], h.pinnedMutBorrowTargets⟩
            · exact ⟨c, by rw [List.getElem?_set_ne (Ne.symm hji)]; exact hc,
                Value.PinnedMutBorrowTargets.refl⟩
        | var | deref | loan | ifThenElse | cycle | bot => simp [Value.childAt] at hc)
    pinnedMutBorrowOrigins := Value.PinnedMutBorrowOrigins.ofChildren
      (by intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true])
      (fun e c' hc' => by
        cases e with
        | field j =>
            simp only [Value.childAt] at hc' ⊢
            rcases List.set_lookup_cases hi hc' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
            · exact ⟨source, hlookup, h.pinnedMutBorrowOrigins⟩
            · exact ⟨c', hs, Value.PinnedMutBorrowOrigins.self⟩
        | var | deref | loan | ifThenElse | cycle | bot => simp [Value.childAt] at hc')
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.tuple (vs.set i target), π, .base hP rfl,
          fun _ hHL => ⟨⟨Α, htargetWf⟩, Values.hiddenLive_set hlookup h.hiddenLive hHL,
            fun hview =>
              h.tuple_sharedView hD hlookup htargetWf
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
            Value.PlaceKept.refl _⟩
    | fieldAdt hroot hcomponentLookup hP hinner =>
        simp only [reduceCtorEq] at *
    | fieldVariants hroot hcomponentLookup hP hinner =>
        simp only [reduceCtorEq] at *
    | derefBox hv hP hinner => cases hv
    | derefPinnedMutBorrow hv => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | cyclicMutLoan hv hborrow hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | enterDeadMutBorrow hv hinner => cases hv
    | enterDeadShrBorrow hv hinner => cases hv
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
          rfl, .refl, ∅, .refl⟩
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
          rfl, .refl, ∅, .refl⟩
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
          rfl, .refl, .refl⟩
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
          rfl, .refl, fun hview => hview,
          fun hpe hcap => ⟨_, _, hpe,
            Value.PlaceKept.refl _⟩⟩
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
          rfl, .refl, .refl⟩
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
    {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {r : Value} {Q : PathElems}
    (hread : Read (.adt T n? cons αs τs vs ηs ζ φ) Q r) :
    (Q = [] ∧ r = .adt T n? cons αs τs vs ηs ζ φ) ∨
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
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {i : Nat}
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (hlookup : vs[i]? = some source)
    {Γ' : BC.LftCtx} (hΓΓ' : BC.Ctx.Le Γ Γ') :
    BC.Subtype D Δ.toBC Γ' ∅
      (Value.adt T n? cons αs τs (vs.set i target) ηs ζ φ).toBC
      (Value.adt T n? cons αs τs vs ηs ζ φ).toBC := by
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  /- `toBC`'s folded-ADT case discards the fields, so the two conversions are equal;
     only its constructor case has anything to compare. -/
  cases cons with
  | false =>
      cases αs with
      | none => exact .reflOld (by simp only [Value.toBC])
      | some hdr =>
          obtain ⟨lfts, θ₀⟩ := hdr
          exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      refine .cons rfl rfl rfl (fun _ _ => .refl)
        (by simp) (fun k hk => ?_)
      by_cases hki : k = i
      · subst k
        simpa [List.getElem_map, List.getElem_set, hi, hget] using
          h.subtypeBack.mono hΓΓ'
      · exact .reflOld (by
          simp [List.getElem_map,
            List.getElem_set_ne (fun heq => hki heq.symm)])

private theorem Value.EndTransform.adt_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {i : Nat}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (hlookup : vs[i]? = some source)
    (htargetWf :
      (Value.adt T n? cons αs τs
        (vs.set i target) ηs ζ φ).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.adt T n? cons αs τs vs ηs ζ φ) τ →
      SharedSubtypeVT D Δ Γ' (.adt T n? cons αs τs (vs.set i target) ηs ζ φ) τ := by
  intro Γ' τ hΓΓ' hview
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.adt T n? cons αs τs vs ηs ζ φ) σ →
      CompatType D (.adt T n? cons αs τs (vs.set i target) ηs ζ φ) σ := by
    intro σ hcompat
    have hback :
        BC.Subtype D Δ.toBC Γ' ∅
          (Value.adt T n? cons αs τs (vs.set i target) ηs ζ φ).toBC
          (Value.adt T n? cons αs τs vs ηs ζ φ).toBC :=
      Value.EndTransform.adt_subtypeBack h hlookup hΓΓ'
    exact BC.Compat.trans (hback.toCompatRec hD htargetWf.toBC htargetWf.toBC_closed) hcompat
  cases hview with
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (h.adt_sharedView hD hlookup htargetWf hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl
        (h.adt_sharedView hD hlookup htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv => cases hv
  | var hv hτ hcontains => cases hv
  | adt hsource hτv hd hα hlenτ hcompat hm hη hfield hlen hcomponents =>
      injection hsource with e1 e2 e3 e4 e5 e6 e7 e8 e9
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
      /- `SharedSubtype-Adt` constrains the field values, so the replaced
         field has to be transported like the `SharedSubtype-Cons` case below. -/
      refine .adt rfl hτv hd hα hlenτ hcompat hm hη hfield (by simpa using hlen)
        (fun j hj => ?_)
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi)
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource)
  | cons hsource hτv hlenτ hcompat hlen hcomponents =>
      injection hsource with e1 e2 e3 e4 e5 e6 e7 e8 e9
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
      refine .cons rfl hτv hlenτ hcompat (by simpa using hlen) (fun j hj => ?_)
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi)
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource)
  | consVariants hsource hτv hd hlenτ hcompat hV' hlk hlen hcomponents hσ hlenm hcm =>
      injection hsource with e1 e2 e3 e4 e5 e6 e7 e8 e9
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
      refine .consVariants rfl hτv hd hlenτ hcompat hV' hlk (by simpa using hlen)
        (fun j hj => ?_) hσ hlenm hcm
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi)
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource)
  | bot hτ hc => exact .bot hτ (hcompatTarget hc)
  | mutBorrowDeadRight hτ hdeadR hc => exact .mutBorrowDeadRight hτ hdeadR (hcompatTarget hc)
  | shrBorrowDeadRight hτ hdeadR hc => exact .shrBorrowDeadRight hτ hdeadR (hcompatTarget hc)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.adt_sharedView hD hlookup htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.adt_sharedView hD hlookup htargetWf hΓΓ' hinner)
  | lit hv hτ => cases hv
  | mutBorrow hv hτ hle hp hinner => cases hv
  | deadMutBorrow hv hτ hle hp hc => cases hv
  | shrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrow hv hτ hle hshared => cases hv
  | tuple hv hτ hlen hcomponents => cases hv
  | mutLoan hv hle hmem hshared => cases hv
  | virtualMutLoan hv hle hmem hshared => cases hv
  | fakeMutLoan hv hτ hle hinner => cases hv
  | virtualMutLoanSkip hv hinner => cases hv
  | fakeMutLoanSkip hv hinner => cases hv
  | shrLoan hv hτ hinner => cases hv
  | box hv hτ hinner => cases hv
  | botBot hv hτ hc => cases hv
  | botEnter hv hinner => cases hv
  | deadMutBorrowEnter hv hinner => cases hv
  | deadShrBorrowEnter hv hinner => cases hv
  | cyclicMutBorrow hv hτ hle hp hc => cases hv
  | pinnedMutBorrow hv => cases hv
  | folded hv hne hs =>
      injection hv with e1 e2 e3 e4 e5 e6 e7 e8 e9
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
      exact .folded rfl hne hs
  | cyclicMutLoan hv hmem hshared => cases hv
  | shrLoanLeft hv hinner => cases hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | variants hv | variantsAdt hv | variantsCons hv => cases hv
termination_by Γ' τ _ _ => sizeOf τ

theorem Value.EndTransform.adt {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {i : Nat}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (hlookup : vs[i]? = some source)
    (hsourceLoans : (Value.adt T n? cons αs τs vs ηs ζ φ).loanSet ⊆ Λ)
    (hsourceWf :
      (Value.adt T n? cons αs τs vs ηs ζ φ).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.adt T n? cons αs τs
        (vs.set i target) ηs ζ φ).WellFormed D Δ Γ Α true) :
    Value.EndTransform D Δ Γ Α Λ
      (.adt T n? cons αs τs vs ηs ζ φ)
      (.adt T n? cons αs τs (vs.set i target) ηs ζ φ) := by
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
    hiddenLive := fun hl => List.forall_mem_append.mpr
      ⟨(List.forall_mem_append.mp hl).1,
        Values.hiddenLive_set hlookup h.hiddenLive (List.forall_mem_append.mp hl).2⟩
    subtypeBack :=
      Value.EndTransform.adt_subtypeBack h hlookup (BC.Ctx.Le.refl Γ)
    sharedView := h.adt_sharedView hD hlookup htargetWf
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
    pinnedMutBorrowTargets := Value.PinnedMutBorrowTargets.ofChildren
      (by intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true])
      (fun e c hc => by
        cases e with
        | field j =>
            simp only [Value.childAt] at hc ⊢
            by_cases hji : j = i
            · subst j
              rw [hlookup] at hc
              cases hc
              exact ⟨target, by simp [hi], h.pinnedMutBorrowTargets⟩
            · exact ⟨c, by rw [List.getElem?_set_ne (Ne.symm hji)]; exact hc,
                Value.PinnedMutBorrowTargets.refl⟩
        | var | deref | loan | ifThenElse | cycle | bot => simp [Value.childAt] at hc)
    pinnedMutBorrowOrigins := Value.PinnedMutBorrowOrigins.ofChildren
      (by intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true])
      (fun e c' hc' => by
        cases e with
        | field j =>
            simp only [Value.childAt] at hc' ⊢
            rcases List.set_lookup_cases hi hc' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
            · exact ⟨source, hlookup, h.pinnedMutBorrowOrigins⟩
            · exact ⟨c', hs, Value.PinnedMutBorrowOrigins.self⟩
        | var | deref | loan | ifThenElse | cycle | bot => simp [Value.childAt] at hc')
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.adt T n? cons αs τs (vs.set i target) (ηs : List BC.Lifetime) (ζ : Option BC.Lifetime) (φ : Bool), π,
          .base hP rfl,
          fun _ hHL => ⟨⟨Α, htargetWf⟩, List.forall_mem_append.mpr
              ⟨(List.forall_mem_append.mp hHL).1,
                Values.hiddenLive_set hlookup h.hiddenLive (List.forall_mem_append.mp hHL).2⟩,
            fun hview =>
              h.adt_sharedView hD hlookup htargetWf
                (BC.Ctx.Le.refl Γ) hview⟩⟩
    | @fieldAdt _ _ _ component _ _ _ _ _ _ values _ _ _ j _ Q _
        hroot hcomponentLookup hP hinner =>
        injection hroot with e1 e2 e3 e4 e5 e6
        subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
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
            Value.PlaceKept.refl _⟩
    | fieldVariants hroot => cases hroot
    | fieldTuple hroot hcomponentLookup hP hinner =>
        simp only [reduceCtorEq] at *
    | derefBox hv hP hinner => cases hv
    | derefPinnedMutBorrow hv => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | cyclicMutLoan hv hborrow hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | enterDeadMutBorrow hv hinner => cases hv
    | enterDeadShrBorrow hv hinner => cases hv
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
          rfl, .refl, ∅, .refl⟩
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
          rfl, .refl, ∅, .refl⟩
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
          rfl, .refl, .refl⟩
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
          rfl, .refl, fun hview => hview,
          fun hpe hcap => ⟨_, _, hpe,
            Value.PlaceKept.refl _⟩⟩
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
          rfl, .refl, .refl⟩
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
                  ℓ ∈ (Value.adt T n? cons αs τs vs ηs ζ φ).loanSet :=
                by
                  have hreadRoot :
                      Read (Value.adt T n? cons αs τs vs ηs ζ φ)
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
                  ℓ ∈ (Value.adt T n? cons αs τs vs ηs ζ φ).loanSet :=
                by
                  have hreadRoot :
                      Read (Value.adt T n? cons αs τs vs ηs ζ φ)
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

private theorem Read.variants_root_or_field
    {T : String} {n? : Nat} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    {vs : List Value} {r : Value} {Q : PathElems}
    (hread : Read (.variants T n? τs vs V) Q r) :
    (Q = [] ∧ r = .variants T n? τs vs V) ∨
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

private theorem Value.EndTransform.variants_subtypeBack {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    {T : String} {n? : Nat} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    {vs : List Value} {i : Nat}
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (hlookup : vs[i]? = some source)
    (hbc : ∃ x, (BC.Ty.variants T τs (V.set n? x)).WellFormed D Δ.toBC)
    {Γ' : BC.LftCtx} (hΓΓ' : BC.Ctx.Le Γ Γ') :
    BC.Subtype D Δ.toBC Γ' ∅
      (Value.variants T n? τs (vs.set i target) V).toBC
      (Value.variants T n? τs vs V).toBC := by
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  simp only [Value.toBC]
  obtain ⟨x, hbc⟩ := hbc
  refine BC.SubtypeM.variants_set_fields_of_set hbc (by simp) (fun k hk _ => ?_)
  by_cases hki : k = i
  · subst k
    simpa [List.getElem_map, List.getElem_set, hi, hget] using
      h.subtypeBack.mono hΓΓ'
  · exact .reflOld (by
      simp [List.getElem_map,
        List.getElem_set_ne (fun heq => hki heq.symm)])

private theorem Value.EndTransform.variants_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    {T : String} {n? : Nat} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    {vs : List Value} {i : Nat}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (hlookup : vs[i]? = some source)
    (htargetWf :
      (Value.variants T n? τs
        (vs.set i target) V).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.variants T n? τs vs V) τ →
      SharedSubtypeVT D Δ Γ' (.variants T n? τs (vs.set i target) V) τ := by
  intro Γ' τ hΓΓ' hview
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.variants T n? τs vs V) σ →
      CompatType D (.variants T n? τs (vs.set i target) V) σ := by
    intro σ hcompat
    have hback :
        BC.Subtype D Δ.toBC Γ' ∅
          (Value.variants T n? τs (vs.set i target) V).toBC
          (Value.variants T n? τs vs V).toBC :=
      Value.EndTransform.variants_subtypeBack h hlookup
        (by obtain ⟨T_d, -, -, hbcW, -⟩ := htargetWf.2.1; exact ⟨_, hbcW⟩) hΓΓ'
    exact BC.Compat.trans (hback.toCompatRec hD htargetWf.toBC htargetWf.toBC_closed) hcompat
  cases hview with
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (h.variants_sharedView hD hlookup htargetWf hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl
        (h.variants_sharedView hD hlookup htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv => cases hv
  | var hv hτ hcontains => cases hv
  | variants hsource hτv hd hlenτ hcompat hV' hlk hlen hcomponents hσ hlenm hcm =>
      injection hsource with e1 e2 e3 e4 e5
      subst e1; subst e2; subst e3; subst e4; subst e5
      refine .variants rfl hτv hd hlenτ hcompat hV' hlk (by simpa using hlen)
        (fun j hj => ?_) hσ hlenm hcm
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi)
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource)
  | variantsAdt hsource hτv hd hα hlenτ hcompat hm hex hσ hlen hcomponents =>
      injection hsource with e1 e2 e3 e4 e5
      subst e1; subst e2; subst e3; subst e4; subst e5
      refine .variantsAdt rfl hτv hd hα hlenτ hcompat hm hex hσ (by simpa using hlen)
        (fun j hj => ?_)
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi)
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource)
  | variantsCons hsource hτv hlenτ hcompat hlen hcomponents =>
      injection hsource with e1 e2 e3 e4 e5
      subst e1; subst e2; subst e3; subst e4; subst e5
      refine .variantsCons rfl hτv hlenτ hcompat (by simpa using hlen) (fun j hj => ?_)
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi)
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource)
  | bot hτ hc => exact .bot hτ (hcompatTarget hc)
  | mutBorrowDeadRight hτ hdeadR hc => exact .mutBorrowDeadRight hτ hdeadR (hcompatTarget hc)
  | shrBorrowDeadRight hτ hdeadR hc => exact .shrBorrowDeadRight hτ hdeadR (hcompatTarget hc)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.variants_sharedView hD hlookup htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.variants_sharedView hD hlookup htargetWf hΓΓ' hinner)
  | lit hv hτ => cases hv
  | mutBorrow hv hτ hle hp hinner => cases hv
  | deadMutBorrow hv hτ hle hp hc => cases hv
  | shrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrow hv hτ hle hshared => cases hv
  | tuple hv hτ hlen hcomponents => cases hv
  | mutLoan hv hle hmem hshared => cases hv
  | virtualMutLoan hv hle hmem hshared => cases hv
  | fakeMutLoan hv hτ hle hinner => cases hv
  | virtualMutLoanSkip hv hinner => cases hv
  | fakeMutLoanSkip hv hinner => cases hv
  | shrLoan hv hτ hinner => cases hv
  | box hv hτ hinner => cases hv
  | botBot hv hτ hc => cases hv
  | botEnter hv hinner => cases hv
  | deadMutBorrowEnter hv hinner => cases hv
  | deadShrBorrowEnter hv hinner => cases hv
  | cyclicMutBorrow hv hτ hle hp hc => cases hv
  | pinnedMutBorrow hv | folded hv => cases hv
  | cyclicMutLoan hv hmem hshared => cases hv
  | shrLoanLeft hv hinner => cases hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | adt hv | cons hv | consVariants hv => cases hv
termination_by Γ' τ _ _ => sizeOf τ

theorem Value.EndTransform.variants {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    {T : String} {n? : Nat} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    {vs : List Value} {i : Nat}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (hlookup : vs[i]? = some source)
    (hsourceLoans : (Value.variants T n? τs vs V).loanSet ⊆ Λ)
    (hsourceWf :
      (Value.variants T n? τs vs V).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.variants T n? τs
        (vs.set i target) V).WellFormed D Δ Γ Α true) :
    Value.EndTransform D Δ Γ Α Λ
      (.variants T n? τs vs V)
      (.variants T n? τs (vs.set i target) V) := by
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
    hiddenLive := Values.hiddenLive_set hlookup h.hiddenLive
    subtypeBack :=
      Value.EndTransform.variants_subtypeBack h hlookup
        (by obtain ⟨T_d, -, -, hbcW, -⟩ := hsourceWf.2.1; exact ⟨_, hbcW⟩) (BC.Ctx.Le.refl Γ)
    sharedView := h.variants_sharedView hD hlookup htargetWf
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
    pinnedMutBorrowTargets := Value.PinnedMutBorrowTargets.ofChildren
      (by intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true])
      (fun e c hc => by
        cases e with
        | field j =>
            simp only [Value.childAt] at hc ⊢
            by_cases hji : j = i
            · subst j
              rw [hlookup] at hc
              cases hc
              exact ⟨target, by simp [hi], h.pinnedMutBorrowTargets⟩
            · exact ⟨c, by rw [List.getElem?_set_ne (Ne.symm hji)]; exact hc,
                Value.PinnedMutBorrowTargets.refl⟩
        | var | deref | loan | ifThenElse | cycle | bot => simp [Value.childAt] at hc)
    pinnedMutBorrowOrigins := Value.PinnedMutBorrowOrigins.ofChildren
      (by intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true])
      (fun e c' hc' => by
        cases e with
        | field j =>
            simp only [Value.childAt] at hc' ⊢
            rcases List.set_lookup_cases hi hc' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
            · exact ⟨source, hlookup, h.pinnedMutBorrowOrigins⟩
            · exact ⟨c', hs, Value.PinnedMutBorrowOrigins.self⟩
        | var | deref | loan | ifThenElse | cycle | bot => simp [Value.childAt] at hc')
    borrowEdgeOrigin := ?_
  }
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
        | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.variants T n? τs (vs.set i target) V, π,
          .base hP rfl,
          fun _ hHL => ⟨⟨Α, htargetWf⟩, Values.hiddenLive_set hlookup h.hiddenLive hHL,
            fun hview =>
              h.variants_sharedView hD hlookup htargetWf
                (BC.Ctx.Le.refl Γ) hview⟩⟩
    | @fieldVariants _ _ _ component _ _ _ _ values _ j _ Q _
        hroot hcomponentLookup hP hinner =>
        injection hroot with e1 e2 e3 e4 e5
        subst e1; subst e2; subst e3; subst e4; subst e5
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
            .fieldVariants rfl htargetLookup rfl hinner', hpres⟩
        · obtain ⟨hj, hcomponent⟩ :=
            List.getElem?_eq_some_iff.mp hcomponentLookup
          have htargetComponent :
              (vs.set i target)[j]? = some component := by
            apply List.getElem?_eq_some_iff.mpr
            refine ⟨by simpa using hj, ?_⟩
            simpa [List.getElem_set_ne
              (fun heq => hji heq.symm)] using hcomponent
          exact ⟨out, π_out,
            .fieldVariants rfl htargetComponent rfl hinner,
            Value.PlaceKept.refl _⟩
    | fieldAdt hroot => cases hroot
    | fieldTuple hroot hcomponentLookup hP hinner =>
        simp only [reduceCtorEq] at *
    | derefBox hv hP hinner => cases hv
    | derefPinnedMutBorrow hv => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner => cases hv
    | derefShrBorrow hv hloan hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | cyclicMutLoan hv hborrow hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | enterDeadMutBorrow hv hinner => cases hv
    | enterDeadShrBorrow hv hinner => cases hv
  · constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    rcases hread.variants_root_or_field with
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
          .fieldVariants rfl htargetLookup rfl htarget,
          by simpa using hbranches, hle, hsub⟩
      · have htargetComponent :
            (vs.set i target)[j]? = some component := by
          obtain ⟨hj, hgetComponent⟩ :=
            List.getElem?_eq_some_iff.mp hcomponentLookup
          exact List.getElem?_eq_some_iff.mpr ⟨by simpa using hj, by
            simpa [List.getElem_set_ne
              (fun heq => hji heq.symm)] using hgetComponent⟩
        exact ⟨.field j :: R, vis, α, τs,
          .fieldVariants rfl htargetComponent rfl hinner,
          rfl, .refl, ∅, .refl⟩
  · constructor
    intro Q vis ℓ α₀ α τ_f τs hread
    rcases hread.variants_root_or_field with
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
          .fieldVariants rfl hlookup rfl hsource,
          by simpa using hbranches, hle, hsub⟩
      · exact ⟨.field j :: R, vis, α, τs,
          .fieldVariants rfl hsourceComponent rfl hinner,
          rfl, .refl, ∅, .refl⟩
  · constructor
    intro Q ℓ α₀ α τ_p_0 τ_p current hread
    rcases hread.variants_root_or_field with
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
          .fieldVariants rfl htargetLookup rfl htarget,
          by simpa using htrace, hle, hpromise⟩
      · have htargetComponent :
            (vs.set i target)[j]? = some component := by
          obtain ⟨hj, hgetComponent⟩ :=
            List.getElem?_eq_some_iff.mp hcomponentLookup
          exact List.getElem?_eq_some_iff.mpr ⟨by simpa using hj, by
            simpa [List.getElem_set_ne
              (fun heq => hji heq.symm)] using hgetComponent⟩
        exact ⟨.field j :: R, α, τ_p, current,
          .fieldVariants rfl htargetComponent rfl hinner,
          rfl, .refl, .refl⟩
  · constructor
    intro Q ℓ α₀ α τ_p_0 τ_p current hread
    rcases hread.variants_root_or_field with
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
          .fieldVariants rfl hlookup rfl hsource,
          by simpa using htrace⟩
      · exact ⟨.field j :: R, α₀, α, τ_p, current,
          .fieldVariants rfl hsourceComponent rfl hinner, rfl⟩
  · constructor
    intro Q visR ℓ α inner hread husable
    rcases hread.variants_root_or_field with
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
          .fieldVariants rfl htargetLookup rfl htarget,
          by simpa using hbranches, hle, hview, hplace⟩
      · have htargetComponent :
            (vs.set i target)[j]? = some component := by
          obtain ⟨hj, hgetComponent⟩ :=
            List.getElem?_eq_some_iff.mp hcomponentLookup
          exact List.getElem?_eq_some_iff.mpr ⟨by simpa using hj, by
            simpa [List.getElem_set_ne
              (fun heq => hji heq.symm)] using hgetComponent⟩
        exact ⟨.field j :: R, visR, α, inner,
          .fieldVariants rfl htargetComponent rfl hinner,
          rfl, .refl, fun hview => hview,
          fun hpe hcap => ⟨_, _, hpe,
            Value.PlaceKept.refl _⟩⟩
  · constructor
    intro Q visR ℓ α inner hread
    rcases hread.variants_root_or_field with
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
            .fieldVariants rfl hlookup rfl hsource,
            by simpa using hbranches⟩
        · exact Or.inr hfresh
      · exact Or.inl ⟨.field j :: R, visR, α, inner,
          .fieldVariants rfl hsourceComponent rfl hinner, rfl⟩
  · constructor
    intro Q ℓ α₀ τ₀ α τ hread
    rcases hread.variants_root_or_field with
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
          .fieldVariants rfl hlookup rfl hsource,
          by simpa using hbranches, hle, hsub⟩
      · exact ⟨.field j :: R, α, τ,
          .fieldVariants rfl hsourceComponent rfl hinner,
          rfl, .refl, .refl⟩
  · intro huniq Q Q' visR visR' ℓ α α' inner inner' hread hread'
    have hsourceUnique : source.SharedLoanUnique := by
      intro R R' visS visS' k β β' value value' hsource hsource'
      have hpath := huniq
        (.fieldVariants rfl hlookup rfl hsource)
        (.fieldVariants rfl hlookup rfl hsource')
      exact (List.cons.inj hpath).2
    have htargetUnique : target.SharedLoanUnique :=
      h.sharedLoanUnique hsourceUnique
    rcases hread.variants_root_or_field with
      ⟨rfl, hroot⟩ | ⟨j, component, R,
        hcomponentLookup, rfl, hinner⟩
    · simp at hroot
    · rcases hread'.variants_root_or_field with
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
                (.fieldVariants rfl hlookup rfl hsource)
                (.fieldVariants rfl hsourceComponent' rfl hinner')
              injection hpath with hhead
              injection hhead with hindex
              exact (hj'i hindex).elim
            · have hmem :
                  ℓ ∈ (Value.variants T n? τs vs V).loanSet :=
                by
                  have hreadRoot :
                      Read (Value.variants T n? τs vs V)
                        _ _ :=
                    Read.fieldVariants rfl hsourceComponent' rfl hinner'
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
                (.fieldVariants rfl hsourceComponent rfl hinner)
                (.fieldVariants rfl hlookup rfl hsource)
              injection hpath with hhead
              injection hhead with hindex
              exact (hji hindex.symm).elim
            · have hmem :
                  ℓ ∈ (Value.variants T n? τs vs V).loanSet :=
                by
                  have hreadRoot :
                      Read (Value.variants T n? τs vs V)
                        _ _ :=
                    Read.fieldVariants rfl hsourceComponent rfl hinner
                  have hmemList :=
                    hreadRoot.loans_subset ℓ (by simp [Value.loans])
                  simpa [Value.loanSet] using hmemList
              exact (hfresh (hsourceLoans hmem)).elim
          · exact huniq
              (.fieldVariants rfl hsourceComponent rfl hinner)
              (.fieldVariants rfl hsourceComponent' rfl hinner')
  · intro huniq sourceId targetId hedge
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k α₀ α'₀ α α' τ_p_0 τ'_p_0 τ_p τ'_p
          current current' hread hread'
      have hpath := huniq
        (.fieldVariants rfl hlookup rfl hread)
        (.fieldVariants rfl hlookup rfl hread')
      exact (List.cons.inj hpath).2
    cases hedge with
    | @mutLoan Q R vis α₀ α τ_p_0 τ_p current
        β₀ β τ_f τs houter hinner =>
        rcases houter.variants_root_or_field with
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
                  (.fieldVariants rfl hlookup rfl hsourceOuter)
                  hsourceInner
            | @mutBorrow U V γ₀ δ₀ γ δ σ_p_0 θ_p_0 σ_p θ_p
                sourceCurrent sourceInner hsourceOuter hsourceInner =>
                exact .mutBorrow
                  (.fieldVariants rfl hlookup rfl hsourceOuter)
                  hsourceInner
          · exact .mutLoan
              (.fieldVariants rfl hsourceComponent rfl houterInner)
              hinner
    | @mutBorrow Q R α₀ β₀ α β τ_p_0 τ'_p_0 τ_p τ'_p
        current inner houter hinner =>
        rcases houter.variants_root_or_field with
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
                  (.fieldVariants rfl hlookup rfl hsourceOuter)
                  hsourceInner
            | @mutBorrow U V γ₀ δ₀ γ δ σ_p_0 θ_p_0 σ_p θ_p
                sourceCurrent sourceInner hsourceOuter hsourceInner =>
                exact .mutBorrow
                  (.fieldVariants rfl hlookup rfl hsourceOuter)
                  hsourceInner
          · exact .mutBorrow
              (.fieldVariants rfl hsourceComponent rfl houterInner)
              hinner

end BorrowCheck.LLBCA

end
