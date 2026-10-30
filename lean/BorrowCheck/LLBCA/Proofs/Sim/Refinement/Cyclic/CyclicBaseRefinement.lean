module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicBasePairs
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePreserve

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem CyclicRepr.SpineVis.set {vs : List Value} {j : Nat} {old new : Value}
    (hj : vs[j]? = some old) (h : CyclicRepr.SpineVis old new) :
    ∀ i (h₁ : i < vs.length) (h₂ : i < (vs.set j new).length),
      CyclicRepr.SpineVis vs[i] (vs.set j new)[i] := by
  intro i h₁ h₂
  rw [List.getElem_set]
  by_cases hij : j = i
  · subst hij
    rw [if_pos rfl, (List.getElem?_eq_some_iff.mp hj).2]
    exact h
  · rw [if_neg hij]
    exact CyclicRepr.SpineVis.refl _

/-- Writing a value of the same spine visibility keeps spine visibility. -/
theorem CyclicRepr.SpineVis.of_write {source target old new : Value} {Pi : PathElems}
    (hr : Read source Pi old) (h : CyclicRepr.SpineVis old new)
    (hw : Write source Pi new target) : CyclicRepr.SpineVis source target := by
  induction hw with
  | ifThenElse hv hp hout hw ih =>
      subst_vars
      simp only [CyclicRepr.SpineVis]
  | base hp hout =>
      subst_vars
      have he := hr.det (.base rfl rfl)
      rw [← he]
      exact h
  | derefBox hv hp hout hw ih | derefMutBorrow hv hp hout hw ih
  | fakeMutLoan hv hp hout hw ih =>
      subst_vars
      simp only [CyclicRepr.SpineVis]
      exact ih (hr.after_child rfl) h
  | shrLoan hv hp hout hw ih =>
      subst_vars
      simp only [CyclicRepr.SpineVis, true_and]
      exact ih (hr.after_child rfl) h
  | resLoan hv hp hout hw ih =>
      subst_vars
      simp only [CyclicRepr.SpineVis]
      exact ih (hr.after_child rfl) h
  | var hv hp hout hw ih | bot hv hp hout hw ih | virtualMutLoan hv hp hout hw ih
  | cyclicMutBorrow hv hp hout hw ih
  | cyclicResLoan hv hp hout hw ih
  | activatedResLoan hv hp hout hw ih | activatedResBorrow hv hp hout hw ih
  | ghost hv hp hout hw ih =>
      subst_vars
      simp only [CyclicRepr.SpineVis]
  | fieldTuple hv hget hp hout hw ih =>
      subst_vars
      simp only [CyclicRepr.SpineVis]
      exact CyclicRepr.SpineVis.set hget
        (ih (hr.after_child (by simpa [Value.childAt] using hget)) h)
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs i Pi Q hv hget hp hout hw ih =>
      subst_vars
      cases cons with
      | false => simp only [CyclicRepr.SpineVis]
      | true =>
          simp only [CyclicRepr.SpineVis]
          exact CyclicRepr.SpineVis.set hget
            (ih (hr.after_child (by simpa [Value.childAt] using hget)) h)


theorem EnvWrite.refine_cyclicBase_raw
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hcf : BC.SourceConstructorRefines D Γ old new)
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) Ω') :
    RawRefine D Δ Γ Ω Ω' := by
  cases hw with
  | @base root target hlook hwrite he =>
      subst Ω'
      obtain ⟨binder, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf.bindingsWf _ hmem
      have hread : Read root π.projs (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix) := by
        cases hr with
        | base hlook' hread =>
            cases Option.some.inj (hlook.symm.trans hlook')
            exact hread
      have hrepr : CyclicRepr D Δ Γ root target :=
        hwrite.refine_cyclicBase_repr hread
          (hcf.subtypeRec hwf.declsWf (hroot.read_at hread hwf.declsWf).2.2.2.2.2.2.1)
      have htarget := hwrite.refine_cyclicBase_wellFormed hwf.declsWf hread hcf hroot
      exact .eqModComp (EnvEqModComp.update
        (fun p hp => (hwf.bindingsWf p hp).weak hwf.declsWf) hlook
        (hrepr.toRaw hwf.declsWf (hroot.weak hwf.declsWf) htarget))

theorem EnvWrite.refine_cyclicBase_images
    {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hclosed : Ω.ClosedCycles)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) Ω') :
    Env.BindingImages Ω Ω' := by
  obtain ⟨π_l, vis, β_l, f_l, ts_l, current, hloan, hprefix⟩ := hclosed.2 hr
  obtain ⟨S, hS⟩ := hprefix.2
  have hpath : π = ⟨π_l.pos, π_l.projs ++ (PathElem.loan :: S)⟩ := by
    have hpos : π_l.pos = π.pos := hprefix.1
    have hprojs : π_l.projs ++ [PathElem.loan] ++ S = π.projs := hS
    simp only [List.append_assoc, List.singleton_append] at hprojs
    cases π with
    | mk i P =>
        cases π_l with
        | mk j Q =>
            change j = i at hpos
            change Q ++ PathElem.loan :: S = P at hprojs
            subst i; subst P
            rfl
  rw [hpath] at hr hw
  cases hw with
  | @base root target hlook hwrite he =>
      subst Ω'
      obtain ⟨binder, hmem⟩ := Env.mem_bindings_of_lookup hlook
      obtain ⟨rootBinder, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
      obtain ⟨b, v⟩ := rootBinder
      simp only at heq
      subst v
      obtain ⟨oldLoan, newLoan, hreadLoan, hwriteLoan, hwriteRoot⟩ := hwrite.split
      have hloanRead : Read root π_l.projs (.cyclicResLoan vis ℓ Α_c b₀ β_l f_l ts_l current) := by
        cases hloan with
        | base hlook' hl =>
            cases Option.some.inj (hlook.symm.trans hlook')
            exact hl
      cases hreadLoan.det hloanRead
      have hnewEq : newLoan.toBC = (Value.cyclicResLoan vis ℓ Α_c b₀ β_l f_l ts_l current).toBC := by
        cases hwriteLoan with
        | cyclicResLoan hv hp ho hi =>
            cases hv; cases hp; subst ho
            cases vis with
            | false | true => simp only [Value.toBC]
        | base hp ho => cases hp
        | ifThenElse hv hp ho hi =>
            cases hv
        | var hv | derefBox hv | derefMutBorrow hv
        | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
        | resLoan hv | activatedResLoan hv | activatedResBorrow hv
        | fieldTuple hv | fieldAdt hv | ghost hv => cases hv
      have himage := hwriteRoot.toBC_eq_of_same hloanRead hnewEq
      exact Env.BindingImages.update hget himage


theorem EnvWrite.refine_cyclicBase
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Value} {suffix : List BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hcf : BC.SourceConstructorRefines D Γ old new)
    (howner : ∀ {π_l vis β_l f ts current Α_c},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c b₀ β_l f ts current) →
      HasType D Δ Γ ∅ current new)
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) Ω') :
    Call.SupportedMatchPreparation D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
  obtain ⟨hnewwf, hback, hfrozen, hlive⟩ := cyclicResBorrow_refine_local hwf.declsWf hlocal hcf
  have hall (Ξ : BC.LftCtx) {A : BC.LftSet}
      (h : (Value.cyclicResBorrow ℓ A b₀ β future₀ future old suffix).AllValidLifetimes Ξ) :
      (Value.cyclicResBorrow ℓ A b₀ β future₀ future new suffix).AllValidLifetimes Ξ :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hlive Ξ h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have hf (Ξ : BC.LftCtx)
      (h : (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix).Frozen Ξ) :
      (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).Frozen Ξ :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hfrozen Ξ h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hmb : (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).MutBorrowLinked D Δ Γ Ω := by
    intro Q k a₀ α p₀ p current hread
    obtain ⟨hQ, he⟩ := hread.cyclicResBorrow_eq
    cases he
  have hsb : (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).SharedBorrowLinked D Δ Γ Ω := by
    intro Q k a₀ initial α current hread
    obtain ⟨hQ, he⟩ := hread.cyclicResBorrow_eq
    cases he
  have himages := hw.refine_cyclicBase_images hclosed hr
  have hpairs := hw.refine_cyclicBase_pairs hwf hclosed hr hcf howner
  cases hw with
  | @base root target hlook hwrite he =>
      subst Ω'
      obtain ⟨⟨binder, root'⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
      simp only at heq
      subst root'
      have hmem := List.mem_of_getElem? hget
      have hread : Read root π.projs (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix) := by
        cases hr with
        | base hlook' hr =>
            cases Option.some.inj (hlook.symm.trans hlook')
            exact hr
      have hroot := hwf.bindingsWf _ hmem
      have hrepr : CyclicRepr D Δ Γ root target :=
        hwrite.refine_cyclicBase_repr hread
          (hcf.subtypeRec hwf.declsWf hlocal.2.2.2.2.2.2.1)
      have ht := hwrite.refine_cyclicBase_wellFormed hwf.declsWf hread hcf hroot
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root := .base hlook (.base rfl rfl)
      have hal := (hwf.allLive_of_envRead hrootRead).write hwrite (hall Γ (hwf.allLive_of_envRead hr))
      have hcheck : CheckBinding D Δ Γ Ω π.pos target := by
        refine ⟨binder, root, hget, ht, hal,
          hwrite.mutBorrowLinked (hwf.mutBorrowLinked_of_envRead hrootRead) hmb,
          hwrite.sharedBorrowLinked (hwf.sharedBorrowLinked_of_envRead hrootRead) hsb, ?_, ?_, ?_, ?_⟩
        · intro hAnon
          exact Forgettable.of_hiddenOf_eq (w := root)
            (hwrite.refine_cyclicBase_forgettable hwf.declsWf hread hcf hroot
              (hinv.core.anonDroppable hmem hAnon))
            (hwrite.hiddenOf_congr hread (by simp only [Value.hiddenAdt]) (by simp only [Value.retained]))
        · intro houter
          have houtget : Ω.outFrames.bindings[π.pos - Ω.curFrame.bindings.length]? = some (binder, root) := by
            rw [Env.outFrames_bindings]
            rwa [Env.bindings_eq_curFrame_append, List.getElem?_append_right houter] at hget
          have hfr := hinv.core.outerFrozen _ (List.mem_of_getElem? houtget)
          exact hfr.write hwrite.eraseHidden.eraseCyclicSets
            (hall _ (hfr.read hread.eraseHidden.eraseCyclicSets))
        · intro x hx
          have hwfH : HiddenWf D Γ Ω := by
            simpa only [Env.consAnonList_nil] using hinv.hiddenWf
          -- the refined base mentions only lifetimes of the old one
          have hnewSub : new.lifetimes ⊆ old.lifetimes := fun y hy =>
            BC.Value.lifetimes_allLive
              (hlive _ (BC.Value.allValid_own hlocal.2.2.2.2.2.2.1.closed)) y hy
          have himgSub :
              (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).toBC.lifetimes ⊆
                (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix).toBC.lifetimes ∪
                  ∅ := by
            rw [Finset.union_empty]
            cases suffix with
            | nil =>
                simp only [Value.toBC, latestFuture, BC.Value.lifetimes]
                exact Finset.union_subset_union (subset_refl _) hnewSub
            | cons τ τs =>
                simp only [Value.toBC, latestFuture]
                exact subset_refl _
          have himg := hwrite.toBC_lifetimes_subset_union hread himgSub
          rw [Finset.union_empty] at himg
          have hroot := hwfH.named x root (hx ▸ hmem)
          exact Finset.eq_empty_iff_forall_notMem.mpr fun z hz => by
            have hz' : z ∈ root.toBC.lifetimes ∩ Γ.hidden :=
              Finset.mem_inter.mpr ⟨himg (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩
            rw [hroot] at hz'
            exact Finset.notMem_empty z hz'
        · have hwfH : HiddenWf D Γ Ω := by
            simpa only [Env.consAnonList_nil] using hinv.hiddenWf
          intro a ha
          rw [Multiset.mem_toFinset, hwrite.retained_congr hread (by simp only [Value.retained])]
            at ha
          exact hwfH.hiddenOf_hidden_of_mem hmem a (Multiset.mem_add.mpr (Or.inr ha))
      have htargetMem : (binder, target) ∈ (Ω.update π.pos target).bindings := by
        rw [Env.bindings_update Ω π.pos target hget]
        exact List.mem_of_getElem? (by simpa using List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1)
      have hp : CyclicPreparation D Δ Γ Ω (Ω.update π.pos target) :=
        ⟨.step (.cyclic hlook hrepr hcheck (hpairs _ htargetMem)
          (.base hlook (.base rfl rfl) rfl)) (.refl rfl),
          Env.CyclicRepr.update hget hrepr, himages, Env.curFrame_bindings_length_update ..,
          Env.SpineVis.update hget (CyclicRepr.SpineVis.of_write hread
            (by simp only [CyclicRepr.SpineVis]) hwrite)⟩
      refine ⟨.cyclic hp, Call.PreparationSupport.update hlook ?_ ?_⟩
      · intro Ξ hvalid
        exact hvalid.write hwrite.eraseHidden.eraseCyclicSets
          (hall Ξ (hvalid.read hread.eraseHidden.eraseCyclicSets))
      · intro Ξ hvars Q name w hvar
        rcases hwrite.read_cases hvar with hdisj | hinside | habove
        · exact hvars hdisj.2
        · obtain ⟨S, hQ, hv⟩ := hinside
          obtain ⟨hS, he⟩ := hv.cyclicResBorrow_eq
          cases he
        · obtain ⟨S, hP, hS, oldValue, hold, hw⟩ := habove
          have hsourceVar : ∃ payload, oldValue = .var name payload := by
            cases hw with
            | base hp hout => exact (hS hp).elim
            | var hv hp hout hi =>
                cases hout
                exact ⟨_, hv⟩
            | ifThenElse hv hp ho hi =>
                cases ho
            | resLoan hv hp ho | cyclicResLoan hv hp ho | activatedResLoan hv hp ho
            | activatedResBorrow hv hp ho | derefBox hv hp ho | derefMutBorrow hv hp ho
            | cyclicMutBorrow hv hp ho
            | virtualMutLoan hv hp ho | fakeMutLoan hv hp ho | shrLoan hv hp ho | bot hv hp ho
            | fieldTuple hv hi hp ho | fieldAdt hv hi hp ho | ghost hv hp ho => cases ho
          obtain ⟨payload, rfl⟩ := hsourceVar
          have hleaf : Read (.var name payload) S (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix) := by
            rw [hP] at hread
            obtain ⟨mid, hm, htail⟩ := hread.split
            cases hold.det hm
            exact htail
          have hpayloadFrozen : payload.Frozen Ξ := hvars hold
          have hwholeFrozen : (Value.var name payload).Frozen Ξ := hpayloadFrozen
          have hfrozen' := hwholeFrozen.write hleaf hw (hf Ξ)
          exact hfrozen'

/-- Rebase a cyclic reserved borrow to its matching owner's pre-write current
image. The write can change that current, but only decreases its image. -/
theorem EnvWrite.rebase_cyclicBase_from_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π π_l : Path} {ℓ : LoanId} {b₀ β_l : Lifetime} {β : Option Lifetime}
    {vis : Bool} {future₀ future old f_l : BC.Value} {suffix ts_l : List BC.Value}
    {current : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c b₀ β_l f_l ts_l current))
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future current.toBC suffix) Ω') :
    Call.SupportedMatchPreparation D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  have hs : BC.Subtype D Δ.toBC Γ ∅ current.toBC old := by
    obtain ⟨ρ, vis', β', f', ts', c', hl', ht, hf⟩ := hwf.crbToCrl hr
    have he := hwf.toWellFormed.loanUnique hl hl' rfl rfl
    subst ρ
    cases hl.det hl'
    -- TODO(exadt-w3): the typing `ht` of the owner's current value is extended (option
    -- (A′)), while the cyclic-base rebasing is stated with a plain BC step `new ≤ old`;
    -- restate `Write.rebase_cyclicBase_*` with an extended (pinned) base step.
    exact sorry
  have howner : ∀ {ρ vis' β' f' ts' c' Α_c},
      EnvRead Ω ρ (.cyclicResLoan vis' ℓ Α_c b₀ β' f' ts' c') →
      HasType D Δ Γ ∅ c' current.toBC := by
    intro ρ vis' β' f' ts' c' A hl'
    have he := hwf.toWellFormed.loanUnique hl hl' rfl rfl
    subst ρ
    cases hl.det hl'
    exact HasType.refl _
  have hpos : π_l.pos = π.pos := by
    obtain ⟨ρ, vis', β', f', ts', c', hl', hp⟩ := hclosed.2 hr
    have he := hwf.toWellFormed.loanUnique hl hl' rfl rfl
    subst ρ
    exact hp.1
  have hcurrentW := (Env.wellFormed_read_at hwf.bindingsWf hl hwf.declsWf).2.2.2.1
  have hparity : Ω.CyclicResPairsUnderVar :=
    hwf.toWellFormed.cyclicResPairsUnderVar_of_closed hclosed
  have hnewFrozen (Ξ : BC.LftCtx)
      (hvars : ∀ b ∈ Ω.bindings, ∀ {P name payload},
        Read b.2 P (.var name payload) → payload.Frozen Ξ)
      (hvar : PathElem.var ∈ π.projs) :
      BCValueAllFrozenDeep Ξ current.toBC :=
    Value.Frozen.toBCDeep (Γ := LftCtx.ofBC Ξ) (hparity.current_frozen_of_borrow_underVar hvars hl hr hvar)
  have hvars : ∀ b ∈ Ω.bindings, ∀ {P name payload},
      Read b.2 P (.var name payload) → payload.Frozen Γ.hiddenAsFrozen := by
    intro b hb P name payload hread
    obtain ⟨τ, hτ, hc, ht, hf, hτwf, hforget⟩ := (hwf.bindingsWf b hb).read_at hread hwf.declsWf
    exact hf
  have hpayloads : ∀ Ξ,
      (∀ b ∈ Ω.bindings, ∀ {P name payload},
        Read b.2 P (.var name payload) → payload.Frozen Ξ) →
      ∀ b ∈ Ω'.bindings, ∀ {P name payload},
        Read b.2 P (.var name payload) → payload.Frozen Ξ := by
    intro Ξ hvars
    apply Call.write_var_frozen_at hvars hr hw
    · intro P name payload hread
      obtain ⟨hP, he⟩ := hread.cyclicResBorrow_eq
      cases he
    · intro hvar hf
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hnewFrozen Ξ hvars hvar, hf.2.2.2.2.2⟩
  have hmb : (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future current.toBC suffix).MutBorrowLinked D Δ Γ Ω := by
    intro Q k a₀ α p₀ p child hread
    obtain ⟨hQ, he⟩ := hread.cyclicResBorrow_eq
    cases he
  have hsb : (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future current.toBC suffix).SharedBorrowLinked D Δ Γ Ω := by
    intro Q k a₀ initial α child hread
    obtain ⟨hQ, he⟩ := hread.cyclicResBorrow_eq
    cases he
  have himages := hw.refine_cyclicBase_images hclosed hr
  have hpairs := hw.rebase_cyclicBase_pairs hwf hclosed hr hs howner
  cases hw with
  | @base root target hlook hwrite he =>
      subst Ω'
      obtain ⟨⟨binder, root'⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
      simp only at heq
      subst root'
      have hmem := List.mem_of_getElem? hget
      have hread : Read root π.projs (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix) := by
        cases hr with
        | base hlook' hr =>
            cases Option.some.inj (hlook.symm.trans hlook')
            exact hr
      have hloanRead : Read root π_l.projs
          (.cyclicResLoan vis ℓ Α_c b₀ β_l f_l ts_l current) := by
        cases hl with
        | base hlook' hl =>
            rw [hpos, hlook] at hlook'
            cases hlook'
            exact hl
      have hall (Ξ : BC.LftCtx) (hvalid : root.AllValidLifetimes Ξ) :
          target.AllValidLifetimes Ξ := by
        have hleaf := hvalid.read hread
        have hc := (hvalid.read hloanRead).2.2.2.1
        have hnewLive := toBC_allLive (hcurrentW.weak hwf.declsWf) hc rfl
        exact hvalid.write hwrite
          ⟨hleaf.1, hleaf.2.1, hleaf.2.2.1, hleaf.2.2.2.1, hleaf.2.2.2.2.1, hnewLive,
            hleaf.2.2.2.2.2.2⟩
      have hallE (Ξ : BC.LftCtx) (hfr : root.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ) :
          target.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ := by
        have hleaf := hfr.read hread.eraseHidden.eraseCyclicSets
        have hc := (hfr.read hloanRead.eraseHidden.eraseCyclicSets).2.2.2.1
        have hnewLive := toBC_allLive (hcurrentW.weak hwf.declsWf).eraseHidden.eraseCyclicSets hc
          ((Value.toBC_eraseCyclicSets _).trans (Value.toBC_eraseHidden current))
        exact hfr.write hwrite.eraseHidden.eraseCyclicSets
          ⟨hleaf.1, hleaf.2.1, hleaf.2.2.1, hleaf.2.2.2.1, hleaf.2.2.2.2.1, hnewLive,
            hleaf.2.2.2.2.2.2⟩
      have hroot := hwf.bindingsWf _ hmem
      have hrepr : CyclicRepr D Δ Γ root target := hwrite.refine_cyclicBase_repr hread hs
      have ht := hwrite.rebase_cyclicBase_wellFormed hwf.declsWf hread hs
        ((hcurrentW.weak hwf.declsWf).toBCWF hwf.declsWf) (hnewFrozen Γ.hiddenAsFrozen hvars) hroot
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root := .base hlook (.base rfl rfl)
      have hal := hall Γ (hwf.allLive_of_envRead hrootRead)
      have hcheck : CheckBinding D Δ Γ Ω π.pos target := by
        refine ⟨binder, root, hget, ht, hal,
          hwrite.mutBorrowLinked (hwf.mutBorrowLinked_of_envRead hrootRead) hmb,
          hwrite.sharedBorrowLinked (hwf.sharedBorrowLinked_of_envRead hrootRead) hsb, ?_, ?_, ?_, ?_⟩
        · intro hAnon
          exact hwrite.rebase_cyclicBase_forgettable_root hread hs
            (hinv.core.anonDroppable hmem hAnon) (hroot.weak hwf.declsWf) ⟨rfl, rfl⟩
        · intro houter
          have houtget : Ω.outFrames.bindings[π.pos - Ω.curFrame.bindings.length]? = some (binder, root) := by
            rw [Env.outFrames_bindings]
            rwa [Env.bindings_eq_curFrame_append, List.getElem?_append_right houter] at hget
          exact hallE _ (hinv.core.outerFrozen _ (List.mem_of_getElem? houtget))
        · intro x hx
          -- TODO(exadt-w3): `lifetimes(toBC(target)) ∩ Γ.hidden = ∅` for a named root:
          -- `target` is the root with a cyclic base refined (`CyclicRepr`, whose stored BC
          -- types may change by BC subtyping); the root's image is hidden-free (`hidden_wf`),
          -- so this needs the new stored types (chosen from BC types by the caller) to mention
          -- no hidden lifetime.
          exact sorry
        · have hwfH : HiddenWf D Γ Ω := by
            simpa only [Env.consAnonList_nil] using hinv.hiddenWf
          intro a ha
          rw [Multiset.mem_toFinset, hrepr.retained_eq] at ha
          exact hwfH.hiddenOf_hidden_of_mem hmem a (Multiset.mem_add.mpr (Or.inr ha))
      have htargetMem : (binder, target) ∈ (Ω.update π.pos target).bindings := by
        rw [Env.bindings_update Ω π.pos target hget]
        exact List.mem_of_getElem? (by simpa using List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1)
      have hp : CyclicPreparation D Δ Γ Ω (Ω.update π.pos target) :=
        ⟨.step (.cyclic hlook hrepr hcheck (hpairs _ htargetMem)
          (.base hlook (.base rfl rfl) rfl)) (.refl rfl),
          Env.CyclicRepr.update hget hrepr, himages, Env.curFrame_bindings_length_update ..,
          Env.SpineVis.update hget (CyclicRepr.SpineVis.of_write hread
            (by simp only [CyclicRepr.SpineVis]) hwrite)⟩
      refine ⟨.cyclic hp, hpayloads, ?_⟩
      rw [Env.bindings_update _ _ _ hget]
      apply List.forall₂_iff_get.mpr
      refine ⟨by simp, ?_⟩
      intro j hj hj' Ξ hv
      simp only [List.get_eq_getElem] at hv ⊢
      by_cases he : j = π.pos
      · subst j
        simp only [List.getElem_set_self]
        rw [(List.getElem?_eq_some_iff.mp hget).2] at hv
        exact hallE Ξ hv
      · simpa [List.getElem_set, Ne.symm he] using hv

end BorrowCheck.LLBCA

end
