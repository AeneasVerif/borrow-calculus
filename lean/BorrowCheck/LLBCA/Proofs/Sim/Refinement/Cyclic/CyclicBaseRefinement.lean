module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.OrdinaryBasesWrite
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

/-- Writing a value of the same spine visibility and the same initial lifetimes keeps spine
    visibility. -/
theorem CyclicRepr.SpineVis.of_write {source target old new : Value} {Pi : PathElems}
    (hr : Read source Pi old) (h : CyclicRepr.SpineVis old new)
    (hinit : new.initLfts = old.initLfts)
    (hw : Write source Pi new target) : CyclicRepr.SpineVis source target := by
  induction hw with
  | ifThenElse hv hp hout hw ih =>
      subst_vars
      simp only [CyclicRepr.SpineVis]
      exact ih (hr.after_child rfl) h hinit
  | base hp hout =>
      subst_vars
      have he := hr.det (.base rfl rfl)
      rw [← he]
      exact h
  | derefBox hv hp hout hw ih | derefMutBorrow hv hp hout hw ih
  | fakeMutLoan hv hp hout hw ih =>
      subst_vars
      simp only [CyclicRepr.SpineVis]
      exact ih (hr.after_child rfl) h hinit
  | shrLoan hv hp hout hw ih =>
      subst_vars
      simp only [CyclicRepr.SpineVis, true_and]
      exact ih (hr.after_child rfl) h hinit
  | resLoan hv hp hout hw ih =>
      subst_vars
      simp only [CyclicRepr.SpineVis]
      exact ih (hr.after_child rfl) h hinit
  | var hv hp hout hw ih | bot hv hp hout hw ih | virtualMutLoan hv hp hout hw ih
  | deadShrBorrow hv hp hout hw ih | deadMutBorrow hv hp hout hw ih
  | cyclicMutBorrow hv hp hout hw ih | pinnedMutBorrow hv hp hout hw ih
  | cyclicResLoan hv hp hout hw ih
  | activatedResLoan hv hp hout hw ih | activatedResBorrow hv hp hout hw ih =>
      subst_vars
      simp only [CyclicRepr.SpineVis]
  | fieldTuple hv hget hp hout hw ih =>
      subst_vars
      simp only [CyclicRepr.SpineVis]
      exact CyclicRepr.SpineVis.set hget
        (ih (hr.after_child (by simpa [Value.childAt] using hget)) h hinit)
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i Pi Q hv hget hp hout hw ih =>
      subst_vars
      cases cons with
      | false => simp only [CyclicRepr.SpineVis]
      | true =>
          simp only [CyclicRepr.SpineVis]
          exact CyclicRepr.SpineVis.set hget
            (ih (hr.after_child (by simpa [Value.childAt] using hget)) h hinit)
  | fieldVariants hv hget hp hout hw =>
      subst_vars
      simp only [CyclicRepr.SpineVis]
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have he := (Write.fieldTuple rfl hget rfl rfl hw).initLfts_congr
        (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, hrc⟩) hinit
      simpa only [Value.initLfts] using he

theorem EnvWrite.refine_cyclicBase_raw
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Ty} {suffix : List BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hcf : BC.SourceConstructorRefines D (Env.hctx Γ Ω) old new)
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
      have hrepr : CyclicRepr D Δ (Env.hctx Γ Ω) root target :=
        hwrite.refine_cyclicBase_repr hread
          (hcf.subtypeRec hwf.declsWf (hroot.read_at hread hwf.declsWf).2.2.2.2.2.2.1)
      have htarget := hwrite.refine_cyclicBase_wellFormed hwf.declsWf hread hcf hroot
        (fun η hη => (Env.hctx_live_mem_iff Γ Ω η).2
          (Or.inr (Env.mem_hidden_of_lookup hlook η hη)))
      exact .eqModComp (EnvEqModComp.update
        (fun p hp => (hwf.bindingsWf p hp).weak hwf.declsWf) hlook
        (hrepr.toRaw hwf.declsWf (hroot.weak hwf.declsWf) htarget))

theorem EnvWrite.refine_cyclicBase_images
    {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Ty} {suffix : List BC.Ty}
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
        | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
        | deadShrBorrow hv | deadMutBorrow hv
        | resLoan hv | activatedResLoan hv | activatedResBorrow hv
        | fieldTuple hv | fieldAdt hv | fieldVariants hv => cases hv
      have himage := hwriteRoot.toBC_eq_of_same hloanRead hnewEq
      exact Env.BindingImages.update hget himage


theorem EnvWrite.refine_cyclicBase
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future₀ future old new : BC.Ty} {suffix : List BC.Ty}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future old suffix))
    (hcf : BC.SourceConstructorRefines D (Env.hctx Γ Ω) old new)
    (howner : ∀ {π_l vis β_l f ts current Α_c},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c b₀ β_l f ts current) →
      HasType D Δ (Env.hctx Γ Ω) ∅ current new)
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix) Ω') :
    Call.SupportedMatchPreparation D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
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
  have hmb : (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).MutBorrowLinked D Δ
      (Env.hctx Γ Ω) Ω := by
    intro Q k a₀ α p₀ p current hread
    obtain ⟨hQ, he⟩ := hread.cyclicResBorrow_eq
    cases he
  have hsb : (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future new suffix).SharedBorrowLinked D Δ
      (Env.hctx Γ Ω) Ω := by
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
      have hrepr : CyclicRepr D Δ (Env.hctx Γ Ω) root target :=
        hwrite.refine_cyclicBase_repr hread
          (hcf.subtypeRec hwf.declsWf hlocal.2.2.2.2.2.2.1)
      have hob : CyclicRepr.OrdinaryBases D Δ (Env.hctx Γ Ω) root target :=
        CyclicRepr.OrdinaryBases.of_write hread hwrite
          (CyclicRepr.OrdinaryBases.cyclicResBorrow
            (hcf.subtypeRec hwf.declsWf hlocal.2.2.2.2.2.2.1))
      have hinit : target.initLfts ⊆ root.initLfts := fun a ha => by
        rwa [hwrite.initLfts_congr hread (by simp only [Value.initLfts])] at ha
      have hhid : ∀ η ∈ root.hidden, η ∈ (Env.hctx Γ Ω).live := fun η hη =>
        (Env.hctx_live_mem_iff Γ Ω η).2 (Or.inr (Env.mem_hidden_of_lookup hlook η hη))
      have ht := hwrite.refine_cyclicBase_wellFormed hwf.declsWf hread hcf hroot hhid
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root := .base hlook (.base rfl rfl)
      have hal := (hwf.allLive_read_hctx hrootRead).write hwrite (hall _ (hwf.allLive_read_hctx hr))
      have hpay : ∀ Γ₀ : BC.LftCtx, (∀ {Q name c}, Read root Q (.var name c) → c.Frozen Γ₀) →
          ∀ {Q name c}, Read target Q (.var name c) → c.Frozen Γ₀ := by
        intro Ξ hvars Q name w hvar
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
            | cyclicMutBorrow hv hp ho | pinnedMutBorrow hv hp ho
            | virtualMutLoan hv hp ho | fakeMutLoan hv hp ho | shrLoan hv hp ho | bot hv hp ho
            | deadShrBorrow hv hp ho | deadMutBorrow hv hp ho
            | fieldTuple hv hi hp ho | fieldAdt hv hi hp ho
            | fieldVariants hv hi hp ho => cases ho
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
      have hcheck : CheckBinding D Δ Γ Ω π.pos target := by
        refine ⟨binder, root, hget, ht, hal,
          hwrite.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) hmb,
          hwrite.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) hsb, ?_, ?_,
          ?_, hwrite.anchorsHidden (by simp only [Value.AnchorsHidden]) (hhw.2.2.2 _ _ hmem), ?_,
          hpay Γ fun hq => (show Env.VarPayloadsFrozen Γ Ω by
            simpa only [Env.consAnonList_nil] using hinv.varFrozen) _ hmem hq, ?_⟩
        · intro hAnon
          exact hwrite.refine_cyclicBase_forgettable hwf.declsWf hread hcf hroot ht hhid
            (hinv.core.anonDroppable hmem hAnon)
        · intro _ hsrc
          have hi := himages π.pos
          rw [hget, Env.bindings_update Ω π.pos target hget,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hi
          cases hi with
          | some h =>
              rw [h.2, hwrite.initLfts_congr hread (by simp only [Value.initLfts])]
              exact hsrc
        · exact hwrite.hidden_eq fun r hr' => by
            cases hread.det hr'
            rfl
        · intro x hx
          subst hx
          have hi := himages π.pos
          rw [hget, Env.bindings_update Ω π.pos target hget,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hi
          cases hi with
          | some h =>
              rw [h.2]
              exact hhw.2.2.1 x root hmem
        · intro a ha
          have hi := himages π.pos
          rw [hget, Env.bindings_update Ω π.pos target hget,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hi
          cases hi with
          | some h => rwa [h.2] at ha
      have htargetMem : (binder, target) ∈ (Ω.update π.pos target).bindings := by
        rw [Env.bindings_update Ω π.pos target hget]
        exact List.mem_of_getElem? (by simpa using List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1)
      have hfixT : Value.SpineFixed root target :=
        Write.spineFixed hwrite fun _ hr' => by
          cases hread.det hr'
          exact Value.SpineFixed.cyclicResBorrow_leaf
      have hp : CyclicPreparation D Δ Γ Ω (Ω.update π.pos target) :=
        ⟨.step (.cyclic hlook hrepr hcheck (hpairs _ htargetMem) hob hinit
          (.base hlook (.base rfl rfl) rfl) hfixT) (.refl rfl),
          Env.CyclicRepr.update hget hrepr, himages, Env.curFrame_bindings_length_update ..,
          Env.SpineVis.update hget (CyclicRepr.SpineVis.of_write hread
            (by simp only [CyclicRepr.SpineVis]) (by simp only [Value.initLfts]) hwrite), Env.OrdinaryBases.update hlook hob,
          Env.SpineFixed_m173B.update hget hfixT⟩
      refine ⟨.cyclic hp, Call.PreparationSupport.update hlook ?_ ?_⟩
      · intro Ξ hvalid
        exact hvalid.write hwrite.eraseHidden.eraseCyclicSets
          (hall Ξ (hvalid.read hread.eraseHidden.eraseCyclicSets))
      · exact hpay

/-- Rebase a cyclic reserved borrow to its matching owner's pre-write current
image. The write can change that current, but only decreases its image. -/
theorem EnvWrite.rebase_cyclicBase_from_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π π_l : Path} {ℓ : LoanId} {b₀ β_l : Lifetime} {β : Option Lifetime}
    {vis : Bool} {future₀ future old f_l : BC.Ty} {suffix ts_l : List BC.Ty}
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
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hs : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ current.toBC old := by
    obtain ⟨ρ, vis', β', f', ts', c', hl', ht, hf⟩ := hwf.crbToCrlH hr
    have he := hwf.toWellFormed.loanUnique hl hl' rfl rfl
    subst ρ
    cases hl.det hl'
    exact ht
  have howner : ∀ {ρ vis' β' f' ts' c' Α_c},
      EnvRead Ω ρ (.cyclicResLoan vis' ℓ Α_c b₀ β' f' ts' c') →
      HasType D Δ (Env.hctx Γ Ω) ∅ c' current.toBC := by
    intro ρ vis' β' f' ts' c' A hl'
    have he := hwf.toWellFormed.loanUnique hl hl' rfl rfl
    subst ρ
    cases hl.det hl'
    exact .refl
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
    (hparity.current_frozen_of_borrow_underVar hvars hl hr hvar).toBCDeep
  have hvars : ∀ b ∈ Ω.bindings, ∀ {P name payload},
      Read b.2 P (.var name payload) → payload.Frozen (Env.hctx Γ Ω) := by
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
  have hmb : (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future current.toBC suffix).MutBorrowLinked D Δ
      (Env.hctx Γ Ω) Ω := by
    intro Q k a₀ α p₀ p child hread
    obtain ⟨hQ, he⟩ := hread.cyclicResBorrow_eq
    cases he
  have hsb : (Value.cyclicResBorrow ℓ Α_c b₀ β future₀ future current.toBC suffix).SharedBorrowLinked D Δ
      (Env.hctx Γ Ω) Ω := by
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
      have hrepr : CyclicRepr D Δ (Env.hctx Γ Ω) root target :=
        hwrite.refine_cyclicBase_repr hread hs
      have hob : CyclicRepr.OrdinaryBases D Δ (Env.hctx Γ Ω) root target :=
        CyclicRepr.OrdinaryBases.of_write hread hwrite
          (CyclicRepr.OrdinaryBases.cyclicResBorrow hs)
      have hinit : target.initLfts ⊆ root.initLfts := fun a ha => by
        rwa [hwrite.initLfts_congr hread (by simp only [Value.initLfts])] at ha
      have hhid : ∀ η ∈ root.hidden, η ∈ (Env.hctx Γ Ω).live := fun η hη =>
        (Env.hctx_live_mem_iff Γ Ω η).2 (Or.inr (Env.mem_hidden_of_lookup hlook η hη))
      have ht := hwrite.rebase_cyclicBase_wellFormed hwf.declsWf hread hs
        (hcurrentW.weak hwf.declsWf).toBCWF (hnewFrozen _ hvars) hroot hhid
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root := .base hlook (.base rfl rfl)
      have hal := hall _ (hwf.allLive_read_hctx hrootRead)
      have hcheck : CheckBinding D Δ Γ Ω π.pos target := by
        refine ⟨binder, root, hget, ht, hal,
          hwrite.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) hmb,
          hwrite.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) hsb, ?_, ?_,
          ?_, hwrite.anchorsHidden (by simp only [Value.AnchorsHidden]) (hhw.2.2.2 _ _ hmem), ?_,
          fun hq => hpayloads Γ (show Env.VarPayloadsFrozen Γ Ω by
            simpa only [Env.consAnonList_nil] using hinv.varFrozen) (binder, target)
            (by
              rw [Env.bindings_update Ω π.pos target hget]
              exact List.mem_of_getElem?
                (by simpa using List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1)) hq, ?_⟩
        · intro hAnon
          exact hwrite.rebase_cyclicBase_forgettable hwf.declsWf hread hs hroot ht hhid
            (hinv.core.anonDroppable hmem hAnon)
        · intro _ hsrc
          have hi := himages π.pos
          rw [hget, Env.bindings_update Ω π.pos target hget,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hi
          cases hi with
          | some h =>
              rw [h.2, hwrite.initLfts_congr hread (by simp only [Value.initLfts])]
              exact hsrc
        · exact hwrite.hidden_eq fun r hr' => by
            cases hread.det hr'
            rfl
        · intro x hx
          subst hx
          have hi := himages π.pos
          rw [hget, Env.bindings_update Ω π.pos target hget,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hi
          cases hi with
          | some h =>
              rw [h.2]
              exact hhw.2.2.1 x root hmem
        · intro a ha
          have hi := himages π.pos
          rw [hget, Env.bindings_update Ω π.pos target hget,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hi
          cases hi with
          | some h => rwa [h.2] at ha
      have htargetMem : (binder, target) ∈ (Ω.update π.pos target).bindings := by
        rw [Env.bindings_update Ω π.pos target hget]
        exact List.mem_of_getElem? (by simpa using List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1)
      have hfixT : Value.SpineFixed root target :=
        Write.spineFixed hwrite fun _ hr' => by
          cases hread.det hr'
          exact Value.SpineFixed.cyclicResBorrow_leaf
      have hp : CyclicPreparation D Δ Γ Ω (Ω.update π.pos target) :=
        ⟨.step (.cyclic hlook hrepr hcheck (hpairs _ htargetMem) hob hinit
          (.base hlook (.base rfl rfl) rfl) hfixT) (.refl rfl),
          Env.CyclicRepr.update hget hrepr, himages, Env.curFrame_bindings_length_update ..,
          Env.SpineVis.update hget (CyclicRepr.SpineVis.of_write hread
            (by simp only [CyclicRepr.SpineVis]) (by simp only [Value.initLfts]) hwrite), Env.OrdinaryBases.update hlook hob,
          Env.SpineFixed_m173B.update hget hfixT⟩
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
