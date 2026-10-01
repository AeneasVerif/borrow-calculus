module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicBasePairs
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePreserve

@[expose] public section

namespace BorrowCheck.LLBCA

theorem EnvWrite.refine_cyclicBase_raw
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future old new : BC.Value} {suffix : List BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ b₀ β future old suffix))
    (hcf : BC.SourceConstructorRefines D Γ old new)
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ b₀ β future new suffix) Ω') :
    RawRefine D Δ Γ Ω Ω' := by
  cases hw with
  | @base root target hlook hwrite he =>
      subst Ω'
      obtain ⟨binder, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf.bindingsWf _ hmem
      have hread : Read root π.projs (.cyclicResBorrow ℓ b₀ β future old suffix) := by
        cases hr with
        | base hlook' hread =>
            cases Option.some.inj (hlook.symm.trans hlook')
            exact hread
      have hrepr : CyclicRepr D Δ Γ root target :=
        hwrite.refine_cyclicBase_repr hread
          (hcf.subtype hwf.declsWf (hroot.read_at hread).2.2.2.2.1)
      have htarget := hwrite.refine_cyclicBase_wellFormed hwf.declsWf hread hcf hroot
      exact .eqModComp (EnvEqModComp.update
        (fun p hp => (hwf.bindingsWf p hp).weak hwf.declsWf) hlook
        (hrepr.toRaw hwf.declsWf (hroot.weak hwf.declsWf) htarget))

theorem EnvWrite.refine_cyclicBase_images
    {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future old new : BC.Value} {suffix : List BC.Value}
    (hclosed : Ω.ClosedCycles)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ b₀ β future old suffix))
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ b₀ β future new suffix) Ω') :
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
      have hloanRead : Read root π_l.projs (.cyclicResLoan vis ℓ b₀ β_l f_l ts_l current) := by
        cases hloan with
        | base hlook' hl =>
            cases Option.some.inj (hlook.symm.trans hlook')
            exact hl
      cases hreadLoan.det hloanRead
      have hnewEq : newLoan.toBC = (Value.cyclicResLoan vis ℓ b₀ β_l f_l ts_l current).toBC := by
        cases hwriteLoan with
        | cyclicResLoan hv hp ho hi =>
            cases hv; cases hp; subst ho
            cases vis with
            | false | true => simp only [Value.toBC]
        | base hp ho => cases hp
        | ifThenElse hv hp ho hi =>
            cases hv
        | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv | deadShrBorrow hv
        | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
        | resLoan hv | activatedResLoan hv | activatedResBorrow hv
        | fieldTuple hv | fieldAdt hv => cases hv
      have himage := hwriteRoot.toBC_eq_of_same hloanRead hnewEq
      exact Env.BindingImages.update hget himage

theorem EnvWrite.refine_cyclicBase
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {future old new : BC.Value} {suffix : List BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ b₀ β future old suffix))
    (hcf : BC.SourceConstructorRefines D Γ old new)
    (howner : ∀ {π_l vis β_l f ts current},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ b₀ β_l f ts current) →
      HasType D Δ Γ ∅ current new)
    (hw : EnvWrite Ω π (.cyclicResBorrow ℓ b₀ β future new suffix) Ω') :
    Call.SupportedMatchPreparation D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := by
    simpa only [Env.consAnonList_nil] using hinv.closedCycles
  have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr
  obtain ⟨hnewwf, hback, hfrozen, hlive⟩ := cyclicResBorrow_refine_local hwf.declsWf hlocal hcf
  have hall (Ξ : BC.LftCtx)
      (h : (Value.cyclicResBorrow ℓ b₀ β future old suffix).AllValidLifetimes Ξ) :
      (Value.cyclicResBorrow ℓ b₀ β future new suffix).AllValidLifetimes Ξ :=
    ⟨h.1, h.2.1, h.2.2.1, hlive Ξ h.2.2.2.1, h.2.2.2.2⟩
  have hf (Ξ : BC.LftCtx)
      (h : (Value.cyclicResBorrow ℓ b₀ β future old suffix).Frozen Ξ) :
      (Value.cyclicResBorrow ℓ b₀ β future new suffix).Frozen Ξ :=
    ⟨h.1, h.2.1, h.2.2.1, hfrozen Ξ h.2.2.2.1, h.2.2.2.2⟩
  have hmb : (Value.cyclicResBorrow ℓ b₀ β future new suffix).MutBorrowLinked D Δ Γ Ω := by
    intro Q k a₀ α p current hread
    obtain ⟨hQ, he⟩ := hread.cyclicResBorrow_eq
    cases he
  have hsb : (Value.cyclicResBorrow ℓ b₀ β future new suffix).SharedBorrowLinked D Δ Γ Ω := by
    intro Q k P a₀ initial α current hread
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
      have hread : Read root π.projs (.cyclicResBorrow ℓ b₀ β future old suffix) := by
        cases hr with
        | base hlook' hr =>
            cases Option.some.inj (hlook.symm.trans hlook')
            exact hr
      have hroot := hwf.bindingsWf _ hmem
      have hrepr : CyclicRepr D Δ Γ root target :=
        hwrite.refine_cyclicBase_repr hread (hcf.subtype hwf.declsWf hlocal.2.2.2.2.1)
      have ht := hwrite.refine_cyclicBase_wellFormed hwf.declsWf hread hcf hroot
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root := .base hlook (.base rfl rfl)
      have hal := (hwf.allLive_of_envRead hrootRead).write hwrite (hall Γ (hwf.allLive_of_envRead hr))
      have hcheck : CheckBinding D Δ Γ Ω π.pos target := by
        refine ⟨binder, root, hget, ht, hal,
          hwrite.mutBorrowLinked (hwf.mutBorrowLinked_of_envRead hrootRead) hmb,
          hwrite.sharedBorrowLinked (hwf.sharedBorrowLinked_of_envRead hrootRead) hsb, ?_, ?_⟩
        · intro hAnon
          exact hwrite.refine_cyclicBase_forgettable hwf.declsWf hread hcf hroot ht
            (hinv.core.anonDroppable hmem hAnon)
        · intro houter
          have houtget : Ω.outFrames.bindings[π.pos - Ω.curFrame.bindings.length]? = some (binder, root) := by
            rw [Env.outFrames_bindings]
            rwa [Env.bindings_eq_curFrame_append, List.getElem?_append_right houter] at hget
          have hfr := hinv.core.outerFrozen _ (List.mem_of_getElem? houtget)
          exact hfr.write hwrite (hall _ (hfr.read hread))
      have htargetMem : (binder, target) ∈ (Ω.update π.pos target).bindings := by
        rw [Env.bindings_update Ω π.pos target hget]
        exact List.mem_of_getElem? (by simpa using List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1)
      have hp : CyclicPreparation D Δ Γ Ω (Ω.update π.pos target) :=
        ⟨.step (.cyclic hlook hrepr hcheck (hpairs _ htargetMem)
          (.base hlook (.base rfl rfl) rfl)) (.refl rfl),
          Env.CyclicRepr.update hget hrepr, himages, Env.curFrame_bindings_length_update ..⟩
      refine ⟨.cyclic hp, Call.PreparationSupport.update hlook ?_ ?_⟩
      · intro Ξ hvalid
        exact hvalid.write hwrite (hall Ξ (hvalid.read hread))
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
            | deadMutBorrow hv hp ho | deadShrBorrow hv hp ho | cyclicMutBorrow hv hp ho
            | virtualMutLoan hv hp ho | fakeMutLoan hv hp ho | shrLoan hv hp ho | bot hv hp ho
            | fieldTuple hv hi hp ho | fieldAdt hv hi hp ho => cases ho
          obtain ⟨payload, rfl⟩ := hsourceVar
          have hleaf : Read (.var name payload) S (.cyclicResBorrow ℓ b₀ β future old suffix) := by
            rw [hP] at hread
            obtain ⟨mid, hm, htail⟩ := hread.split
            cases hold.det hm
            exact htail
          have hpayloadFrozen : payload.Frozen Ξ := hvars hold
          have hwholeFrozen : (Value.var name payload).Frozen Ξ := hpayloadFrozen
          have hfrozen' := hwholeFrozen.write hleaf hw (hf Ξ)
          exact hfrozen'

end BorrowCheck.LLBCA

end
