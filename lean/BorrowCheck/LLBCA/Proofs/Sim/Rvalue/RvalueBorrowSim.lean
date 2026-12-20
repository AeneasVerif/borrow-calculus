module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterLandingTransport98
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.Rvalue
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.LandedWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.StructAtDMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchPeel
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksCorr208
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersUnexposedWrite248
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterNFSynWrite354
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterMbSynKit367B

/-!
# The borrow-creating rvalue steps and the rvalue dispatch (split off `Rvalue.lean`, round m6)

The mutable, reserved and shared borrow steps (`rvMutBorrow_sim`, `rvResBorrow_sim`,
`rvShrBorrow*_sim`), the function-pointer step and the dispatch `rvalue_sim*`, moved verbatim from
`Rvalue/Rvalue.lean` so that they can use the landing / promise transports of the TU-D kit
(`Call/Frame/LandedWrite.lean`, `Call/Frame/TrackedUncrossableDWrite.lean`), which are downstream of
`Rvalue/Rvalue.lean` (through `Reorg/NamespaceConditionalConstruction.lean`). No statement changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftGe)
/-- The BC view of a fresh visible loan only mentions lifetimes of `Γ`. -/
private theorem mutLoan_toBC_lifetimes_sub {Γ : LftCtx} {ℓ : LoanId} {α : Lifetime}
    {τ_p : BC.Ty} (hα : LftLive Γ α) (hτ : τ_p.ValidLifetimes Γ) :
    ∀ a ∈ (Value.mutLoan true ℓ α α τ_p []).toBC.lifetimes, a ∈ Γ.lifetimes := by
  intro a ha
  simp only [Value.toBC, latestFuture, BC.Ty.lifetimes, Finset.mem_union] at ha
  rcases ha with ha | ha
  · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
    subst ha
    exact BC.LftCtx.live_sub_lifetimes Γ _ hα
  · exact BC.LftCtx.live_sub_lifetimes Γ _ (BC.Ty.ValidLifetimes.live_of_mem τ_p hτ ha)

theorem rvMutBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_p τ_c : BC.Ty} {π : BC.Path} {α β : Lifetime}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .mut τ_c π)
    (hcompat : BC.Compat D τ_p τ_c)
    (hwfτ : BC.Ty.ValidLifetimes Γ τ_p)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hwr : BC.Env.Write Ω.toBC π (.mutLoan (some α) τ_p) Ω_r')
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) :
    ∃ (Ω' : Env) (v : Value), EvalRv D Δ Γ Ω (.mutBorrow p) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBC = Ω_r' ∧
      v.toBC = .mutBorrow (some β) τ_p τ_c ∧ Env.HeldPinned Γ [v] Ω' ∧
      Env.HeldPinned2 Γ [v] Ω' := by
  have hvf₀ : Env.VarPayloadsFrozen Γ Ω := hinv.varFrozen.of_consAnonList (vs := [])
  have hp2 : Env.HiddenPinned2 Γ Ω := hinv.hiddenPinned2.real
  have haa : Env.AnchorsAcyclic Ω := hinv.anchorsAcyclic.real
  have hf2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := hinv.fks2
  have hkS : Env.SimKitB D Δ Γ Ω := hinv.kitB
  have hdoS := hinv.deadFormsOuter
  have hinvK := hinv
  obtain ⟨⟨hwfHeld, hanon, hfrozen, hanch⟩, hclosed, hacyc, hhwHeld, hpin, hlinks, hfks, horc, hac⟩ := hinv
  replace hfrozen := hfrozen.stored
  replace hanch := hanch.stored
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hhwHeld
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  have hcp : τ_p.Closed := (hcompat.closed_iff hwf.declsWf).mpr (access_toBC_closed hwf hacc)
  have hwp : BC.Ty.WellFormed D Δ.toBC τ_p :=
    ((BC.Compat.wellFormedL_iff hwf.declsWf hcompat hcp).mpr
      (access_toBC_wellFormed hwf hacc)).toWF hcp
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_c, i_l, hpl, hto, hal, hup, hmut⟩ :=
    access_toBC_mut_supported hwf hhw hclosed hacc
  have hα : LftLive Γ α :=
    hαβ.live hβ
  obtain ⟨ℓ, hfreshSet⟩ :=
    exists_freshLoanSet Ω.loanSet
  have hfresh : Ω.FreshLoan ℓ := by
    unfold Env.FreshLoan
    simpa [Env.loanSet] using hfreshSet
  obtain ⟨Ω', hwrite⟩ :=
    writeExists_of_place hpl
      (.mutLoan true ℓ α α τ_p [])
  let target :=
    Value.mutBorrow ℓ α (some β) τ_p τ_p v_c
  have hev : EvalRv D Δ Γ Ω (.mutBorrow p) target Ω' :=
    EvalRv.mutBorrow rfl hpl (by simpa only [hto] using hcompat) hwfτ
      hβ hαβ hfresh hwrite rfl
  have hvisπ := Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl hclosed) hmut hup
    (BC.PathElems.bot_not_mem_toLLBCA Pi)
  obtain ⟨hpin', hlinks', hfks'⟩ := Env.selfrefFields_rvMutBorrow (β := β) (place_envRead hpl)
    hwrite hvisπ (fun hm => hhw.not_live α hm hα)
    ⟨hpin, hlinks, hfks⟩
  have hheld : Env.HeldPinned Γ [target] Ω' := by
    have hc := Env.heldPinned_moveOut (place_envRead hpl) hwrite hvisπ rfl
      (by simpa [Env.consAnonList] using hpin)
    have hH := Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl
      (w := target) (by simp only [target, Value.hidden])
    intro u hu a ha hm
    simp only [List.mem_singleton] at hu
    subst hu
    simp only [target, Value.initLfts, Finset.mem_union, Finset.mem_singleton] at ha
    rcases ha with rfl | ha
    · exact (hhw.not_live a ((hH a).mp hm) hα).elim
    · have hP : Env.prot Γ (Env.consAnonList [target] Ω') =
          Env.prot Γ (Env.consAnonList [v_c] Ω') :=
        Env.prot_congr_perm rfl fun p => by
          change p ∈ (Env.consAnon target Ω').anchors ↔ p ∈ (Env.consAnon v_c Ω').anchors
          simp only [Env.anchors_consAnon, target, Value.anchorList, Value.folds]
      rw [hP]
      refine hc v_c (List.mem_singleton_self _) a ha ?_
      change a ∈ (Env.consAnon target Ω').hidden at hm
      change a ∈ (Env.consAnon v_c Ω').hidden
      rw [Env.hidden_consAnon] at hm ⊢
      simpa only [target, Value.hidden] using hm
  have hheld2 : Env.HeldPinned2 Γ [target] Ω' := by
    have hH := Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl (w := target)
      (by simp only [target, Value.hidden])
    have hA : ∀ q, q ∈ (Env.consAnon target Ω').anchors ↔ q ∈ Ω.anchors := fun q => by
      have h := Env.anchors_movePlace (place_envRead hpl) hwrite rfl q
      rw [Env.anchors_consAnon] at h ⊢
      simpa [target, Value.anchorList, Value.folds] using h
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    exact Value.Pinned2In.mutBorrow (fun hm => hhw.not_live α ((hH α).mp hm) hα)
      (Env.pinned2In_moveOut hp2 (place_envRead hpl) hvisπ
        (fun _ _ hb => UnfoldedClean.of_wellFormed hwf.declsWf
          (hwf.bindingsWf _ (List.mem_of_getElem? hb))) hH hA)
  refine ⟨Ω', target, hev,
    ?_,
    envWrite_toBC hpl hacc hwrite hwr
      (by simp only [Value.toBC, latestFuture]; rfl) hclosed hmut hup,
    (by simp only [target, Value.toBC, hto]; rfl), hheld, hheld2⟩
  have hnc : PathElem.cycle ∉ BC.PathElems.toLLBCA Pi :=
    BC.PathElems.cycle_not_mem_toLLBCA Pi
  have hwfResult : Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω') := by
    simpa [target, WellFormedVal] using
      wf_mutBorrow_relocate
        hwf hhw.not_live hto hwfτ hcompat hwp
        hα hβ hαβ hfresh hwrite hup hmut
        (BC.PathElems.bot_not_mem_toLLBCA Pi)
  have hfrozen₀ : Env.OuterFramesFrozen (Env.hctx Γ Ω) Ω := by
    simpa [Env.consAnonList] using hfrozen
  have hanch₀ : Env.OuterAnchAtP_m160A (Env.hctx Γ Ω).frozen Ω := by
    simpa [Env.consAnonList] using hanch
  have hhw' : Env.HiddenWf Γ (Env.consAnon target Ω') :=
    hhw.writePlace_selfref (place_envRead hpl) (hpl.cycleFreePath hclosed)
      (BC.PathElems.bot_not_mem_toLLBCA Pi) hwrite
      (by simp only [target, Value.hidden, List.nil_append, List.Perm.refl])
      (fun h => ⟨trivial, h⟩) (fun a ha => Or.inl (mutLoan_toBC_lifetimes_sub hα hwfτ a ha))
  have hfrozen' : Env.OuterFramesFrozen (Env.hctx Γ Ω) (Env.consAnon target Ω') :=
    hfrozen₀.movePlaceWith hpl hclosed hwrite
  have hanch' : Env.OuterAnchAtP_m160A (Env.hctx Γ Ω).frozen (Env.consAnon target Ω') :=
    hanch₀.movePlaceWith hpl hclosed hwrite
  have hWmv : Env.hctx Γ (Env.consAnon target Ω') = Env.hctx Γ Ω :=
    id (Env.hctx_movePlaceWith Γ (place_envRead hpl) hwrite rfl
      (by simp [target, Value.folds]))
  have hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList [target] Ω') :=
    (hvf₀.write hwrite (BC.PathElems.var_not_mem_toLLBCA Pi) (by simp [Call.varPayloads])).consAnon
      (fun w hw => hvf₀.read (place_envRead hpl) w (by simpa [target, Call.varPayloads] using hw))
  have hp2T := hp2.writePush hwrite
      (Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ h => by cases h))
      (Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl (w := target)
        (by simp only [target, Value.hidden]))
      (fun q => by
        have h := Env.anchors_movePlace (place_envRead hpl) hwrite rfl q
        rw [Env.anchors_consAnon] at h ⊢
        simpa [target, Value.anchorList, Value.folds] using h)
  have hnodeMB : ∀ ℓ' α₀ α' τ_p_0 τ_p' w, target = .mutBorrow ℓ' α₀ α' τ_p_0 τ_p' w →
      α₀ ∉ Ω.hidden := by
    intro ℓ' α₀ α' τ_p_0 τ_p' w he
    simp only [target, Value.mutBorrow.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    exact fun hm => hhw.not_live α hm hα
  have hkT : Env.SimKitB D Δ Γ (Env.consAnon target Ω') :=
    hkS.movePush (place_envRead hpl) hwrite hvisπ
      (Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl (w := target)
        (by simp only [target, Value.hidden]))
      (fun q => by
        have h := Env.anchors_movePlace (place_envRead hpl) hwrite rfl q
        rw [Env.anchors_consAnon] at h ⊢
        simpa [target, Value.anchorList, Value.folds] using h)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (.inr (.inl ⟨.deref, ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [target, Value.childAt, eq_comm], rfl⟩,
        fun _ _ _ _ _ _ _ h => by simp [target] at h,
        fun _ _ _ _ _ _ _ _ h => by simp [target] at h, hnodeMB⟩))
  /- The kit of the target (no bridge): the place's value is moved out (`⊥`-like leaf loan written,
     `Env.e2Corr_envWriteHead_cE2`) and wrapped by the new borrow, which has a view lifetime and so
     is no subject (`Env.e2Corr_wrapHead_w2`). -/
  have hAT : ∀ q, q ∈ (Env.consAnonList [target] Ω').anchors ↔ q ∈ (Env.consAnonList [] Ω).anchors :=
    fun q => by
      have h := Env.anchors_movePlace (place_envRead hpl) hwrite rfl q
      change q ∈ (Env.consAnon target Ω').anchors ↔ q ∈ Ω.anchors
      rw [Env.anchors_consAnon] at h ⊢
      simpa [target, Value.anchorList, Value.folds] using h
  have hHv := Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl rfl
  have hhead : ∃ (q : Nat) (bh : Binder) (rh : Value) (A : PathElems),
      Ω.bindings[q]? = some (bh, rh) ∧ Read rh A v_c ∧ rh.VisibleAlong A := by
    obtain ⟨xr, ur, hgetr, hvr⟩ := id hvisπ
    obtain ⟨b', root', hb', hrd'⟩ := EnvRead.iff_bindings.mp (place_envRead hpl)
    rw [hgetr] at hb'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    exact ⟨_, _, _, _, hgetr, hrd', hvr⟩
  have hcorr₁ := Env.e2Corr_envWriteHead_cE2 (E := Ω) (o := 0) (h' := v_c) (fun _ => rfl) rfl
    hwrite hvisπ (Env.lt_curFrame_length_of_findVarPos (Place.findVarPos_of_closed hpl hclosed))
    (Env.chain_congr_perm hHv (Env.anchors_movePlace (place_envRead hpl) hwrite rfl)) hhead
    (.inr fun S ℓ' α₀ τ_p_0 τ_p' w => Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ h => by cases h) S ℓ' α₀ none τ_p_0 τ_p' w)
  have hcorr₂ := Env.e2Corr_wrapHead_w2 (X := Ω') (u := target) (v := v_c) (e₀ := .deref)
    ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [target, Value.childAt, eq_comm], rfl⟩
    (fun _ _ _ _ _ h => by simp [target] at h)
    (Env.chain_congr_perm (fun a => by simp [Env.hidden_consAnon, target, Value.hidden])
      (fun q => by simp [Env.anchors_consAnon, target, Value.anchorList, Value.folds]))
  have hU' : Ω'.upConstraints = Ω.upConstraints := by
    cases hwrite with | base _ _ hΩ => subst hΩ; rfl
  have hkhT : Env.SimKitH D Δ Γ [target] Ω' :=
    Env.SimKitH.of_relocate hdoS hkT (fun a => (Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl
      (w := target) (by simp only [target, Value.hidden]) a)) hAT (hcorr₂.trans hcorr₁)
      (by simp [hU'])
  have hoFT : (Env.consAnonList [target] Ω').outFrames = (Env.consAnonList [] Ω).outFrames := by
    rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]
    exact hwrite.outFrames_of_lt_kst
      (Env.lt_curFrame_length_of_findVarPos (Place.findVarPos_of_closed hpl hclosed))
  /- The stored landing clauses (round m98I, LL-HS/EC): the borrow writes a fresh loan in the
     current frame and pushes the new borrow; the frames below are untouched, hidden lifetimes and
     anchor pairs are kept. The current-frame and held clauses are derived, not stored. -/
  have hHT := Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl (w := target)
    (by simp only [target, Value.hidden])
  obtain ⟨hloT, hploT⟩ := hinvK.outerShift_m98I (held' := [target]) (Ω' := Ω')
    (Env.shift_of_outFrames_m98I (congrArg Env.bindings hoFT)) hHT (fun q hq => (hAT q).mpr hq)
  /- F‴ₕ (round m208A): the place's value moves under the new borrow (`Env.fksCorr_wrapHead_m208A`
     after `Env.fksCorr_envWriteHead_m208A`); the new borrow's initial lifetime is live. -/
  have hfvaT : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [target] Ω') := by
    have hcorr : Env.FksCorr_m208A (Env.consAnon target Ω') Ω :=
      Env.FksCorr_m208A.trans
        (Env.fksCorr_wrapHead_m208A (X := Ω') (u := target) (v := v_c) (e₀ := .deref)
          ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [target, Value.childAt, eq_comm], rfl⟩
          (fun ℓ' α₀ a τ_p_0 τ_p' w he _ => by
            simp only [target, Value.mutBorrow.injEq] at he
            obtain ⟨-, rfl, h1, -⟩ := he
            obtain rfl := Option.some.inj h1
            exact ⟨fun hm => hhw.not_live α ((hHT α).mp hm) hα,
              fun hm => hhw.not_live β ((hHT β).mp hm) hβ⟩)
          (Env.chain_congr_perm (fun a => by simp [Env.hidden_consAnon, target, Value.hidden])
            (fun q => by simp [Env.anchors_consAnon, target, Value.anchorList, Value.folds])))
        (Env.fksCorr_envWriteHead_m208A (E := Ω) (o := 0) (h' := v_c) (fun _ => rfl) hwrite hvisπ
          (Env.chain_congr_perm hHv (Env.anchors_movePlace (place_envRead hpl) hwrite rfl))
          (.inl hhead)
          (.inr fun S ℓ' α₀ a τ_p_0 τ_p' w h => absurd h (Read.no_mutBorrow_of_leaf
            (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ h => by cases h) S ℓ' α₀ (some a) τ_p_0 τ_p' w)))
        (fun a ha => by
          rw [Env.hidden_consAnon] at ha ⊢
          simpa [target, Value.hidden] using ha)
    exact (show Env.FksViewHidUnprot_m112D D Δ Γ Ω by
        simpa only [Env.consAnonList_nil] using hinvK.fksViewHidUnprot).of_corr_m208A
      (by simpa only [Env.consAnonList_nil] using hinvK.hiddenPinned) hhw hHT
      (fun q => by simpa only [Env.consAnonList_nil] using hAT q) hcorr
      (by simp [Env.consAnonList, hU'])
  refine Env.SimInvariant.PreFlip.toSimBO_m90I ?_ hvf hkT (hkh := hkhT) (hlo := hloT) (hplo := hploT)
    (hks := Env.SimKitKS.of_outFramesB hinvK (congrArg Env.bindings hoFT)
      (fun a => Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl (w := target)
        (by simp only [target, Value.hidden]) a) hAT
      (by simp [hU'])) (hfva := hfvaT)
    /- round m248B: `outer_unexposed` (the borrow writes in the current frame) -/
    (hou := hinvK.outerUnexposed.of_outFrames_anchors_m244B hoFT subset_rfl subset_rfl hAT)
    /- round m354A: `outer_nf_syn` (outer frames, hidden lifetimes and anchor pairs kept) -/
    (hnf := hinvK.outerNFSyn_outFramesB_m354A (congrArg Env.bindings hoFT) (fun a => Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl (w := target)
        (by simp only [target, Value.hidden]) a) hAT)
    /- round m418B: `rb_hidden_eq` (a mutable loan written, the place's value pushed below the
       new borrow) -/
    (hrb := hinvK.rbNil_m418B.borrowPush_m418B (place_envRead hpl) hwrite
      (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun e c he => absurd he (by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]))
      (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by simp [target] at he) (fun e c he => by
          cases e with
          | deref =>
              simp only [target, Value.childAt] at he
              exact (Option.some.inj he).symm
          | var | loan | cycle | bot | field | ifThenElse => simp [target, Value.childAt] at he)
      fun a ha => (hHT a).mp ha)
    (hmb := hinvK.outerMbSyn_outFramesB_m367B (congrArg Env.bindings hoFT) (fun a => Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl (w := target)
        (by simp only [target, Value.hidden]) a) hAT)
    (hpin2V := (show Env.CurHiddenPinned2V Γ Ω by
        simpa only [Env.consAnonList_nil] using hinvK.curHiddenPinned2V).writePush hwrite
      (Read.no_mutBorrow_of_leaf
        (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => by cases h))
      hHT (fun q => by simpa only [Env.consAnonList_cons, Env.consAnonList_nil] using hAT q))
    (hhpin2V := fun u hu => by
      rw [List.mem_singleton.mp hu]
      refine Value.Pinned2VIn.mutBorrow (fun a ha hmem => ?_)
        (Env.pinned2VIn_moveOut (by simpa only [Env.consAnonList_nil] using hinvK.curHiddenPinned2V)
          (place_envRead hpl) hvisπ
          (Nat.not_le_of_lt (Env.lt_curFrame_length_of_findVarPos
            (Place.findVarPos_of_closed hpl hclosed)))
          (fun x root hb => UnfoldedClean.of_wellFormed hwf.declsWf
            (hwf.bindingsWf _ (List.mem_of_getElem? hb)))
          hHT (fun q => by simpa only [Env.consAnonList_cons, Env.consAnonList_nil] using hAT q))
      cases ha
      exact hhw.not_live _ ((hHT _).mp hmem) hβ)
    (hhh := Env.HeldHiddenWf.single hhw
      (fun a ha => (Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl (w := target)
        (by simp only [target, Value.hidden]) a).mp ha)
      (fun a ha => by
        simp only [target, Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at ha
        rcases ha with (ha | ha) | ha
        · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
          subst ha
          exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hβ)
        · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _
            (BC.Ty.ValidLifetimes.live_of_mem τ_p hwfτ ha))
        · exact Or.inr (BC.EnvAccess.not_mem_hidden (held := []) hhwHeld hacc a (hto ▸ ha))))
  refine ⟨⟨hwfResult, fun hm hb => by
      rw [show Env.consAnonList [target] Ω' = Env.consAnon target Ω' from rfl, hWmv]
      exact (hanon.write_place hpl hclosed hwrite) hm hb,
    (by simpa [Env.consAnonList] using hfrozen'.toOuterFrozen (Env.hctx_frozen_le_of_eq
      (Env.hctx_movePlaceWith Γ (place_envRead hpl) hwrite rfl (by simp [target, Value.folds])))),
      (by
        simpa [Env.consAnonList] using hanch'.toStored (Env.hctx_frozen_le_of_eq
          (Env.hctx_movePlaceWith Γ (place_envRead hpl) hwrite rfl (by simp [target,
          Value.folds]))))⟩, ?_,
    hacyc.borrow_mutable hpl.read_at_output hfresh hwrite hwfResult.toWellFormed,
    (by simpa [Env.consAnonList] using hhw'), hpin', hlinks', hfks',
    Env.OuterRevealedCovered.movePlaceWith_hctx horc hpl hclosed hwrite
      (Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl rfl) hWmv,
    Env.AnchorsContained.writePush (show Env.AnchorsContained Γ Ω from hac) (place_envRead hpl)
      hwrite trivial (fun _ _ => trivial)
      ⟨EnvRead.anchorsDead_of_hiddenWf hhw (place_envRead hpl)
          (BC.PathElems.bot_not_mem_toLLBCA Pi),
        (place_envRead hpl).anchorsContained (show Env.AnchorsContained Γ Ω from hac)⟩
      (Env.mem_hidden_movePlace (place_envRead hpl) hwrite rfl rfl)
      (List.sublist_append_right _ _).subperm,
    Env.HiddenPinned2W.ofReal hp2T,
    Env.AnchorsAcyclicW.ofReal (haa.writePush (place_envRead hpl) hwrite
      (fun q hq => by simpa [target, Value.anchorList, Value.folds] using hq)),
      Env.FrozenKillSteps2W.ofReal (hf2.rvMutBorrow (β := β) (place_envRead hpl) hwrite hvisπ
        (fun hm => hhw.not_live α hm hα) hpin),
      by
        have hup₀ : Env.UpWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinvK.upWf
        have hU' : Ω'.upConstraints = Ω.upConstraints := by
          cases hwrite with | base _ _ hΩ => subst hΩ; rfl
        have hto' : Ω'.toBC = Ω_r' := envWrite_toBC hpl hacc hwrite hwr
          (by simp only [Value.toBC, latestFuture]; rfl) hclosed hmut hup
        refine ⟨fun c hc => ?_, fun c hc γ hle x v hb => ?_, fun γ hγ c hc hr => ?_⟩
        · have hc' : c ∈ Ω.upConstraints := by simpa only [Env.upConstraints_consAnonList, hU'] using hc
          exact ⟨List.mem_toFinset.mpr ((hHT c.shorter).mpr (List.mem_toFinset.mp (hup₀.1 c hc').1)),
            (hup₀.1 c hc').2⟩
        · have hc' : c ∈ Ω.upConstraints := by simpa only [Env.upConstraints_consAnonList, hU'] using hc
          rw [Env.consAnonList_cons, Env.consAnonList_nil, Env.bindings_consAnon, List.mem_cons] at hb
          rcases hb with hne | hb
          · cases hne
          · rw [Env.bindings_eq_curFrame_append, List.mem_append] at hb
            rcases hb with hcur | hout
            · refine hup_r' c hc' γ hle x v.toBC ?_
              rw [← hto']
              simp only [Env.toBC, bindingsToBC, List.mem_filterMap]
              exact ⟨(BC.Binder.named x, v), hcur, rfl⟩
            · rw [← Env.outFrames_bindings, Env.outFrames_write_place hpl hclosed hwrite] at hout
              exact hup₀.2.1 c hc' γ hle x v (Env.mem_bindings_of_mem_outFrames hout)
        · have hc' : c ∈ Ω.upConstraints := by simpa only [Env.upConstraints_consAnonList, hU'] using hc
          exact hup₀.2.2 γ hγ c hc' (Env.reach_mono_of_anchors (Finset.Subset.refl _)
            (fun q hq => by simpa only [Env.consAnonList_nil] using (hAT q).mp hq) hr)⟩
  have hmove :
        Env.ClosedCycles (Env.consAnon v_c Ω') :=
      Env.ClosedCycles.movePlace hclosed hpl hwrite
        Value.ClosedCycles.mutLoan
  exact Env.ClosedCycles.consAnon (w := target)
    hmove.tail_consAnon
    (Value.ClosedCycles.mutBorrow hmove.head_consAnon)

/-- A shared loan node is not its own child. -/
theorem Value.shrLoan_ne_self_pk {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {m : Value} :
    Value.shrLoan vis ℓ α m ≠ m := by
  intro h
  have := congrArg sizeOf h
  simp at this

/-- A hiding-chain fold read in a smaller anchor chain. -/
theorem Value.InsideFoldedHidingChainAlong.chainMono_pk {E E' : Env} {root : Value}
    {P : PathElems} {a : Lifetime} (h : root.InsideFoldedHidingChainAlong E P a)
    (hC : Env.chain E a ⊆ Env.chain E' a) : root.InsideFoldedHidingChainAlong E' P a := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩ := h
  exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη.imp id fun ⟨η, hm, hc⟩ => ⟨η, hm, hC hc⟩⟩

/-- **A promise landing of a borrow's content corresponds forward across a shared loan node
    inserted in the content** (round m9). -/
theorem Value.PromiseLanded.slContent_pk {E E' : Env} {root root' w₀ w m : Value}
    {S R X₀ X : PathElems} {τ_p : BC.Ty} {a : Lifetime} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} (hr : Read w₀ R m) (hw : Write w₀ R (.shrLoan vis ℓ α m) w)
    (hX : PathElems.ShiftTuD R X₀ X)
    (hfold : root.InsideFoldedHidingChainAlong E (S ++ .deref :: X₀) a →
      root'.InsideFoldedHidingChainAlong E' (S ++ .deref :: X) a)
    (h : Value.PromiseLanded D E root S w₀ τ_p X₀ a) :
    Value.PromiseLanded D E' root' S w τ_p X a := by
  rcases h with ⟨S₁, S₂, B, rfl, hwk⟩ | hns | hbb | harl | hfc
  · obtain ⟨S₁', hS₁, hpre⟩ := hX.prefix_tuD (F := S₁) (by simp)
    obtain ⟨S₂', rfl⟩ := hpre
    exact .inl ⟨S₁', S₂', B, rfl, hwk.slFwd_tuD hr hw hS₁ fun _ => .inr rfl⟩
  · exact .inr (.inl fun hs => hns (hs.slBack_tuD hr hw hX))
  · exact .inr (.inr (.inl (hbb.slFwd_tuD hr hw hX)))
  · exact .inr (.inr (.inr (.inl (harl.slFwd_tuD hr hw hX))))
  · exact .inr (.inr (.inr (.inr (hfold hfc))))

/-- **`promise_landed` across the insertion of a shared loan node at any binding**, an anonymous
    value pushed (round m9; the promise twin of `Env.LoansLanded.slIns_tuD`): a borrow of the
    wrapped binding below the inserted node, or off it, is the old binding's at the corresponding
    path with the same content; one above it has the inserted node in its content
    (`Value.PromiseLanded.slContent_pk`). -/
theorem Env.PromiseLandedInv.slIns_pk {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {root new m u : Value}
    {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : Env.PromiseLandedInv D Γ Ω) (hl : Ω.lookup i = some root) (hr : Read root Q m)
    (hw : Write root Q (.shrLoan vis ℓ α m) new)
    (hH : ∀ a, a ∈ (Env.consAnon u (Ω.update i new)).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u (Ω.update i new)).anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedInv D Γ (Env.consAnon u (Ω.update i new)) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Env.consAnon u (Ω.update i new)) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r S ℓ' α₀ α' τ0 τ w X a hb hrS hsub hexp hlX ha
  cases j with
  | zero => simp at hb
  | succ j =>
  simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
  have hsub₀ : Env.PromiseSubject Γ Ω j α₀ α' := by
    rcases hsub with hh | ⟨hj, hl'⟩
    · rcases hh with hh | ⟨c, hc, hch⟩
      · exact .inl (.inl ((hH _).mp hh))
      · exact .inl (.inr ⟨c, hc, (hH _).mp hch⟩)
    · refine .inr ⟨?_, hl'⟩
      simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hj
      omega
  have ha₀ : a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ a ∉ Γ.frozen) := by
    rcases ha with ha | ⟨hj, hf⟩
    · exact .inl ((hH a).mp ha)
    · refine .inr ⟨?_, hf⟩
      simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hj
      omega
  by_cases hji : j = i
  swap
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r S ℓ' α₀ α' τ0 τ w X a hb hrS hsub₀ hexp hlX ha₀).of_chain (hC a)
  subst hji
  rw [hbind, List.getElem?_set_self hlt] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  have hww := Write.reverse_tuD hw hr
  by_cases hQS : Q <+: S
  · /- Below the inserted node: the borrow is the old one at the unshifted path. -/
    obtain ⟨T, rfl⟩ := hQS
    cases T with
    | nil =>
        exact absurd (Read.det (by simpa using hrS) hw.readback) (by simp)
    | cons e T =>
        obtain ⟨n, hn, hT⟩ := Read.split hrS
        obtain rfl := Read.det hn hw.readback
        obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hT
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            have hr₀ : Read r₀ (Q ++ T) (.mutBorrow ℓ' α₀ α' τ0 τ w) :=
              (Read.slThru_iff_tuD hr hw).mpr (hw.readback.append (Read.cons_iff.mpr ⟨_, rfl, hrc⟩))
            have hP : PathElems.ShiftTuD Q (Q ++ T) (Q ++ .loan :: T) := .thru T
            have hexp₀ : r₀.ExposedMB D (Q ++ T) :=
              ⟨hexp.1.slBack_tuD hr hw hP, fun hb => hexp.2.1 (hb.slFwd_tuD hr hw hP),
                fun hi => hexp.2.2 (hi.slFwd_tuD hr hw hP)⟩
            rcases h j x' r₀ _ ℓ' α₀ α' τ0 τ w X a hget hr₀ hsub₀ hexp₀ hlX ha₀ with
              hc | hns | hbb | harl | hfc
            · exact .inl hc
            · exact .inr (.inl hns)
            · exact .inr (.inr (.inl hbb))
            · exact .inr (.inr (.inr (.inl harl)))
            · refine .inr (.inr (.inr (.inr ?_)))
              have hP' : PathElems.ShiftTuD Q (Q ++ (T ++ .deref :: X))
                  (Q ++ .loan :: (T ++ .deref :: X)) := .thru _
              simpa using (Value.InsideFoldedHidingChainAlong.slFwd_tuD hr hw
                (by simpa using hfc) hP').chainMono_pk (hC a)
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  · have hPo : PathElems.ShiftTuD Q S S := .out (PathElems.not_thru_of_not_prefix_tuD hQS)
    obtain ⟨n', hn', hk⟩ := Write.read_not_below_tuD hww hrS hQS
    have hexp₀ : r₀.ExposedMB D S :=
      ⟨hexp.1.slBack_tuD hr hw hPo, fun hb => hexp.2.1 (hb.slFwd_tuD hr hw hPo),
        fun hi => hexp.2.2 (hi.slFwd_tuD hr hw hPo)⟩
    rcases hk with rfl | ⟨Z, hQZ, hZ, hwZ⟩
    · /- Off the inserted node: same borrow, same content. -/
      have hL := h j x' r₀ S ℓ' α₀ α' τ0 τ w X a hget hn' hsub₀ hexp₀ hlX ha₀
      rcases hL with hc | hns | hbb | harl | hfc
      · exact .inl hc
      · exact .inr (.inl hns)
      · exact .inr (.inr (.inl hbb))
      · exact .inr (.inr (.inr (.inl harl)))
      · refine .inr (.inr (.inr (.inr ?_)))
        by_cases hQ' : Q <+: S ++ .deref :: X
        · exfalso
          rcases List.prefix_or_prefix_of_prefix hQ' (List.prefix_append S (.deref :: X)) with
            hQS' | hSQ
          · exact hQS hQS'
          · obtain ⟨Z', rfl⟩ := hSQ
            obtain ⟨y₁, hy₁, hZ₁⟩ := Read.split hw.readback
            obtain rfl := Read.det hy₁ hrS
            obtain ⟨y₂, hy₂, hZ₂⟩ := Read.split hr
            obtain rfl := Read.det hy₂ hn'
            exact Value.shrLoan_ne_self_pk (Read.det hZ₁ hZ₂)
        · exact (hfc.slFwd_tuD hr hw (.out (PathElems.not_thru_of_not_prefix_tuD hQ'))).chainMono_pk
            (hC a)
    · /- Above the inserted node: its content has the node inserted. -/
      subst hQZ
      cases Z with
      | nil => exact absurd rfl hZ
      | cons e R =>
          obtain ⟨c, c', hc, hwc, rfl⟩ := Write.cons_tuD hwZ
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨y₁, hy₁, hZ₁⟩ := Read.split hw.readback
              obtain rfl := Read.det hy₁ hrS
              obtain ⟨wq, hwq, hRw⟩ := Read.cons_iff.mp hZ₁
              simp only [Value.childAt, Option.some.injEq] at hwq
              subst hwq
              have hR₀ : Read c' R m := hwc.readback
              have hW₀ : Write c' R (.shrLoan vis ℓ α m) w := Write.reverse_tuD hwc hRw
              obtain ⟨X₀, hX, hl₀⟩ := Value.LandSubjectAt.slBack_tuD hR₀ hW₀ hlX
              have hL := h j x' r₀ S ℓ' α₀ α' τ0 τ c' X₀ a hget
                (by simpa [Value.setChildTuD] using hn') hsub₀ hexp₀ hl₀ ha₀
              refine hL.slContent_pk hR₀ hW₀ hX fun hfc => ?_
              have hP' : PathElems.ShiftTuD ((S ++ [.deref]) ++ R) ((S ++ [.deref]) ++ X₀)
                  ((S ++ [.deref]) ++ X) := hX.append_left_tuD _
              simpa using (Value.InsideFoldedHidingChainAlong.slFwd_tuD (by simpa using hr)
                (by simpa using hw) (by simpa using hfc) hP').chainMono_pk (hC a)
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **The stored `promise_landed` across the insertion of a shared loan node at any binding**
    (round m98I; the outer-clause twin of `Env.PromiseLandedInv.slIns_pk`, same proof restricted to
    the bindings below the current frame). -/
theorem Env.PromiseLandedOuter.slIns_m98I {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {root new m u : Value}
    {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : Env.PromiseLandedOuter D Γ Ω) (hl : Ω.lookup i = some root) (hr : Read root Q m)
    (hw : Write root Q (.shrLoan vis ℓ α m) new)
    (hH : ∀ a, a ∈ (Env.consAnon u (Ω.update i new)).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u (Ω.update i new)).anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedOuter D Γ (Env.consAnon u (Ω.update i new)) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Env.consAnon u (Ω.update i new)) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r S ℓ' α₀ α' τ0 τ w X a hb hrS hle hsub hexp hlX ha
  cases j with
  | zero => simp at hb
  | succ j =>
  simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
  have hsub₀ : Env.PromiseSubject Γ Ω j α₀ α' := by
    rcases hsub with hh | ⟨hj, hl'⟩
    · rcases hh with hh | ⟨c, hc, hch⟩
      · exact .inl (.inl ((hH _).mp hh))
      · exact .inl (.inr ⟨c, hc, (hH _).mp hch⟩)
    · refine .inr ⟨?_, hl'⟩
      simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hj
      omega
  have hle₀ : Ω.curFrame.bindings.length ≤ j := by
    simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hle
    omega
  have ha₀ : a ∈ Ω.hidden ∨ a ∉ Γ.frozen := by
    rcases ha with ha | hf
    · exact .inl ((hH a).mp ha)
    · exact .inr hf
  by_cases hji : j = i
  swap
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r S ℓ' α₀ α' τ0 τ w X a hb hrS hle₀ hsub₀ hexp hlX ha₀).of_chain (hC a)
  subst hji
  rw [hbind, List.getElem?_set_self hlt] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  have hww := Write.reverse_tuD hw hr
  by_cases hQS : Q <+: S
  · /- Below the inserted node: the borrow is the old one at the unshifted path. -/
    obtain ⟨T, rfl⟩ := hQS
    cases T with
    | nil =>
        exact absurd (Read.det (by simpa using hrS) hw.readback) (by simp)
    | cons e T =>
        obtain ⟨n, hn, hT⟩ := Read.split hrS
        obtain rfl := Read.det hn hw.readback
        obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hT
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            have hr₀ : Read r₀ (Q ++ T) (.mutBorrow ℓ' α₀ α' τ0 τ w) :=
              (Read.slThru_iff_tuD hr hw).mpr (hw.readback.append (Read.cons_iff.mpr ⟨_, rfl, hrc⟩))
            have hP : PathElems.ShiftTuD Q (Q ++ T) (Q ++ .loan :: T) := .thru T
            have hexp₀ : r₀.ExposedMB D (Q ++ T) :=
              ⟨hexp.1.slBack_tuD hr hw hP, fun hb => hexp.2.1 (hb.slFwd_tuD hr hw hP),
                fun hi => hexp.2.2 (hi.slFwd_tuD hr hw hP)⟩
            rcases h j x' r₀ _ ℓ' α₀ α' τ0 τ w X a hget hr₀ hle₀ hsub₀ hexp₀ hlX ha₀ with
              hc | hns | hbb | harl | hfc
            · exact .inl hc
            · exact .inr (.inl hns)
            · exact .inr (.inr (.inl hbb))
            · exact .inr (.inr (.inr (.inl harl)))
            · refine .inr (.inr (.inr (.inr ?_)))
              have hP' : PathElems.ShiftTuD Q (Q ++ (T ++ .deref :: X))
                  (Q ++ .loan :: (T ++ .deref :: X)) := .thru _
              simpa using (Value.InsideFoldedHidingChainAlong.slFwd_tuD hr hw
                (by simpa using hfc) hP').chainMono_pk (hC a)
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  · have hPo : PathElems.ShiftTuD Q S S := .out (PathElems.not_thru_of_not_prefix_tuD hQS)
    obtain ⟨n', hn', hk⟩ := Write.read_not_below_tuD hww hrS hQS
    have hexp₀ : r₀.ExposedMB D S :=
      ⟨hexp.1.slBack_tuD hr hw hPo, fun hb => hexp.2.1 (hb.slFwd_tuD hr hw hPo),
        fun hi => hexp.2.2 (hi.slFwd_tuD hr hw hPo)⟩
    rcases hk with rfl | ⟨Z, hQZ, hZ, hwZ⟩
    · /- Off the inserted node: same borrow, same content. -/
      have hL := h j x' r₀ S ℓ' α₀ α' τ0 τ w X a hget hn' hle₀ hsub₀ hexp₀ hlX ha₀
      rcases hL with hc | hns | hbb | harl | hfc
      · exact .inl hc
      · exact .inr (.inl hns)
      · exact .inr (.inr (.inl hbb))
      · exact .inr (.inr (.inr (.inl harl)))
      · refine .inr (.inr (.inr (.inr ?_)))
        by_cases hQ' : Q <+: S ++ .deref :: X
        · exfalso
          rcases List.prefix_or_prefix_of_prefix hQ' (List.prefix_append S (.deref :: X)) with
            hQS' | hSQ
          · exact hQS hQS'
          · obtain ⟨Z', rfl⟩ := hSQ
            obtain ⟨y₁, hy₁, hZ₁⟩ := Read.split hw.readback
            obtain rfl := Read.det hy₁ hrS
            obtain ⟨y₂, hy₂, hZ₂⟩ := Read.split hr
            obtain rfl := Read.det hy₂ hn'
            exact Value.shrLoan_ne_self_pk (Read.det hZ₁ hZ₂)
        · exact (hfc.slFwd_tuD hr hw (.out (PathElems.not_thru_of_not_prefix_tuD hQ'))).chainMono_pk
            (hC a)
    · /- Above the inserted node: its content has the node inserted. -/
      subst hQZ
      cases Z with
      | nil => exact absurd rfl hZ
      | cons e R =>
          obtain ⟨c, c', hc, hwc, rfl⟩ := Write.cons_tuD hwZ
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨y₁, hy₁, hZ₁⟩ := Read.split hw.readback
              obtain rfl := Read.det hy₁ hrS
              obtain ⟨wq, hwq, hRw⟩ := Read.cons_iff.mp hZ₁
              simp only [Value.childAt, Option.some.injEq] at hwq
              subst hwq
              have hR₀ : Read c' R m := hwc.readback
              have hW₀ : Write c' R (.shrLoan vis ℓ α m) w := Write.reverse_tuD hwc hRw
              obtain ⟨X₀, hX, hl₀⟩ := Value.LandSubjectAt.slBack_tuD hR₀ hW₀ hlX
              have hL := h j x' r₀ S ℓ' α₀ α' τ0 τ c' X₀ a hget
                (by simpa [Value.setChildTuD] using hn') hle₀ hsub₀ hexp₀ hl₀ ha₀
              refine hL.slContent_pk hR₀ hW₀ hX fun hfc => ?_
              have hP' : PathElems.ShiftTuD ((S ++ [.deref]) ++ R) ((S ++ [.deref]) ++ X₀)
                  ((S ++ [.deref]) ++ X) := hX.append_left_tuD _
              simpa using (Value.InsideFoldedHidingChainAlong.slFwd_tuD (by simpa using hr)
                (by simpa using hw) (by simpa using hfc) hP').chainMono_pk (hC a)
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-! ### Landing along `Env.CyclicSetsEq` (round m12) -/

/-- The soft nodes are kept by the erasure of the cyclic sets, both ways. -/
theorem Value.softNode_eraseCyclicSets_iff_m12 {n : Value} {a : Lifetime} :
    n.eraseCyclicSets.SoftNode a ↔ n.SoftNode a := by
  cases n with
  | resLoan res => cases res <;> simp [Value.eraseCyclicSets, Value.SoftNode]
  | bot o => cases o <;> simp [Value.eraseCyclicSets, Value.SoftNode]
  | deadMutBorrow _ _ _ _ _ o => cases o <;> simp [Value.eraseCyclicSets, Value.SoftNode]
  | deadShrBorrow _ _ _ o => cases o <;> simp [Value.eraseCyclicSets, Value.SoftNode]
  | _ => simp [Value.eraseCyclicSets, Value.SoftNode]

/-- A landing subject of a value is one of any value equal to it up to the cyclic sets. -/
theorem Value.LandSubjectAt.eraseBack_m12 {v r : Value} {P : PathElems} {a : Lifetime}
    (he : v.eraseCyclicSets = r.eraseCyclicSets) (h : r.LandSubjectAt P a) :
    v.LandSubjectAt P a := by
  have hM := Value.nodeMap_eraseCyclicSets_tuD (D := BC.DeclCtx.empty)
  have hH := Value.nodeHeads_eraseCyclicSets_tuD
  obtain ⟨n', hn', hl'⟩ := Value.LandSubjectAt.split_tuD h
  have hrF := hM.read hn'
  rw [← he] at hrF
  obtain ⟨n, hn, hnn⟩ := hM.read_back hrF
  refine Value.LandSubjectAt.of_read_tuD hn ?_
  rcases hl' with hh | hs
  · have hF := hH.loanF n' a hh
    rw [← hnn] at hF
    obtain ⟨a', ha', rfl⟩ := hH.loanB n a hF
    exact .inl ha'
  · obtain ⟨m, hm, hmn⟩ := Value.softLoanAt_iff.mp hs
    cases Read.det hm (.base rfl rfl)
    have : n.SoftNode a := Value.softNode_eraseCyclicSets_iff_m12.mp
      (hnn ▸ Value.softNode_eraseCyclicSets_iff_m12.mpr hmn)
    exact .inr (Value.softLoanAt_iff.mpr ⟨n, .base rfl rfl, this⟩)

/-- A subject of `outer_nf_syn` of a value is one of any value equal to it up to the cyclic sets
    (round m402A; a reserved borrow is kept by the erasure). -/
theorem Value.SubjA_m402A.eraseBack_m402A {v r : Value} {P : PathElems} {a : Lifetime}
    (he : v.eraseCyclicSets = r.eraseCyclicSets) (h : r.SubjA_m402A P a) :
    v.SubjA_m402A P a := by
  rcases h with h | h
  · exact .inl (Value.LandSubjectAt.eraseBack_m12 he h)
  · have hM := Value.nodeMap_eraseCyclicSets_tuD (D := BC.DeclCtx.empty)
    obtain ⟨n', hn', hl'⟩ := h.split
    have hrF := hM.read hn'
    rw [← he] at hrF
    obtain ⟨n, hn, hnn⟩ := hM.read_back hrF
    refine .inr ?_
    obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, rfl, hne⟩ := hl'.nil_cases
    cases n with
    | resBorrow res' ℓ' α₀' α' τ_p' τs' β₀' β' τ_f_0' τ_f' =>
        simp only [Value.eraseCyclicSets, Value.resBorrow.injEq] at hnn
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hnn
        exact ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', hn, hne⟩
    | bot o τ => cases o with | none | some => simp [Value.eraseCyclicSets] at hnn
    | deadMutBorrow _ _ _ _ _ o => cases o with | none | some => simp [Value.eraseCyclicSets] at hnn
    | deadShrBorrow _ _ _ o => cases o with | none | some => simp [Value.eraseCyclicSets] at hnn
    | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
    | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants =>
        simp [Value.eraseCyclicSets] at hnn

/-- **A subject of `outer_nf_syn` of `x'` (a shared loan node inserted) is one of `x`** at the
    unshifted path (round m402A; a reserved borrow has nothing below it). -/
theorem Value.SubjA_m402A.slBack_m402A {x x' m : Value} {W P' : PathElems} {α₀ : Lifetime}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (h : x'.SubjA_m402A P' α₀) :
    ∃ P, PathElems.ShiftTuD W P P' ∧ x.SubjA_m402A P α₀ := by
  rcases h with h | h
  · obtain ⟨P, hP, h₀⟩ := Value.LandSubjectAt.slBack_tuD hr hw h
    exact ⟨P, hP, .inl h₀⟩
  · obtain ⟨n', hn', hs⟩ := h.split
    obtain ⟨res, ℓ', α', τ_p, τs, β₀, β, τ_f_0, τ_f, rfl, hne⟩ := hs.nil_cases
    have hne' : P' ≠ W := by
      rintro rfl
      cases Read.det hn' hw.readback
    obtain ⟨P, hP⟩ := Read.slExists_tuD hw hn'
    obtain ⟨n, hn, hk⟩ := Read.slBack_tuD hr hw hn' hP hne'
    refine ⟨P, hP, .inr ⟨res, ℓ', α', τ_p, τs, β₀, β, τ_f_0, τ_f, ?_, hne⟩⟩
    rcases hk with rfl | ⟨Z, hZ, hwZ⟩
    · exact hn
    · obtain ⟨u, -, hu, -, -⟩ := Write.split (π₀ := Z) (π₁ := [])
        (by rw [List.append_nil]; exact hwZ)
      exact absurd (Value.resBorrow_read_nil_m402A hu) hZ

/-- A landing carries over to a value equal up to the cyclic sets, the chains growing. -/
theorem Value.LandedAt.erase_m12 {E E' : Env} {v r : Value} {P : PathElems} {a : Lifetime}
    (he : v.eraseCyclicSets = r.eraseCyclicSets) (hC : ∀ a, Env.chain E a ⊆ Env.chain E' a)
    (h : v.LandedAt D E P a) : r.LandedAt D E' P a := by
  have hM := Value.nodeMap_eraseCyclicSets_tuD (D := D)
  have hH := Value.nodeHeads_eraseCyclicSets_tuD
  have h₁ := h.map_tuD hM hH (E' := E') (fun a η hη => hC a hη)
  rw [he] at h₁
  exact h₁.map_back_tuD hM hH BC.Ty.tyReflect_id_tuD fun _ hη => hη

/-- **The landing and promise transports along `Env.CyclicSetsEq`** (round m12; the kit the
    enlargement steps of `Environment/EnlargePreserve.lean` take as `Env.CyclicSetsLandingKit`).
    Round m98I: restated on the stored (outer-frame) clauses, the only ones `sim_inv` keeps.
    Round m252B: the member fact `outer_unexposed` too (the exposure pull-back of the promise
    half; the anchor pairs are equal, so the member lifetimes are). -/
theorem Env.cyclicSetsLandingKit_m12 : Env.CyclicSetsLandingKit D := by
  intro Γ Ω Ω' hE
  have hM := Value.nodeMap_eraseCyclicSets_tuD (D := D)
  have hHd := Value.nodeHeads_eraseCyclicSets_tuD
  have hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => by rw [hE.hidden]
  have hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by
    simp only [Env.anchors, hE.folds]
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain Ω' a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hb : ∀ (j : Nat) (b : Binder) (r : Value), Ω'.bindings[j]? = some (b, r) →
      ∃ v, Ω.bindings[j]? = some (b, v) ∧ v.eraseCyclicSets = r.eraseCyclicSets := by
    intro j b r h
    have h1 := congrArg (fun E : Env => E.bindings[j]?) hE
    simp only [Env.eraseCyclicSets_bindings, List.getElem?_map, h, Option.map_some] at h1
    obtain ⟨⟨b', v⟩, hv, he⟩ := Option.map_eq_some_iff.mp h1
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    exact ⟨v, hv, he⟩
  have hcur : ∀ n, Ω'.curFrame.bindings.length ≤ n ↔ Ω.curFrame.bindings.length ≤ n := fun n =>
    (hE.outsideCurFrame_iff ⟨n, []⟩).symm
  refine ⟨fun h j x r P a hbj hl hle hc => ?_, fun h j x r S ℓ a₀ a' τ0 τ w' X a hbj hrS hle hsub
    hexp hl ha => ?_, fun h k π x r ℓ α₀ α τ_p_0 τ_p w ho hbr hr htr hexp => ?_,
    fun h j x r P a hle hbj hs => ?_, fun h j x r P ℓ α₀ α τ_p_0 τ_p w hle hbj hr => ?_⟩
  rotate_left 2
  · /- round m252B: the member fact (depth `0` only) -/
    cases k with
    | succ k =>
        simp only [Env.famAt0_m210C, Nat.add_one_ne_zero, if_false, Finset.notMem_empty,
          false_and, and_false, exists_false, or_false] at htr
    | zero =>
        simp only [Function.iterate_zero, id] at ho hbr
        obtain ⟨v, hv, he⟩ := hb π.pos _ r hbr
        have hrF := hM.read hr
        rw [← he] at hrF
        obtain ⟨n, hn, hnn⟩ := hM.read_back hrF
        simp only [Value.eraseCyclicSets] at hnn
        obtain ⟨w₀, rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets hnn
        have hsp : ∀ P, v.FoldedSpineAlong P ↔ r.FoldedSpineAlong P := fun P => by
          rw [← hM.spine_iff (v := v), ← hM.spine_iff (v := r), he]
        have hexp' : v.ExposedMB D π.projs := by
          refine ⟨(hsp π.projs).mpr hexp.1, fun hbb => hexp.2.1 ?_, fun hi => hexp.2.2 ?_⟩
          · have := hbb.map_tuD hM hHd
            rw [he] at this
            exact this.map_back_tuD hM hHd BC.Ty.tyReflect_id_tuD
          · have := hi.map_tuD hM hHd
            rw [he] at this
            exact this.map_back_tuD hM hHd
        have hML : Env.memLfts_m210C Γ Ω' ⊆ Env.memLfts_m210C Γ Ω :=
          Env.memLfts_m210C_subset_m244B subset_rfl subset_rfl hA
        refine h 0 π x v ℓ α₀ α τ_p_0 τ_p w₀ ((hE.outsideCurFrame_iff π).mpr ho) hv hn ?_ hexp'
        simp only [Env.famAt0_m210C, if_true] at htr ⊢
        rcases htr with ⟨h₀, h₀'⟩ | ⟨a, ha, h₁, h₁'⟩
        · exact .inl ⟨hML h₀, h₀'⟩
        · exact .inr ⟨a, ha, hML h₁, h₁'⟩
  · /- round m354A: `outer_nf_syn` (syntactic: spines, activated content and folds are kept by
       the node map) -/
    obtain ⟨v, hv, he⟩ := hb j _ r hbj
    have hs' : (v.LandSubjectAt P a ∧ a ∉ Γ.frozen) ∨
        (v.RbNeAt_m402A P a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ Ω) := by
      rcases hs with ⟨hl, hf⟩ | ⟨hr, hf, hfrz⟩
      · exact .inl ⟨Value.LandSubjectAt.eraseBack_m12 he hl, hf⟩
      · refine .inr ⟨?_, hf, ?_⟩
        · obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hrb, hne⟩ := hr
          have hrF := hM.read hrb
          rw [← he] at hrF
          obtain ⟨m, hm, hme⟩ := hM.read_back hrF
          cases m with
          | resBorrow res' ℓ' α₀' α' τ_p' τs' β₀' β' τ_f_0' τ_f' =>
              simp only [Value.eraseCyclicSets, Value.resBorrow.injEq] at hme
              obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hme
              exact ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', hm, hne⟩
          | bot o τ => cases o with | none | some => simp [Value.eraseCyclicSets] at hme
          | deadMutBorrow _ _ _ _ _ o => cases o with | none | some => simp [Value.eraseCyclicSets] at hme
          | deadShrBorrow _ _ _ o => cases o with | none | some => simp [Value.eraseCyclicSets] at hme
          | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
          | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
          | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
          | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants =>
              simp [Value.eraseCyclicSets] at hme
        · intro hfr
          exact hfrz (Env.reach_mono_of_anchors subset_rfl (fun p hp => (hA p).mpr hp) hfr)
    rcases h j x v P a ((hcur j).mp hle) hv hs' with
      hns | hfc
    · refine .inl fun hs => hns ?_
      rw [← hM.spine_iff (v := v), he, hM.spine_iff]
      exact hs
    · refine .inr ?_
      have := hfc.map_tuD hM hHd (E' := Ω') (fun a η hη => hC a hη)
      rw [he] at this
      exact this.map_back_tuD hM hHd fun _ hη => hη
  · /- round m367B: `outer_mb_syn` (likewise; `frz` is kept with the anchor pairs) -/
    obtain ⟨v, hv, he⟩ := hb j _ r hbj
    have hrF := hM.read hr
    rw [← he] at hrF
    obtain ⟨n, hn, hnn⟩ := hM.read_back hrF
    simp only [Value.eraseCyclicSets] at hnn
    obtain ⟨w₀, rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets hnn
    have h' := h j x v P ℓ α₀ α τ_p_0 τ_p w₀ ((hcur j).mp hle) hv hn
    refine ⟨fun hf hfrz => ?_, fun a ha hf hfrz => ?_⟩
    · rcases h'.1 hf (fun hm => hfrz (Env.frz_sub_of_iff_m367B subset_rfl hA hm)) with hns | hfc
      · refine .inl fun hs => hns ?_
        rw [← hM.spine_iff (v := v), he, hM.spine_iff]
        exact hs
      · refine .inr ?_
        have := hfc.map_tuD hM hHd (E' := Ω') (fun a η hη => hC a hη)
        rw [he] at this
        exact this.map_back_tuD hM hHd fun _ hη => hη
    · rcases h'.2 a ha hf (fun hm => hfrz (Env.frz_sub_of_iff_m367B subset_rfl hA hm)) with
        hns | hfc
      · refine .inl fun hs => hns ?_
        rw [← hM.spine_iff (v := v), he, hM.spine_iff]
        exact hs
      · refine .inr ?_
        have := hfc.map_tuD hM hHd (E' := Ω') (fun a η hη => hC a hη)
        rw [he] at this
        exact this.map_back_tuD hM hHd fun _ hη => hη
  · obtain ⟨v, hv, he⟩ := hb j _ r hbj
    have hc' : a ∈ Ω.hidden ∨ a ∉ Γ.frozen := by
      rcases hc with hc | hf
      · exact .inl ((hH a).mp hc)
      · exact .inr hf
    exact (h j x v P a hv (Value.LandSubjectAt.eraseBack_m12 he hl) ((hcur j).mp hle)
      hc').erase_m12 he hC
  · obtain ⟨v, hv, he⟩ := hb j _ r hbj
    have hrF := hM.read hrS
    rw [← he] at hrF
    obtain ⟨n, hn, hnn⟩ := hM.read_back hrF
    simp only [Value.eraseCyclicSets] at hnn
    obtain ⟨w₀, rfl, hw₀⟩ := Value.eq_mutBorrow_of_eraseCyclicSets hnn
    have hsub' : Env.PromiseSubject Γ Ω j a₀ a' := by
      rcases hsub with hh | ⟨hj, hl'⟩
      · rcases hh with hh | ⟨c, hc, hch⟩
        · exact .inl (.inl ((hH _).mp hh))
        · exact .inl (.inr ⟨c, hc, (hH _).mp hch⟩)
      · exact .inr ⟨(hcur j).mp hj, hl'⟩
    have hsp : ∀ P, v.FoldedSpineAlong P ↔ r.FoldedSpineAlong P := fun P => by
      rw [← hM.spine_iff (v := v), ← hM.spine_iff (v := r), he]
    have hexp' : v.ExposedMB D S := by
      refine ⟨(hsp S).mpr hexp.1, fun hbb => hexp.2.1 ?_, fun hi => hexp.2.2 ?_⟩
      · have := hbb.map_tuD hM hHd
        rw [he] at this
        exact this.map_back_tuD hM hHd BC.Ty.tyReflect_id_tuD
      · have := hi.map_tuD hM hHd
        rw [he] at this
        exact this.map_back_tuD hM hHd
    have ha' : a ∈ Ω.hidden ∨ a ∉ Γ.frozen := by
      rcases ha with ha | hf
      · exact .inl ((hH a).mp ha)
      · exact .inr hf
    have hwsp : ∀ P, w₀.FoldedSpineAlong P ↔ w'.FoldedSpineAlong P := fun P => by
      rw [← hM.spine_iff (v := w₀), ← hM.spine_iff (v := w'), hw₀]
    rcases h j x v S ℓ a₀ a' τ0 τ w₀ X a hv hn ((hcur j).mp hle) hsub' hexp'
        (Value.LandSubjectAt.eraseBack_m12 hw₀ hl) ha' with
      ⟨S₁, S₂, B, rfl, hwk⟩ | hns | hbb | harl | hfc
    · have h₁ := hwk.map_tuD hM
      rw [hw₀] at h₁
      obtain ⟨u, hu, hue⟩ := h₁.map_back_tuD hM (.inr BC.Ty.tyReflect_id_tuD) rfl rfl
      subst hue
      exact .inl ⟨S₁, S₂, B, rfl, hu⟩
    · exact .inr (.inl fun hs => hns ((hwsp X).mpr hs))
    · refine .inr (.inr (.inl ?_))
      have := hbb.map_tuD hM hHd
      rw [hw₀] at this
      exact this.map_back_tuD hM hHd BC.Ty.tyReflect_id_tuD
    · refine .inr (.inr (.inr (.inl ?_)))
      have := harl.map_tuD hM hHd
      rw [hw₀] at this
      exact this.map_back_tuD hM hHd
    · refine .inr (.inr (.inr (.inr ?_)))
      have := hfc.map_tuD hM hHd (E' := Ω') (fun a η hη => hC a hη)
      rw [he] at this
      exact this.map_back_tuD hM hHd fun _ hη => hη

/-- `held_promise_landed` of a single held value with no mutable borrow (round m9). -/
theorem Env.HeldPromiseLanded.single_noMB_pk {Ω : Env} {out : Value}
    (hout : ∀ S ℓ α₀ α τ_p_0 τ_p w, ¬ Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.HeldPromiseLanded D [out] Ω := by
  intro k v S ℓ α₀ α τ_p_0 τ_p w X a hk hr _ _ _ _
  cases k with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact absurd hr (hout _ _ _ _ _ _ _)
  | succ k => simp at hk

/-- Deep below ⊥ of a value read at a folded spine of the root is deep below ⊥ of the root. -/
theorem Value.BelowBotD.under_m11 {root v : Value} {Q S : PathElems} (hr : Read root Q v)
    (hQ : root.FoldedSpineAlong Q) (h : v.BelowBotD D S) : root.BelowBotD D (Q ++ S) := by
  obtain ⟨Q', x, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  exact ⟨Q ++ Q', x, τ, S₁, S₂, A, by simp, hanc.under_tuD hr hQ, hst⟩

/-- Activated content of a value read in the root is activated content of the root. -/
theorem Value.InArlArbContent.under_m11 {root v : Value} {Q S : PathElems} (hr : Read root Q v)
    (h : v.InArlArbContent S) : root.InArlArbContent (Q ++ S) := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  exact ⟨Q ++ Q₀, R, u, by simp, hr.append hru, hu⟩

/-- **The descent below a borrow on a mutable place path**: from the root's descent along
    `S ++ deref :: R`, the borrow's content `w₀` descends along `R` (for the three implications). -/
theorem Value.MutDescentPk.content_m11 {root m w₀ : Value} {S R : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hd : Value.MutDescentPk D root (S ++ .deref :: R) m)
    (hrS : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀)) :
    (∀ Y, w₀.BelowBotD D (R ++ Y) → m.BelowBotD D Y) ∧
    (∀ Y, w₀.InArlArbContent (R ++ Y) → m.InArlArbContent Y) ∧
    (∀ E Y a, w₀.InsideFoldedHidingChainAlong E (R ++ Y) a → m.InsideFoldedHidingChainAlong E Y a) := by
  have hrw : Read root (S ++ [.deref]) w₀ := hrS.mutBorrow_content_pk
  have hsp : root.FoldedSpineAlong (S ++ [.deref]) :=
    Value.FoldedSpineAlong.of_append_tuD (B := R) (by simpa using (hd.1 []).mpr trivial)
  refine ⟨fun Y hb => hd.2.1 Y (by simpa using hb.under_m11 hrw hsp),
    fun Y hi => hd.2.2.1 Y (by simpa using hi.under_m11 hrw),
    fun E Y a hi => hd.2.2.2 E Y a (by simpa using hi.under_pk hrw (fun _ _ h => h))⟩

/-- A reservation is not its own content. -/
theorem Value.resLoan_ne_self_m11 {res : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {vis : Bool} {τs : List BC.Ty} {m : Value} :
    Value.resLoan res ℓ α₀ α τ_p m vis β₀ β τ_f τs ≠ m := by
  intro h
  have := congrArg sizeOf h
  simp at this
  omega

/-- The BC view of a fresh visible reserved loan adds only lifetimes of `Γ` to its content's. -/
private theorem resLoan_toBC_lifetimes_sub {Γ : LftCtx} {ℓ : LoanId} {α β : Lifetime}
    {τ_p τ_f : BC.Ty} {v : Value} (hα : LftLive Γ α) (hβ : LftLive Γ β)
    (hτp : τ_p.ValidLifetimes Γ) (hτf : τ_f.ValidLifetimes Γ) :
    ∀ a ∈ (Value.resLoan true ℓ α (some α) τ_p v true β β τ_f []).toBC.lifetimes,
      a ∈ Γ.lifetimes ∨ a ∈ v.toBC.lifetimes := by
  intro a ha
  simp only [Value.toBC, latestFuture, BC.Ty.lifetimes, Finset.mem_union] at ha
  rcases ha with (((ha | ha) | ha) | ha) | ha
  · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
    subst ha
    exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hα)
  · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ (BC.Ty.ValidLifetimes.live_of_mem τ_p hτp ha))
  · exact Or.inr ha
  · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
    subst ha
    exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hβ)
  · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ (BC.Ty.ValidLifetimes.live_of_mem τ_f hτf ha))

theorem rvResBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_p τ_c τ_f : BC.Ty} {π : BC.Path} {α β : Lifetime} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .mut τ_c π)
    (hα : LftLive Γ α) (hβ : LftLive Γ β) (hab : BC.LftLe Γ (some α) (some β))
    (hpc : BC.Compat D τ_p τ_c) (hpf : BC.Compat D τ_p τ_f)
    (halp : τ_p.ValidLifetimes Γ) (half : τ_f.ValidLifetimes Γ)
    (hwr : BC.Env.Write Ω.toBC π (.resLoan (some α) τ_p τ_c (some β) τ_f) Ω_r')
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) :
    RvSim D Δ Γ Ω (.resBorrow p) (.resBorrow (some α) τ_p (some β) τ_f) Ω_r' := by
  have hvf₀ : Env.VarPayloadsFrozen Γ Ω := hinv.varFrozen.of_consAnonList (vs := [])
  have haa : Env.AnchorsAcyclic Ω := hinv.anchorsAcyclic.real
  have hf2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := hinv.fks2
  have hp2 : Env.HiddenPinned2W Γ Ω := hinv.hiddenPinned2
  have hkS : Env.SimKitB D Δ Γ Ω := hinv.kitB
  have hdoS := hinv.deadFormsOuter
  have hinvK := hinv
  obtain ⟨⟨hwfHeld, hanon, hfrozen, hanch⟩, hclosed, hacyc, hhwHeld, hpin, hlinks, hfks, horc, hac⟩ := hinv
  replace hfrozen := hfrozen.stored
  replace hanch := hanch.stored
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hhwHeld
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hwfHeld
  have hcp : τ_p.Closed := (hpc.closed_iff hwf.declsWf).mpr (access_toBC_closed hwf hacc)
  have hwp : BC.Ty.WellFormed D Δ.toBC τ_p :=
    ((BC.Compat.wellFormedL_iff hwf.declsWf hpc hcp).mpr
      (access_toBC_wellFormed hwf hacc)).toWF hcp
  have hwfF : BC.Ty.WellFormed D Δ.toBC τ_f := hpf.wf_fwd hwf.declsWf hwp
  obtain ⟨i, Pi⟩ := π
  obtain ⟨current, i_l, hpl, hto, hal, hup, hmut⟩ :=
    access_toBC_mut_supported hwf hhw hclosed hacc
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := hhw.not_live
  have hc : current.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
    hmut.wellFormed hwf.bindingsWf hpl.read_at_output
  have habE : BC.LftLe (Env.hctx Γ Ω) (some α) (some β) :=
    BC.LftLe.hctx_of_not_hidden hX hab (fun a ha hm => by cases ha; exact hX _ hm hα)
  have hvalE : ∀ {τ : BC.Ty}, τ.ValidLifetimes Γ → τ.ValidLifetimes (Env.hctx Γ Ω) :=
    fun h => BC.Ty.ValidLifetimes.hctx h
  have hpc' : BC.Compat D τ_p current.toBC := by simpa only [hto] using hpc
  have hwpL := hwp.toL
  have hwfFL := (BC.Compat.wellFormedL_iff hwf.declsWf hpf hwp.closed).mp hwpL
  obtain ⟨ℓ, hfreshSet⟩ := exists_freshLoanSet Ω.loanSet
  have hfresh : Ω.FreshLoan ℓ := by
    simpa only [Env.FreshLoan, Env.loanSet, List.mem_toFinset] using hfreshSet
  let loan := Value.resLoan true ℓ α (some α) τ_p current true β β τ_f []
  let target := Value.resBorrow true ℓ α α τ_p [] β (some β) τ_f τ_f
  have hloanWf : loan.WellFormed D Δ (Env.hctx Γ Ω) ∅ := by
    simp only [loan, Value.WellFormed]
    exact ⟨.refl, .refl, habE, (by simpa using hc), hpc'.symm, hpf,
      trivial, (by intro he; cases he), (by intro he; cases he), hwp, hwfF, by simp⟩
  have htargetWf : target.WellFormed D Δ (Env.hctx Γ Ω) ∅ := by
    simp only [target, Value.WellFormed, latestFuture]
    exact ⟨.refl, .refl, habE, (by simp), trivial, hpf, .refl, hwp, hwfF, by simp⟩
  have hαE := BC.LftLive.hctx (Ω := Ω) hα
  have hβE := BC.LftLive.hctx (Ω := Ω) hβ
  replace hal := Value.AllValidLifetimes.hctx_iff.mpr hal
  have hloanLive : loan.AllValidLifetimes (Env.hctx Γ Ω) := by
    simp only [loan, Value.AllValidLifetimes]
    exact ⟨hαE, BC.LftValid_some.mpr hαE, hβE, BC.LftValid_some.mpr hβE, hal, hvalE halp,
      hvalE half, by simp⟩
  have htargetLive : target.AllValidLifetimes (Env.hctx Γ Ω) := by
    simp only [target, Value.AllValidLifetimes]
    exact ⟨hαE, hαE, hβE, BC.LftValid_some.mpr hβE, hvalE halp, hvalE half, hvalE half,
      by simp⟩
  obtain ⟨Ω', hwrite⟩ := writeExists_of_place hpl loan
  obtain ⟨root, hlook⟩ : ∃ root, Ω.lookup i_l = some root := by
    cases hpl.read_at_output with
    | base hl hr => exact ⟨_, hl⟩
  have hwfResult : Env.WellFormedAndLive D Δ Γ (Env.consAnon target Ω') :=
    wf_reservedBorrow_relocate hwf hlook (hmut root hlook) hwrite
      hloanWf htargetWf (Value.AllValidLifetimes.hctx_iff.mp hloanLive)
      (Value.AllValidLifetimes.hctx_iff.mp htargetLive) hfreshSet
      (BC.PathElems.bot_not_mem_toLLBCA Pi) (hup root hlook)
  have heval : EvalRv D Δ Γ Ω (.resBorrow p) target Ω' :=
    .resBorrow rfl hpl hfresh hα hβ hab hpc' hpf halp half hwrite rfl
  have hloanClosed : loan.ClosedCycles :=
    Value.ClosedCycles.resLoan (hpl.closedCycles hclosed)
  have hclosed' := hclosed.envWrite hwrite hloanClosed (hpl.cycleFreePath hclosed)
  have hfrozen₀ : Env.OuterFramesFrozen (Env.hctx Γ Ω) Ω := by
    simpa [Env.consAnonList] using hfrozen
  have hanch₀ : Env.OuterAnchAtP_m160A (Env.hctx Γ Ω).frozen Ω := by
    simpa [Env.consAnonList] using hanch
  have hhidΩ' : Ω'.hidden = Ω.hidden :=
    EnvWrite.hidden_eq hwrite (place_envRead hpl) (by simp only [loan, Value.hidden])
  have hfrozen' : Env.OuterFramesFrozen (Env.hctx Γ Ω) (Env.consAnon target Ω') :=
    hfrozen₀.of_outFrames (fun q hq => by
      rw [show (Env.consAnon target Ω').outFrames = Ω'.outFrames from
        Env.outFrames_consAnonList [target] Ω', Env.outFrames_write_place hpl hclosed hwrite] at hq
      exact hq)
  have hanch' : Env.OuterAnchAtP_m160A (Env.hctx Γ Ω).frozen (Env.consAnon target Ω') :=
    hanch₀.of_outFrames (fun q hq => by
      rw [show (Env.consAnon target Ω').outFrames = Ω'.outFrames from
        Env.outFrames_consAnonList [target] Ω', Env.outFrames_write_place hpl hclosed hwrite] at hq
      exact hq)
  have hhw' : Env.HiddenWf Γ (Env.consAnon target Ω') :=
    hhw.writePlace_selfref (place_envRead hpl) (hpl.cycleFreePath hclosed)
      (BC.PathElems.bot_not_mem_toLLBCA Pi) hwrite
      (by simp only [loan, target, Value.hidden, List.append_nil, List.Perm.refl])
      (fun h => ⟨h, trivial⟩) (resLoan_toBC_lifetimes_sub hα hβ halp half)
  have hWres : Env.hctx Γ (Env.consAnon target Ω') = Env.hctx Γ Ω :=
    id ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
      (EnvWrite.hctx_eq hwrite (place_envRead hpl) (by simp [loan, Value.folds])))
  have hselfRes := Env.selfrefFields_rvResBorrow (place_envRead hpl) hwrite
    (Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl hclosed) hmut hup
      (BC.PathElems.bot_not_mem_toLLBCA Pi))
    (fun hm => hhw.not_live α hm hα) (fun hm => hhw.not_live β hm hβ) ⟨hpin, hlinks, hfks⟩
  have hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList [target] Ω') :=
    (hvf₀.write hwrite (BC.PathElems.var_not_mem_toLLBCA Pi)
      (fun w hw => hvf₀.read (place_envRead hpl) w (by simpa [loan, Call.varPayloads] using hw))).consAnon
      (by simp [target, Call.varPayloads])
  have hHres : ∀ a, a ∈ (Env.consAnon target Ω').hidden ↔ a ∈ Ω.hidden := fun a => by
    simp only [Env.hidden_consAnon, hhidΩ', target, Value.hidden, List.nil_append]
  have hAres := hwrite.anchors_mem_iff_push (w := target) (place_envRead hpl)
    (by simp [loan, Value.anchorList, Value.folds]) (by simp [target, Value.anchorList, Value.folds])
  have hp2T := hp2.wrapPush (E := .loan) (place_envRead hpl) hwrite
    (fun e d h => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [loan, Value.childAt])
    (by simp [loan, Value.childAt]) (fun _ _ _ _ _ _ h => by simp [loan] at h)
    (fun a => by simp only [Env.hidden_consAnon, hhidΩ', target, Value.hidden, List.nil_append])
    hAres
  have hkT : Env.SimKitB D Δ Γ (Env.consAnon target Ω') :=
    hkS.wrapPlacePush (place_envRead hpl) hwrite
      (Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl hclosed) hmut hup
        (BC.PathElems.bot_not_mem_toLLBCA Pi)) hHres hAres
      (e₀ := .loan) ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [loan, Value.childAt, eq_comm], rfl⟩
      (fun _ _ _ _ _ _ _ h => by simp [loan] at h) (fun _ _ _ _ _ _ _ _ h => by simp [loan] at h)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ _ h => by simp [target] at h)
      (fun _ _ _ _ _ _ _ _ h => by simp [target] at h)
  /- The kit of the target (no bridge): the reserved loan wraps the place's value in place and the
     held reserved borrow is a leaf (`Env.e2Corr_envWrapPlaceHead_w2`). -/
  have hU' : Ω'.upConstraints = Ω.upConstraints := by
    cases hwrite with | base _ _ hΩ => subst hΩ; rfl
  have hkhT : Env.SimKitH D Δ Γ [target] Ω' :=
    Env.SimKitH.of_relocate hdoS (held := []) (held' := [target]) hkT hHres hAres
      (Env.e2Corr_envWrapPlaceHead_w2 hwrite
        (Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl hclosed) hmut hup
          (BC.PathElems.bot_not_mem_toLLBCA Pi)) (place_envRead hpl)
        (Env.lt_curFrame_length_of_findVarPos (Place.findVarPos_of_closed hpl hclosed))
        (e₀ := .loan) ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [loan, Value.childAt, eq_comm], rfl⟩
        (fun _ _ _ _ _ h => by simp [loan] at h)
        (fun S ℓ' α₀ τ_p_0 τ_p' w => Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ h => by simp [target] at h) S ℓ' α₀ none τ_p_0 τ_p' w)
        (Env.chain_congr_perm hHres hAres))
      (by simp [hU'])
  /- F‴ₕ (round m208A): the place's value is wrapped in place, the pushed borrow is a leaf. -/
  have hfvaT : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [target] Ω') := by
    have hA' : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors :=
      hwrite.anchors_mem_iff (place_envRead hpl) (by simp [loan, Value.anchorList, Value.folds])
    have hch' : ∀ α₀, Env.chain Ω' α₀ = Env.chain Ω α₀ :=
      Env.chain_congr_perm (fun a => by rw [hhidΩ']) hA'
    exact (show Env.FksViewHidUnprot_m112D D Δ Γ Ω by
        simpa only [Env.consAnonList_nil] using hinvK.fksViewHidUnprot).of_corr_m208A
      (by simpa only [Env.consAnonList_nil] using hinvK.hiddenPinned) hhw hHres hAres
      (Env.FksCorr_m208A.trans
        (Env.fksCorrV_push_m208A (X := Ω') (h' := target)
          (fun S ℓ' α₀ a τ_p_0 τ_p' w h => absurd h (Read.no_mutBorrow_of_leaf
            (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ h => by simp [target] at h) S ℓ' α₀ (some a) τ_p_0 τ_p' w))
          (fun α₀ => (Env.chain_congr_perm hHres hAres α₀).trans (hch' α₀).symm))
        (Env.fksCorr_envWritePlace_m208A hwrite (Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl hclosed) hmut hup
            (BC.PathElems.bot_not_mem_toLLBCA Pi))
          (.inl ⟨_, .loan, ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [loan, Value.childAt, eq_comm], rfl⟩, place_envRead hpl, fun _ _ _ _ _ _ h => by simp [loan] at h⟩) hch')
        (fun a ha => by
          change a ∈ (Env.consAnon target Ω').hidden at ha
          rw [Env.hidden_consAnon] at ha
          simpa [target, Value.hidden] using ha))
      (by simp [Env.consAnonList, hU'])
  have hoFT : (Env.consAnonList [target] Ω').outFrames = (Env.consAnonList [] Ω).outFrames := by
    rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]
    exact hwrite.outFrames_of_lt_kst
      (Env.lt_curFrame_length_of_findVarPos (Place.findVarPos_of_closed hpl hclosed))
  /- The stored landing clauses (round m98I, LL-HS/EC): the reservation wraps the place's value
     in the current frame; the frames below are untouched. -/
  obtain ⟨hloT, hploT⟩ := hinvK.outerShift_m98I (held' := [target]) (Ω' := Ω')
    (Env.shift_of_outFrames_m98I (congrArg Env.bindings hoFT)) hHres (fun q hq => (hAres q).mpr hq)
  refine ⟨Ω', target, heval,
    Env.SimInvariant.PreFlip.toSimBO_m90I (hvf := hvf) (hk := hkT) (hkh := hkhT)
      (hlo := hloT) (hplo := hploT)
      (hks := Env.SimKitKS.of_outFramesB hinvK (congrArg Env.bindings hoFT) hHres hAres
        (by simp [hU'])) (hfva := hfvaT)
      (hou := hinvK.outerUnexposed.of_outFrames_anchors_m244B hoFT subset_rfl subset_rfl hAres)
      /- round m354A: `outer_nf_syn` (outer frames, hidden lifetimes and anchor pairs kept) -/
      (hnf := hinvK.outerNFSyn_outFramesB_m354A (congrArg Env.bindings hoFT) hHres hAres)
      /- round m418B: `rb_hidden_eq` (the reservation wraps the place's value; the new reserved
         borrow's two initial lifetimes are live, so not hidden) -/
      (hrb := hinvK.rbNil_m418B.borrowPush_m418B (place_envRead hpl) hwrite
        (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by simp [loan] at he) (fun e c he => by
          cases e with
          | loan =>
              simp only [loan, Value.childAt] at he
              exact (Option.some.inj he).symm
          | var | deref | cycle | bot | field | ifThenElse => simp [loan, Value.childAt] at he)
        (.resBorrow (.inl ⟨fun hm => hX _ hm hα, fun hm => hX _ hm hβ⟩)) (fun e c he => absurd he (by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]))
        fun a ha => (hHres a).mp ha)
      (hmb := hinvK.outerMbSyn_outFramesB_m367B (congrArg Env.bindings hoFT) hHres hAres)
      (hpin2V := (show Env.CurHiddenPinned2V Γ Ω by
          simpa only [Env.consAnonList_nil] using hinvK.curHiddenPinned2V).wrapPush (E := .loan)
        (place_envRead hpl) hwrite
        (fun e d h => by
          cases e with
          | loan => simp [loan, Value.childAt] at h; exact ⟨rfl, h.symm⟩
          | deref | bot | var | cycle | field | ifThenElse => simp [loan, Value.childAt] at h)
        (by simp [loan, Value.childAt]) (fun _ _ _ _ _ _ h => by simp [loan] at h) hHres hAres)
      (hhpin2V := (Env.HeldHiddenPinned2V.nil Γ Ω).cons_of_noMutBorrow hHres hAres
        (fun P ℓ' α₀ a τ₀ τ w hr => Read.no_mutBorrow_of_leaf
          (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ h => by simp [target] at h) P ℓ' α₀ (some a) τ₀ τ w hr))
      (hhh := Env.HeldHiddenWf.single hhw (fun a ha => (hHres a).mp ha) (fun a ha => by
        simp only [target, Value.toBC, latestFuture, BC.Ty.lifetimes, Finset.mem_union] at ha
        rcases ha with ((ha | ha) | ha) | ha
        · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
          subst ha
          exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hα)
        · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _
            (BC.Ty.ValidLifetimes.live_of_mem τ_p halp ha))
        · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
          subst ha
          exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hβ)
        · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _
            (BC.Ty.ValidLifetimes.live_of_mem τ_f half ha)))) ⟨⟨hwfResult, fun hm hb => by
        rw [show Env.consAnonList [target] Ω' = Env.consAnon target Ω' from rfl, hWres]
        exact (hanon.write_place hpl hclosed hwrite) hm hb,
      (by simpa [Env.consAnonList] using hfrozen'.toOuterFrozen (Env.hctx_frozen_le_of_eq
        ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
          (EnvWrite.hctx_eq hwrite (place_envRead hpl) (by simp [loan, Value.folds]))))),
      (by
        simpa [Env.consAnonList] using hanch'.toStored (Env.hctx_frozen_le_of_eq
          ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
          (EnvWrite.hctx_eq hwrite (place_envRead hpl) (by simp [loan, Value.folds])))))⟩,
      hclosed'.consAnon Value.ClosedCycles.resBorrow,
      heval.borrowDepAcyclic hacyc hwfResult.toWellFormed,
      (by simpa [Env.consAnonList] using hhw'), hselfRes.1, hselfRes.2.1, hselfRes.2.2,
      Env.OuterRevealedCovered.movePlaceWith_hctx horc hpl hclosed hwrite (fun a => by
        simp only [Env.consAnonList, Env.hidden_consAnon, hhidΩ', target, Value.hidden,
          List.nil_append]) hWres,
      Env.AnchorsContained.writePush (show Env.AnchorsContained Γ Ω from hac) (place_envRead hpl)
        hwrite ⟨EnvRead.anchorsDead_of_hiddenWf hhw (place_envRead hpl)
            (BC.PathElems.bot_not_mem_toLLBCA Pi),
          (place_envRead hpl).anchorsContained (show Env.AnchorsContained Γ Ω from hac)⟩
        (fun _ h => h) trivial (fun a => by
          simp only [Env.hidden_consAnon, Env.consAnonList_nil, hhidΩ', target, Value.hidden,
          List.nil_append]) (List.sublist_append_left _ _).subperm,
          hp2T,
          Env.AnchorsAcyclicW.ofReal (haa.writePush (place_envRead hpl) hwrite
            (fun q hq => by simpa [loan, target, Value.anchorList, Value.folds] using hq)),
      Env.FrozenKillSteps2W.ofReal (hf2.rvResBorrow (place_envRead hpl) hwrite
        (Env.visiblePath_of_mutable (Place.findVarPos_of_closed hpl hclosed) hmut hup
          (BC.PathElems.bot_not_mem_toLLBCA Pi))),
      by
        have hup₀ : Env.UpWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinvK.upWf
        have hU' : Ω'.upConstraints = Ω.upConstraints := by
          cases hwrite with | base _ _ hΩ => subst hΩ; rfl
        have hto' : Ω'.toBC = Ω_r' := envWrite_toBC hpl hacc hwrite hwr
          (by simp only [loan, Value.toBC, latestFuture, hto]; rfl) hclosed hmut hup
        refine ⟨fun c hc => ?_, fun c hc γ hle x v hb => ?_, fun γ hγ c hc hr => ?_⟩
        · have hc' : c ∈ Ω.upConstraints := by simpa only [Env.upConstraints_consAnonList, hU'] using hc
          exact ⟨List.mem_toFinset.mpr ((hHres c.shorter).mpr (List.mem_toFinset.mp (hup₀.1 c hc').1)),
            (hup₀.1 c hc').2⟩
        · have hc' : c ∈ Ω.upConstraints := by simpa only [Env.upConstraints_consAnonList, hU'] using hc
          rw [Env.consAnonList_cons, Env.consAnonList_nil, Env.bindings_consAnon, List.mem_cons] at hb
          rcases hb with hne | hb
          · cases hne
          · rw [Env.bindings_eq_curFrame_append, List.mem_append] at hb
            rcases hb with hcur | hout
            · refine hup_r' c hc' γ hle x v.toBC ?_
              rw [← hto']
              simp only [Env.toBC, bindingsToBC, List.mem_filterMap]
              exact ⟨(BC.Binder.named x, v), hcur, rfl⟩
            · rw [← Env.outFrames_bindings, Env.outFrames_write_place hpl hclosed hwrite] at hout
              exact hup₀.2.1 c hc' γ hle x v (Env.mem_bindings_of_mem_outFrames hout)
        · have hc' : c ∈ Ω.upConstraints := by simpa only [Env.upConstraints_consAnonList, hU'] using hc
          exact hup₀.2.2 γ hγ c hc' (Env.reach_mono_of_anchors (Finset.Subset.refl _)
            (fun q hq => (hAres q).mp hq) hr)⟩,
    ?_, ?_⟩
  · exact envWrite_toBC hpl hacc hwrite hwr
      (by simp only [loan, Value.toBC, latestFuture, hto]; rfl) hclosed hmut hup
  · simp only [target, Value.toBC, latestFuture]
    rfl

theorem rvShrBorrowFresh_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_a τ_c : BC.Ty} {π : BC.Path} {α β : Lifetime}
    {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .noDerefShr τ_a π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Ty.ValidLifetimes Γ τ_c)
    (hwr : BC.Env.Write Ω.toBC π (.shrLoan (some α) τ_a) Ω_r')
    (hD : D.WellFormed)
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) :
    RvSim D Δ Γ Ω (.shrBorrow p) (.shrBorrow (some β) τ_c) Ω_r' := by
  have hvf₀ : Env.VarPayloadsFrozen Γ Ω := hinv.varFrozen.of_consAnonList (vs := [])
  have haa : Env.AnchorsAcyclic Ω := hinv.anchorsAcyclic.real
  have hf2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := hinv.fks2
  have hp2 : Env.HiddenPinned2W Γ Ω := hinv.hiddenPinned2
  have hkS : Env.SimKitB D Δ Γ Ω := hinv.kitB
  have hdoS := hinv.deadFormsOuter
  have hinvK := hinv
  obtain ⟨⟨hwfHeld, hanon, hfrozen, hanch⟩, hclosed, hacyc, hhwHeld, hpin, hlinks, hfks, horc, hac⟩ := hinv
  replace hfrozen := hfrozen.stored
  replace hanch := hanch.stored
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hhwHeld
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_a, i_l, Pi_l, hpl, hto_a, hal_a, hup, hreal, hnh⟩ :=
    BorrowCheck.LLBCA.access_toBC_noShrDeref
      hwf hhw hclosed hacc
  obtain ⟨root, hlookRoot⟩ : ∃ root, Ω.lookup i_l = some root := by
    cases place_noShrDeref_envRead hclosed hpl with
    | base hlook _ => exact ⟨_, hlook⟩
  have hreal_root : root.RealizesPath Pi Pi_l := hreal root hlookRoot
  obtain ⟨ρ, hread_a⟩ := hpl.envRead
  obtain ⟨Α_a, hwf_a⟩ := hwf.wellTyped_of_envRead_hctx hread_a
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := hhw.not_live
  have hmut_a : v_a.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
    hwf.mutBorrowLinked_hctx_of_envRead hread_a
  have hshared_a : v_a.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
    hwf.sharedBorrowLinked_hctx_of_envRead hread_a
  /- **The rule change of `CAMPAIGN-STATE` §2.5.** `Rv-SharedBorrow-Fresh` now
     writes the *accessed* value into the fresh shared loan, so there is no
     intermediate `v_l`, no plain-subtyping premise and no
     `BC.Subtype.retargetValue` call. The two obligations wave z9 reported —
     the `Α = ∅` well-formedness demand and the `allowDead` mismatch — both
     disappear with it: `hwf_a` is used at its own accumulated index `Α_a` and
     at the default mode. -/
  have hwfτc : BC.Ty.WellFormed D Δ.toBC τ_c :=
    hss.wf_fwd hD (hto_a ▸ (hwf_a.weak hD).toBCWF)
  have hrelE : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_a τ_c := by
    have hrefl : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_a τ_a := by
      rw [← hto_a]
      exact hwf_a.shared_toBC hD
    exact SharedSubtypeVT.trans hD hwf_a hrefl
      (BC.SharedSubtype.hctx_hidden hD
        (fun x hx hm => hhw.not_live x hx
          (BC.Ty.lifetimes_allLive (access_toBC_allLive hwf hhw hacc) x hm))
        (fun x hx hm => hhw.not_live x hx (BC.Ty.lifetimes_allLive hal_c x hm))
        (access_toBC_wellFormed hwf hacc) (access_toBC_closed hwf hacc) hwfτc.closed hss)
  obtain ⟨ℓ, hfresh⟩ :=
    exists_freshLoanSet (Ω.loanSet ∪ v_a.loanSet)
  have hfreshΩ : Ω.FreshLoan ℓ := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr
      (Or.inl (by simpa [Env.loanSet] using hmem)))
  have hfreshValue : ℓ ∉ v_a.loanSet := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr (Or.inr hmem))
  obtain ⟨Ω', hwrite⟩ :=
    writeExists_of_place_shared hclosed hpl
      (.shrLoan true ℓ (some α) v_a)
  have hα : LftLive Γ α :=
    hαβ.live hβ
  have hsub_a : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet v_a v_a := Subtype.refl rfl
  have hwf' : Env.WellFormedAndLive D Δ Γ Ω' :=
    sharedLoan_write_preserves
      hwf hclosed hpl hsub_a (fun h => h) hal_a hmut_a hshared_a (Value.ACKept.refl _)
      hα hfreshΩ hfreshValue rfl hwrite hup
      (fun r hr => ⟨Pi, hreal r hr⟩)
      (hreal_root.bot_not_mem) (hreal_root.var_not_mem)
  let target :=
    Value.shrBorrow ℓ β τ_c (some β) τ_c
  have hhidΩ' : Ω'.hidden = Ω.hidden :=
    EnvWrite.hidden_eq hwrite (place_noShrDeref_envRead hclosed hpl) (by simp only [Value.hidden])
  have hβE : LftLive (Env.hctx Γ Ω') β := BC.LftLive.hctx hβ
  have hwfTarget : target.WellFormed D Δ (Env.hctx Γ Ω') ∅ :=
    ⟨BC.LftLe.refl, BC.SubtypeM.refl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes (Env.hctx Γ Ω') :=
    have hal_cE : τ_c.ValidLifetimes (Env.hctx Γ Ω') :=
      BC.Ty.ValidLifetimes.hctx hal_c
    ⟨hβE, hal_cE, BC.LftValid_some.mpr hβE, hal_cE⟩
  have hαβE : BC.LftLe (Env.hctx Γ Ω') (some β) (some α) := by
    exact BC.LftLe.hctx_of_not_hidden (fun x hx => hX x (hhidΩ' ▸ hx)) hαβ
      (fun a ha hm => by cases ha; exact hX _ (hhidΩ' ▸ hm) hβ)
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ
        (Env.consAnon target Ω') := by
    apply wf_consAnon_shrBorrow_existing
      hwf' hwfTarget halTarget
    exact ⟨⟨i_l, Pi_l⟩, true, some α, v_a,
      hwrite.read_written, hαβE, by
        rw [(EnvWrite.hctx_eq hwrite (place_noShrDeref_envRead hclosed hpl)
          (by simp [Value.folds]))]
        exact hrelE⟩
  have heval : EvalRv D Δ Γ Ω (.shrBorrow p) target Ω' :=
    .shrBorrowFresh rfl hpl hβ hαβ (hrelE.mono (Env.hctx_le_hctx Γ Ω)) hal_c hfreshΩ hwrite rfl
  refine ⟨Ω', target, heval,
    ?_,
    envWrite_toBC_noShrDeref
      hclosed hreal hpl hacc hwrite hwr
      (by simp only [Value.toBC, hto_a]; rfl),
    (by simp only [target, Value.toBC]; rfl)⟩
  have hfrozen₀ : Env.OuterFramesFrozen (Env.hctx Γ Ω) Ω := by
    simpa [Env.consAnonList] using hfrozen
  have hfrozen₁ := hfrozen₀.write_place_shared hclosed hpl hwrite
  have hfrozen' : Env.OuterFramesFrozen (Env.hctx Γ Ω) (Env.consAnon target Ω') :=
    hfrozen₁.of_outFrames (fun q hq => by
      rwa [show (Env.consAnon target Ω').outFrames = Ω'.outFrames from
        Env.outFrames_consAnonList [target] Ω'] at hq)
  have hanch₀ : Env.OuterAnchAtP_m160A (Env.hctx Γ Ω).frozen Ω := by
    simpa [Env.consAnonList] using hanch
  have hanch₁ := hanch₀.write_place_shared hclosed hpl hwrite
  have hanch' : Env.OuterAnchAtP_m160A (Env.hctx Γ Ω).frozen (Env.consAnon target Ω') :=
    hanch₁.of_outFrames (fun q hq => by
      rwa [show (Env.consAnon target Ω').outFrames = Ω'.outFrames from
        Env.outFrames_consAnonList [target] Ω'] at hq)
  have hhw' : Env.HiddenWf Γ (Env.consAnon target Ω') :=
    hhw.writePlace_selfref (place_noShrDeref_envRead hclosed hpl)
      (hpl.noShrDeref_cycleFreePath hclosed) hreal_root.bot_not_mem hwrite
      (by simp only [target, Value.hidden, List.append_nil, List.Perm.refl])
      (fun h => ⟨h, trivial⟩) (fun a ha => by
        simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at ha
        rcases ha with ha | ha
        · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
          subst ha
          exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hα)
        · exact Or.inr ha)
  have hselfFresh := Env.selfrefFields_rvShrBorrowFresh (β := β) (τ_c := τ_c)
    (place_noShrDeref_envRead hclosed hpl) hwrite (Place.noShrDeref_visiblePath hclosed hpl hreal)
    ⟨hpin, hlinks, hfks⟩
  have hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList [target] Ω') :=
    (hvf₀.write hwrite hreal_root.var_not_mem (fun w hw => hvf₀.read
      (place_noShrDeref_envRead hclosed hpl) w (by simpa [Call.varPayloads] using hw))).consAnon
      (by simp [target, Call.varPayloads])
  have hHres : ∀ a, a ∈ (Env.consAnon target Ω').hidden ↔ a ∈ Ω.hidden := fun a => by
    simp only [Env.hidden_consAnon, hhidΩ', target, Value.hidden, List.nil_append]
  have hAres := hwrite.anchors_mem_iff_push (w := target) (place_noShrDeref_envRead hclosed hpl)
    (by simp [Value.anchorList, Value.folds]) (by simp [target, Value.anchorList, Value.folds])
  have hp2T := hp2.wrapPush (E := .loan) (place_noShrDeref_envRead hclosed hpl) hwrite
    (fun e d h => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.childAt])
    (by simp [Value.childAt]) (fun _ _ _ _ _ _ h => by cases h) hHres hAres
  have hkT : Env.SimKitB D Δ Γ (Env.consAnon target Ω') :=
    hkS.wrapPlacePush (place_noShrDeref_envRead hclosed hpl) hwrite
      (Place.noShrDeref_visiblePath hclosed hpl hreal) hHres hAres
      (e₀ := .loan) ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt, eq_comm], rfl⟩
      (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ _ h => by simp [target] at h)
      (fun _ _ _ _ _ _ _ _ h => by simp [target] at h)
  /- The kit of the target (no bridge): the fresh shared loan wraps the place's value in place (the
     place is visible, `Place.noShrDeref_visiblePath`) and the held shared borrow is a leaf
     (`Env.e2Corr_envWrapPlaceHead_w2`). -/
  have hU' : Ω'.upConstraints = Ω.upConstraints := by
    cases hwrite with | base _ _ hΩ => subst hΩ; rfl
  have hkhT : Env.SimKitH D Δ Γ [target] Ω' :=
    Env.SimKitH.of_relocate hdoS (held := []) (held' := [target]) hkT hHres hAres
      (Env.e2Corr_envWrapPlaceHead_w2 hwrite (Place.noShrDeref_visiblePath hclosed hpl hreal)
        (place_noShrDeref_envRead hclosed hpl)
        (Env.lt_curFrame_length_of_findVarPos (place_noShrDeref_findVarPos hclosed hpl))
        (e₀ := .loan) ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt, eq_comm], rfl⟩
        (fun _ _ _ _ _ h => by cases h)
        (fun S ℓ' α₀ τ_p_0 τ_p' w => Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ h => by simp [target] at h) S ℓ' α₀ none τ_p_0 τ_p' w)
        (Env.chain_congr_perm hHres hAres))
      (by simp [hU'])
  /- F‴ₕ (round m208A): the place's value is wrapped in place, the pushed borrow is a leaf. -/
  have hfvaT : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [target] Ω') := by
    have hA' : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors :=
      hwrite.anchors_mem_iff (place_noShrDeref_envRead hclosed hpl) (by simp [Value.anchorList, Value.folds])
    have hch' : ∀ α₀, Env.chain Ω' α₀ = Env.chain Ω α₀ :=
      Env.chain_congr_perm (fun a => by rw [hhidΩ']) hA'
    exact (show Env.FksViewHidUnprot_m112D D Δ Γ Ω by
        simpa only [Env.consAnonList_nil] using hinvK.fksViewHidUnprot).of_corr_m208A
      (by simpa only [Env.consAnonList_nil] using hinvK.hiddenPinned) hhw hHres hAres
      (Env.FksCorr_m208A.trans
        (Env.fksCorrV_push_m208A (X := Ω') (h' := target)
          (fun S ℓ' α₀ a τ_p_0 τ_p' w h => absurd h (Read.no_mutBorrow_of_leaf
            (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ h => by simp [target] at h) S ℓ' α₀ (some a) τ_p_0 τ_p' w))
          (fun α₀ => (Env.chain_congr_perm hHres hAres α₀).trans (hch' α₀).symm))
        (Env.fksCorr_envWritePlace_m208A hwrite (Place.noShrDeref_visiblePath hclosed hpl hreal)
          (.inl ⟨_, .loan, ⟨fun e c => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt, eq_comm], rfl⟩, place_noShrDeref_envRead hclosed hpl, fun _ _ _ _ _ _ h => by cases h⟩) hch')
        (fun a ha => by
          change a ∈ (Env.consAnon target Ω').hidden at ha
          rw [Env.hidden_consAnon] at ha
          simpa [target, Value.hidden] using ha))
      (by simp [Env.consAnonList, hU'])
  have hoFT : (Env.consAnonList [target] Ω').outFrames = (Env.consAnonList [] Ω).outFrames := by
    rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList]
    exact hwrite.outFrames_of_lt_kst
      (Env.lt_curFrame_length_of_findVarPos (place_noShrDeref_findVarPos hclosed hpl))
  /- The stored landing clauses (round m98I, LL-HS/EC): the fresh shared loan wraps the place's
     value in the current frame; the frames below are untouched. -/
  obtain ⟨hloT, hploT⟩ := hinvK.outerShift_m98I (held' := [target]) (Ω' := Ω')
    (Env.shift_of_outFrames_m98I (congrArg Env.bindings hoFT)) hHres (fun q hq => (hAres q).mpr hq)
  refine Env.SimInvariant.PreFlip.toSimBO_m90I ?_ hvf hkT (hkh := hkhT) (hlo := hloT) (hplo := hploT)
    (hks := Env.SimKitKS.of_outFramesB hinvK (congrArg Env.bindings hoFT) hHres hAres
      (by simp [hU'])) (hfva := hfvaT)
      (hou := hinvK.outerUnexposed.of_outFrames_anchors_m244B hoFT subset_rfl subset_rfl hAres)
      /- round m354A: `outer_nf_syn` (outer frames, hidden lifetimes and anchor pairs kept) -/
      (hnf := hinvK.outerNFSyn_outFramesB_m354A (congrArg Env.bindings hoFT) hHres hAres)
      /- round m418B: `rb_hidden_eq` (a fresh shared loan wraps the place's value) -/
      (hrb := hinvK.rbNil_m418B.borrowPush_m418B (place_noShrDeref_envRead hclosed hpl) hwrite
        (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun e c he => by
          cases e with
          | loan =>
              simp only [Value.childAt] at he
              exact (Option.some.inj he).symm
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he)
        (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by simp [target] at he) (fun e c he => absurd he (by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]))
        fun a ha => (hHres a).mp ha)
      (hmb := hinvK.outerMbSyn_outFramesB_m367B (congrArg Env.bindings hoFT) hHres hAres)
      (hpin2V := (show Env.CurHiddenPinned2V Γ Ω by
          simpa only [Env.consAnonList_nil] using hinvK.curHiddenPinned2V).wrapPush (E := .loan)
        (place_noShrDeref_envRead hclosed hpl) hwrite
        (fun e d h => by
          cases e with
          | loan => simp [Value.childAt] at h; exact ⟨rfl, h.symm⟩
          | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (by simp [Value.childAt]) (fun _ _ _ _ _ _ h => by cases h) hHres hAres)
      (hhpin2V := (Env.HeldHiddenPinned2V.nil Γ Ω).cons_of_noMutBorrow hHres hAres
        (fun P ℓ' α₀ a τ₀ τ w hr => Read.no_mutBorrow_of_leaf
          (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ h => by simp [target] at h) P ℓ' α₀ (some a) τ₀ τ w hr))
    (hhh := Env.HeldHiddenWf.single hhw (fun a ha => (hHres a).mp ha) (fun a ha => by
      simp only [target, Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at ha
      rcases ha with ha | ha
      · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
        subst ha
        exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hβ)
      · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _
          (BC.Ty.ValidLifetimes.live_of_mem τ_c hal_c ha))))
  refine ⟨⟨by
    simpa [Env.consAnonList, target] using hwfResult,
    fun hm hb => by
      rw [show Env.consAnonList [target] Ω' = Env.consAnon target Ω' from rfl,
        Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden]),
        (EnvWrite.hctx_eq hwrite (place_noShrDeref_envRead hclosed hpl)
          (by simp [Value.folds]))]
      exact (hanon.write_place_shared hclosed hpl hwrite) hm hb,
    (by simpa [Env.consAnonList] using hfrozen'.toOuterFrozen (Env.hctx_frozen_le_of_eq
      ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
        (EnvWrite.hctx_eq hwrite (place_noShrDeref_envRead hclosed hpl)
          (by simp [Value.folds]))))),
      (by
        simpa [Env.consAnonList] using hanch'.toStored (Env.hctx_frozen_le_of_eq
          ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
          (EnvWrite.hctx_eq hwrite (place_noShrDeref_envRead hclosed hpl) (by simp
          [Value.folds])))))⟩, ?_,
    heval.borrowDepAcyclic hacyc hwfResult.toWellFormed,
    (by simpa [Env.consAnonList] using hhw'), hselfFresh.1, hselfFresh.2.1, hselfFresh.2.2,
    Env.OuterRevealedCovered.write_place_shared horc hclosed hpl hwrite (fun a => by
      simp only [Env.consAnonList, Env.hidden_consAnon, hhidΩ', target, Value.hidden,
        List.nil_append])
      ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
        (EnvWrite.hctx_eq hwrite (place_noShrDeref_envRead hclosed hpl) (by simp [Value.folds]))),
    Env.AnchorsContained.writePush (show Env.AnchorsContained Γ Ω from hac)
      (place_noShrDeref_envRead hclosed hpl) hwrite
      ((place_noShrDeref_envRead hclosed hpl).anchorsContained
        (show Env.AnchorsContained Γ Ω from hac))
      (fun _ h => h) trivial (fun a => by
        simp only [Env.hidden_consAnon, Env.consAnonList_nil, hhidΩ', target, Value.hidden,
          List.nil_append]) (List.sublist_append_left _ _).subperm,
          hp2T,
          Env.AnchorsAcyclicW.ofReal (haa.writePush (place_noShrDeref_envRead hclosed hpl) hwrite
            (fun q hq => by simpa [target, Value.anchorList, Value.folds] using hq)),
      Env.FrozenKillSteps2W.ofReal (hf2.rvShrBorrowFresh (β := β) (τ_c := τ_c)
        (place_noShrDeref_envRead hclosed hpl) hwrite (Place.noShrDeref_visiblePath hclosed hpl hreal)),
      by
        have hup₀ : Env.UpWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinvK.upWf
        have hU' : Ω'.upConstraints = Ω.upConstraints := by
          cases hwrite with | base _ _ hΩ => subst hΩ; rfl
        have hto' : Ω'.toBC = Ω_r' := envWrite_toBC_noShrDeref
          hclosed hreal hpl hacc hwrite hwr
          (by simp only [Value.toBC, hto_a]; rfl)
        refine ⟨fun c hc => ?_, fun c hc γ hle x v hb => ?_, fun γ hγ c hc hr => ?_⟩
        · have hc' : c ∈ Ω.upConstraints := by simpa only [Env.upConstraints_consAnonList, hU'] using hc
          exact ⟨List.mem_toFinset.mpr ((hHres c.shorter).mpr (List.mem_toFinset.mp (hup₀.1 c hc').1)),
            (hup₀.1 c hc').2⟩
        · have hc' : c ∈ Ω.upConstraints := by simpa only [Env.upConstraints_consAnonList, hU'] using hc
          rw [Env.consAnonList_cons, Env.consAnonList_nil, Env.bindings_consAnon, List.mem_cons] at hb
          rcases hb with hne | hb
          · cases hne
          · rw [Env.bindings_eq_curFrame_append, List.mem_append] at hb
            rcases hb with hcur | hout
            · refine hup_r' c hc' γ hle x v.toBC ?_
              rw [← hto']
              simp only [Env.toBC, bindingsToBC, List.mem_filterMap]
              exact ⟨(BC.Binder.named x, v), hcur, rfl⟩
            · rw [← Env.outFrames_bindings] at hout
              have ho' : Ω'.outFrames = Ω.outFrames := by
                simpa only [Env.outFrames_consAnonList] using hoFT
              rw [ho'] at hout
              exact hup₀.2.1 c hc' γ hle x v (Env.mem_bindings_of_mem_outFrames hout)
        · have hc' : c ∈ Ω.upConstraints := by simpa only [Env.upConstraints_consAnonList, hU'] using hc
          exact hup₀.2.2 γ hγ c hc' (Env.reach_mono_of_anchors (Finset.Subset.refl _)
            (fun q hq => (hAres q).mp hq) hr)⟩
  have hreadPl : EnvRead Ω ⟨i_l, Pi_l⟩ v_a :=
    place_noShrDeref_envRead hclosed hpl
  have hccA : Value.ClosedCycles v_a :=
    Env.ClosedCycles.envRead hclosed hreadPl
      (hpl.noShrDeref_cycleFreePath hclosed)
  have hclosed' : Env.ClosedCycles Ω' :=
    Env.ClosedCycles.envWrite hclosed hwrite
      (Value.ClosedCycles.shrLoan hccA)
      (hpl.noShrDeref_cycleFreePath hclosed)
  exact Env.ClosedCycles.consAnon (w := target) hclosed'
    Value.ClosedCycles.shrBorrow

/-- Place evaluation under a `deref β` capability only checks inclusions `β ≤ α₀`, so it moves
    to any context keeping the inclusions of `β`. -/
theorem PlaceEval.changeCtx_deref {Γ Γ' : BC.LftCtx} {Ω : Env} {β : Lifetime}
    (hle : ∀ {b : Option Lifetime}, BC.LftLe Γ (some β) b → BC.LftLe Γ' (some β) b)
    {π π' : Path} {v v' : Value} {P : Projs} {k : Capa} (hk : k = .deref β)
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ' Ω π v P k v' π' := by
  induction h with
  | base hP hv => exact .base hP hv
  | ifThenElse hv _ ih => exact .ifThenElse hv (ih hk)
  | derefBox hv hP _ ih => exact .derefBox hv hP (ih hk)
  | derefMutBorrow hv hP hk' _ ih => exact .derefMutBorrow hv hP hk' (ih hk)
  | derefMutBorrowDerefCapa hv hP hk' hγ _ ih =>
      have hγβ := Capa.deref.inj (hk'.symm.trans hk)
      subst hγβ
      exact .derefMutBorrowDerefCapa hv hP hk' (hle hγ) (ih hk)
  | derefPinnedMutBorrow hv hP hk' _ ih =>
      refine .derefPinnedMutBorrow hv hP ?_ (ih hk)
      rcases hk' with hk' | ⟨γ, hk', hγ⟩
      · exact .inl hk'
      · have hγβ := Capa.deref.inj (hk'.symm.trans hk)
        subst hγβ
        exact .inr ⟨γ, hk', hle hγ⟩
  | derefShrBorrow hv hr hk' _ ih =>
      refine .derefShrBorrow hv hr ?_ (ih hk)
      rcases hk' with hk' | ⟨γ, hk', hγ⟩
      · exact .inl hk'
      · have hγβ := Capa.deref.inj (hk'.symm.trans hk)
        subst hγβ
        exact .inr ⟨γ, hk', hle hγ⟩
  | enterSharedLoan hv hk' _ ih => exact .enterSharedLoan hv hk' (ih hk)
  | enterVirtualMutLoan hv hk' _ ih => exact .enterVirtualMutLoan hv hk' (ih hk)
  | enterFakeMutLoan hv _ ih => exact .enterFakeMutLoan hv (ih hk)
  | cyclicMutLoan hv hr _ ih => exact .cyclicMutLoan hv hr (ih hk)
  | enterReservedLoan hv hk' _ ih =>
      refine .enterReservedLoan hv ?_ (ih hk)
      rcases hk' with hk' | hk' | hk' | ⟨γ, hk', hγ⟩
      · exact .inl hk'
      · exact .inr (.inl hk')
      · exact .inr (.inr (.inl hk'))
      · have hγβ := Capa.deref.inj (hk'.symm.trans hk)
        subst hγβ
        exact .inr (.inr (.inr ⟨γ, hk', hle hγ⟩))
  | enterActivatedResLoan hv _ ih => exact .enterActivatedResLoan hv (ih hk)
  | enterActivatedResBorrow hv _ ih => exact .enterActivatedResBorrow hv (ih hk)
  | cyclicResBorrow hv hP hk' hr _ ih =>
      refine .cyclicResBorrow hv hP ?_ hr (ih hk)
      rcases hk' with hk' | hk' | hk' | ⟨γ, hk', hγ⟩
      · exact .inl hk'
      · exact .inr (.inl hk')
      · exact .inr (.inr (.inl hk'))
      · have hγβ := Capa.deref.inj (hk'.symm.trans hk)
        subst hγβ
        exact .inr (.inr (.inr ⟨γ, hk', hle hγ⟩))
  | enterVirtualBottom hv _ ih => exact .enterVirtualBottom hv (ih hk)
  | enterDeadMutBorrow hv _ ih => exact .enterDeadMutBorrow hv (ih hk)
  | enterDeadShrBorrow hv _ ih => exact .enterDeadShrBorrow hv (ih hk)
  | fieldTuple hv hg hP _ ih => exact .fieldTuple hv hg hP (ih hk)
  | fieldAdt hv hg hP _ ih => exact .fieldAdt hv hg hP (ih hk)
  | fieldVariants hv hg hP _ ih => exact .fieldVariants hv hg hP (ih hk)

/-- Wrapping a value in place in a hidden shared loan keeps `hidden_wf`: the hidden lists, the
    fold anchors and the BC views are unchanged. -/
theorem Env.HiddenWf.hiddenWrap {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {root v_a : Value}
    {ℓ : LoanId} {β : Option Lifetime} (hhw : Env.HiddenWf Γ Ω)
    (hlook : Ω.lookup π.pos = some root) (hread : Read root π.projs v_a)
    (hwrite : EnvWrite Ω π (.shrLoan false ℓ β v_a) Ω') :
    Env.HiddenWf Γ Ω' := by
  cases hwrite with
  | @base old out hlook' hw hΩ =>
      obtain rfl : old = root := Option.some.inj (hlook'.symm.trans hlook)
      obtain ⟨⟨b, w₀⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
      change w₀ = old at heq
      subst w₀ hΩ
      have hhid : out.hidden = old.hidden :=
        hw.hidden_eq (fun r hr => by rw [Read.det hr hread]; simp only [Value.hidden])
      have hto : out.toBC = old.toBC := hw.toBC_congr hread (by simp only [Value.toBC])
      have hanc : out.AnchorsHidden :=
        Write.anchorsHidden_of_read hw (fun r hr ha => by
            rw [Read.det hr hread] at ha
            exact ha)
          (hhw.2.2.2 _ _ (List.mem_of_getElem? hget))
      refine (hhw.update hget (hhid ▸ List.Perm.refl _) hanc (fun x hb => ?_)).2
      rw [hto]
      subst hb
      exact hhw.2.2.1 x old (List.mem_of_getElem? hget)


/-- **`loans_landed` across the insertion of a shared loan node at any binding** (the hidden wrap
    of a shared reborrow, possibly in an outer frame), an anonymous value pushed (round m8): a
    subject of the wrapped binding is one of the old binding at the corresponding path
    (`Value.LandSubjectAt.slBack_tuD`), owed under the same condition (the frame shape is kept),
    and its landing corresponds forward (`Value.LandedAt.slFwd_tuD`). -/
theorem Env.LoansLanded.slIns_tuD {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {root new m u : Value}
    {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : Env.LoansLanded D Γ Ω) (hl : Ω.lookup i = some root) (hr : Read root Q m)
    (hw : Write root Q (.shrLoan vis ℓ α m) new)
    (hH : ∀ a, a ∈ (Env.consAnon u (Ω.update i new)).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u (Ω.update i new)).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Env.consAnon u (Ω.update i new)) := by
  have hC : Env.ChainSubTuD Ω (Env.consAnon u (Ω.update i new)) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r P α₀ hb hlP hc
  cases j with
  | zero => simp at hb
  | succ j =>
      simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
      have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
        rcases hc with hc | ⟨hj, hf⟩
        · exact .inl ((hH α₀).mp hc)
        · refine .inr ⟨?_, hf⟩
          simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hj
          omega
      by_cases hji : j = i
      · subst hji
        rw [hbind, List.getElem?_set_self hlt] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        obtain ⟨P₀, hP, hl₀⟩ := Value.LandSubjectAt.slBack_tuD hr hw hlP
        exact ((h j x' r₀ P₀ α₀ hget hl₀ hc₀).slFwd_tuD hr hw hP).of_chain_kst (hC α₀)
      · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
        exact (h j x' r P α₀ hb hlP hc₀).of_chain_kst (hC α₀)

/-- **The stored `loans_landed` across the insertion of a shared loan node at any binding**
    (round m98I; the outer-clause twin of `Env.LoansLanded.slIns_tuD`). -/
theorem Env.LoansLandedOuter.slIns_m98I {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {root new m u : Value}
    {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : Env.LoansLandedOuter D Γ Ω) (hl : Ω.lookup i = some root) (hr : Read root Q m)
    (hw : Write root Q (.shrLoan vis ℓ α m) new)
    (hH : ∀ a, a ∈ (Env.consAnon u (Ω.update i new)).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u (Ω.update i new)).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Env.consAnon u (Ω.update i new)) := by
  have hC : Env.ChainSubTuD Ω (Env.consAnon u (Ω.update i new)) := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r P α₀ hb hlP hle hc
  cases j with
  | zero => simp at hb
  | succ j =>
      simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
      have hle₀ : Ω.curFrame.bindings.length ≤ j := by
        simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hle
        omega
      have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := by
        rcases hc with hc | hf
        · exact .inl ((hH α₀).mp hc)
        · exact .inr hf
      by_cases hji : j = i
      · subst hji
        rw [hbind, List.getElem?_set_self hlt] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        obtain ⟨P₀, hP, hl₀⟩ := Value.LandSubjectAt.slBack_tuD hr hw hlP
        exact ((h j x' r₀ P₀ α₀ hget hl₀ hle₀ hc₀).slFwd_tuD hr hw hP).of_chain_kst (hC α₀)
      · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
        exact (h j x' r P α₀ hb hlP hle₀ hc₀).of_chain_kst (hC α₀)

/-- **`outer_nf_syn` across the insertion of a shared loan at a binding of any frame, a value
    pushed as an anonymous binding** (round m354A; the syntactic twin of
    `Env.LoansLandedOuter.slIns_m98I`: a subject of the new binding is one of the old at the
    unshifted path, and the three syntactic disjuncts shift along, `Value.FoldedSpineAlong.slBack_tuD`,
    `Value.InArlArbContent.slFwd_tuD`, `Value.InsideFoldedHidingChainAlong.slFwd_tuD`). -/
theorem Env.OuterNFSyn_m349I.slInsPush_m354A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {root new m u : Value} {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : Env.OuterNFSyn_m349I Γ Ω) (hl : Ω.lookup i = some root) (hr : Read root Q m)
    (hw : Write root Q (.shrLoan vis ℓ α m) new)
    (hH : ∀ a, a ∈ (Env.consAnon u (Ω.update i new)).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u (Ω.update i new)).anchors ↔ p ∈ Ω.anchors) :
    Env.OuterNFSyn_m349I Γ (Env.consAnon u (Ω.update i new)) := by
  have hC := Env.chain_sub_of_iff_m354A hH hA
  have hfz := Env.frz_sub_of_iff_m367B (Γ := Γ) subset_rfl hA
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x' r P α₀ hle hb hsP
  cases j with
  | zero => simp at hb
  | succ j =>
      simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
      have hle₀ : Ω.curFrame.bindings.length ≤ j := by
        simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons,
          Env.curFrame_bindings_length_update] at hle
        omega
      by_cases hji : j = i
      · subst hji
        rw [hbind, List.getElem?_set_self hlt] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have hback : ∃ P₀, PathElems.ShiftTuD Q P₀ P ∧
            ((r₀.LandSubjectAt P₀ α₀ ∧ α₀ ∉ Γ.frozen) ∨
              (r₀.RbNeAt_m402A P₀ α₀ ∧ α₀ ∉ Γ.frozen ∧ α₀ ∉ Env.frz Γ Ω)) := by
          rcases hsP with ⟨hlP, hf⟩ | ⟨hrP, hf, hfrz⟩
          · obtain ⟨P₀, hP, hl₀⟩ := Value.LandSubjectAt.slBack_tuD hr hw hlP
            exact ⟨P₀, hP, .inl ⟨hl₀, hf⟩⟩
          · obtain ⟨n', hn', hs'⟩ := hrP.split
            obtain ⟨res, ℓ', α', τ_p, τs, β₀, β, τ_f_0, τ_f, rfl, hne⟩ := hs'.nil_cases
            have hne' : P ≠ Q := by
              rintro rfl
              cases Read.det hn' hw.readback
            obtain ⟨P₀, hP⟩ := Read.slExists_tuD hw hn'
            obtain ⟨n, hn, hk⟩ := Read.slBack_tuD hr hw hn' hP hne'
            refine ⟨P₀, hP, .inr ⟨⟨res, ℓ', α', τ_p, τs, β₀, β, τ_f_0, τ_f, ?_, hne⟩,
              hf, fun hm => hfrz (hfz hm)⟩⟩
            rcases hk with rfl | ⟨Z, hZ, hwZ⟩
            · exact hn
            · obtain ⟨u, -, hu, -, -⟩ := Write.split (π₀ := Z) (π₁ := [])
                (by rw [List.append_nil]; exact hwZ)
              exact absurd (Value.resBorrow_read_nil_m402A hu) hZ
        obtain ⟨P₀, hP, hs₀⟩ := hback
        rcases h j x' r₀ P₀ α₀ hle₀ hget hs₀ with hns | hfc
        · exact .inl fun hs => hns (hs.slBack_tuD hr hw hP)
        · exact .inr ((hfc.slFwd_tuD hr hw hP).of_chain_m354A hC)
      · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
        have hs₀ : (r.LandSubjectAt P α₀ ∧ α₀ ∉ Γ.frozen) ∨
            (r.RbNeAt_m402A P α₀ ∧ α₀ ∉ Γ.frozen ∧ α₀ ∉ Env.frz Γ Ω) := by
          rcases hsP with ⟨hlP, hf⟩ | ⟨hrP, hf, hfrz⟩
          · exact .inl ⟨hlP, hf⟩
          · exact .inr ⟨hrP, hf, fun hm => hfrz (hfz hm)⟩
        rcases h j x' r P α₀ hle₀ hb hs₀ with h1 | h3
        · exact .inl h1
        · exact .inr (h3.of_chain_m354A hC)

/-- **`outer_mb_syn` across the insertion of a shared loan node at any frame, the new borrow
    pushed as an anonymous binding** (round m367B; the borrow twin of
    `Env.OuterNFSyn_m349I.slInsPush_m354A`: a mutable borrow of the new binding is one of the old
    at the unshifted path, `Read.slBack_tuD`, with the same header). -/
theorem Env.OuterMbSyn_m353I.slInsPush_m367B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {root new m u : Value} {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : Env.OuterMbSyn_m353I Γ Ω) (hl : Ω.lookup i = some root) (hr : Read root Q m)
    (hw : Write root Q (.shrLoan vis ℓ α m) new)
    (hH : ∀ a, a ∈ (Env.consAnon u (Ω.update i new)).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u (Ω.update i new)).anchors ↔ p ∈ Ω.anchors) :
    Env.OuterMbSyn_m353I Γ (Env.consAnon u (Ω.update i new)) := by
  have hC := Env.chain_sub_of_iff_m354A hH hA
  have hfz := Env.frz_sub_of_iff_m367B (Γ := Γ) subset_rfl hA
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x' r P ℓ' α₀ α' τ_p_0 τ_p w hle hb hrP
  cases j with
  | zero => simp at hb
  | succ j =>
      simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
      have hle₀ : Ω.curFrame.bindings.length ≤ j := by
        simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons,
          Env.curFrame_bindings_length_update] at hle
        omega
      by_cases hji : j = i
      · subst hji
        rw [hbind, List.getElem?_set_self hlt] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        obtain ⟨P₀, hP⟩ := Read.slExists_tuD hw hrP
        have hPW : P ≠ Q := by
          rintro rfl
          have he := Read.det hrP hw.readback
          cases he
        obtain ⟨y, hy, hyy⟩ := Read.slBack_tuD hr hw hrP hP hPW
        have hy' : ∃ w₀, Read r₀ P₀ (.mutBorrow ℓ' α₀ α' τ_p_0 τ_p w₀) := by
          rcases hyy with rfl | ⟨Z, hZ, hwZ⟩
          · exact ⟨w, hy⟩
          · obtain ⟨w₀, rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
            exact ⟨w₀, hy⟩
        obtain ⟨w₀, hy₀⟩ := hy'
        have h' := h j x' r₀ P₀ ℓ' α₀ α' τ_p_0 τ_p w₀ hle₀ hget hy₀
        refine ⟨fun hf hfrz => ?_, fun a ha hf hfrz => ?_⟩
        · rcases h'.1 hf (fun hm => hfrz (hfz hm)) with hns | hfc
          · exact .inl fun hs => hns (hs.slBack_tuD hr hw hP)
          · exact .inr ((hfc.slFwd_tuD hr hw hP).of_chain_m354A hC)
        · rcases h'.2 a ha hf (fun hm => hfrz (hfz hm)) with hns | hfc
          · exact .inl fun hs => hns (hs.slBack_tuD hr hw hP)
          · exact .inr ((hfc.slFwd_tuD hr hw hP).of_chain_m354A hC)
      · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
        have h' := h j x' r P ℓ' α₀ α' τ_p_0 τ_p w hle₀ hb hrP
        exact ⟨fun hf hfrz => Value.synMb_of_chain_m367B (h'.1 hf (fun hm => hfrz (hfz hm))) hC,
          fun a ha hf hfrz =>
            Value.synMb_of_chain_m367B (h'.2 a ha hf (fun hm => hfrz (hfz hm))) hC⟩

/-- Wrapping a value in a hidden shared loan keeps `outer_revealed_covered`: the inserted node
    `SL(false, ℓ, β, v_a)` has `v_a` as its only child, is not a typed container, has no hard
    initial lifetime and the BC view of `v_a` (`Env.OuterRevealedCovered.insert_hctx`). -/
theorem Env.OuterRevealedCovered.hiddenWrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {root v_a : Value} {ℓ : LoanId} {β : Lifetime}
    (h : Env.OuterRevealedCovered D Δ Γ Ω) (hlook : Ω.lookup π.pos = some root)
    (hpath : HiddenWrapPath root π.projs v_a)
    (hwrite : EnvWrite Ω π (.shrLoan false ℓ (some β) v_a) Ω') :
    Env.OuterRevealedCovered D Δ Γ Ω' := by
  have hr := hpath.read
  have hhid : Ω'.hidden = Ω.hidden :=
    EnvWrite.hidden_eq hwrite (.base hlook hr) (by simp only [Value.hidden])
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    id (EnvWrite.hctx_eq hwrite (.base hlook hr) (by simp only [Value.folds]))
  obtain ⟨hl', hwr, rfl⟩ := hwrite
  rename_i root₀ root'
  have hroot : root₀ = root := Option.some.inj (hl'.symm.trans hlook)
  subst hroot
  refine h.insert_hctx hlook hr hwr (e₀ := .loan) (fun e c hc => ?_) rfl
    (by simp [Value.IsContentContainer]) (by simp [Value.hardInitLfts]) (by simp [Value.toBC])
    (fun a => by rw [hhid]) hW
  cases e with
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at hc
      exact ⟨rfl, hc.symm⟩
  | _ => simp [Value.childAt] at hc

theorem rvShrBorrowBorrow_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime} {τ_l τ_a τ_c : BC.Ty}
    {π_b : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut
      (.shrBorrow (some α) τ_l) π_b)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Ty.PlaceProj Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Ty.ValidLifetimes Γ τ_c) :
    RvSim D Δ Γ Ω (.shrBorrow (p ++ .deref :: P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  have hinv₀ := hinv
  have hf2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := hinv.fks2
  obtain ⟨⟨hwfHeld, hanon, hfrozen, hanch⟩, hclosed, hacyc, hhwHeld, hpin, hlinks, hfks, horc, hac⟩ := hinv
  replace hfrozen := hfrozen.stored
  replace hanch := hanch.stored
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hhwHeld
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := hhw.not_live
  have hβX : ∀ a, some β = some a → a ∉ Ω.hidden := fun a ha hm => by
    cases ha
    exact hX _ hm hβ
  obtain ⟨v, π₀, ρ₀, hpl₀, hrel₀, hread₀, -⟩ :=
    access_shared_hctx hwf hhw hacyc hacc
  have halAccess := access_toBC_allLive hwf hhw hacc
  have hαlive : LftLive Γ α := BC.LftValidV_free.mp halAccess.unfoldStep.1
  obtain ⟨ℓ, α₀, τ₀, currentα, τ_b, π_b', ρ_b, π_l, vis, γ, v_l,
      hpl, -, hα₀α, -, hloan, hγα, hrel_l⟩ :=
    Place.normalize_sharedBorrow_hctx hwf hX hacyc hpl₀ hrel₀ hαlive
  have hαβH : LftGe (Env.hctx Γ Ω) (some α) (some β) := BC.LftLe.hctx_of_not_hidden hX hαβ hβX
  have hγβH : LftGe (Env.hctx Γ Ω) γ (some β) :=
    BC.LftLe.trans hαβH hγα
  have hread_l :
      EnvRead Ω (π_l ++ [PathElem.loan]) v_l :=
    hloan.append
      (Read.shrLoan rfl rfl (Read.base rfl rfl))
  have hτlX : ∀ x ∈ Ω.hidden, x ∉ τ_l.lifetimes := fun x hx hm =>
    hX x hx (BC.Ty.lifetimes_allLive halAccess.unfoldStep.2 x hm)
  obtain ⟨v_out, π', hpe, hrel_out, -⟩ :=
    placeEval_shared_subtype_hctx hwf hacyc
      (BC.Access.hctx hX hproj hτlX (fun b hb hm => by cases hb; exact hX _ hm hβ))
      (.deref β rfl rfl) v_l hrel_l (π_l ++ [PathElem.loan]) (π_l ++ [PathElem.loan])
      (BC.Ty.ValidLifetimes.hctx halAccess.unfoldStep.2) hread_l
  obtain ⟨Α_out, hwf_out⟩ :=
    hwf.wellFormed_of_envRead_hctx
      (hpe.envRead_output hread_l).choose_spec
  have hwτa := hrel_out.wellFormedWF hwf.declsWf hwf_out
  have hcτc : τ_c.Closed :=
    (BorrowCheck.BC.SharedSubtype.closed_iff hwf.declsWf hss).mp (BC.Ty.WellFormed.closed _ hwτa)
  have hrel_c :=
    SharedSubtypeVT.trans hwf.declsWf hwf_out hrel_out
      (BC.SharedSubtype.hctx_hidden hwf.declsWf
        (fun x hx ha => hX x hx (BC.Ty.lifetimes_allLive halAccess.unfoldStep.2 x
          (BC.Access.lifetimes_subset hproj ha)))
        (fun x hx ha => hX x hx (BC.Ty.lifetimes_allLive hal_c x ha))
        hwτa.toL (BC.Ty.WellFormed.closed _ hwτa) hcτc hss)
  obtain ⟨Ω₁, v_out₁, henl, hinv₁, hΩ₁, hres, herase⟩ :=
    hpe.enlargeWalk hβ rfl rfl (Env.CyclicSetsEq.refl Ω) hinv₀ rfl
      (hcsk := Env.cyclicSetsLandingKit_m12)
      (hiddenWrapSite_enterLoan_read hwf (BC.LftLive.hctx hβ) hloan hγβH)
  have hvf₁ : Env.VarPayloadsFrozen Γ Ω₁ := by simpa [Env.consAnonList] using hinv₁.varFrozen
  have hwf₁ := hinv₁.wellFormedAndLive
  have haa₁ : Env.AnchorsAcyclic Ω₁ := by simpa [Env.consAnonList] using hinv₁.anchorsAcyclic.real
  have hp2₁ : Env.HiddenPinned2W Γ Ω₁ := hinv₁.hiddenPinned2
  have hagree₁ := hwf₁.toWellFormed.cyclicSetsAgree
  have hk₁ : Env.SimKitB D Δ Γ Ω₁ := hinv₁.kitB
  have hdo₁ : Env.OuterProtForms D Δ Γ Ω₁ := by
    simpa [Env.consAnonList] using hinv₁.outerProtForms
  have hinv₁c := hinv₁
  obtain ⟨⟨-, hanon₁, hfrozen₁, hanch₁⟩, hclosed₁, -, hhw₁Held, hpin₁Held⟩ := hinv₁
  replace hfrozen₁ := hfrozen₁.stored
  replace hanch₁ := hanch₁.stored
  have hhw₁ : Env.HiddenWf Γ Ω₁ := by simpa [Env.consAnonList] using hhw₁Held
  have hleH : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω₁) := by
    rw [hΩ₁.hctx]
    exact Env.hctx_le_hctx Γ Ω
  obtain ⟨b₁, hpl₁, hb₁⟩ := hpl.cyclicSetsEq hΩ₁ hagree₁
  have hb₁' := Value.eq_shrBorrow_of_eraseCyclicSets hb₁.symm
  subst hb₁'
  obtain ⟨x, hx, hxe⟩ := hloan.cyclicSetsEq hΩ₁
  obtain ⟨u_l, rfl, hu_l⟩ := Value.eq_shrLoan_of_eraseCyclicSets hxe.symm
  obtain ⟨v_a, hpe₁, -⟩ := hpe.cyclicSetsEq hΩ₁ hagree₁
    (hx.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hu_l.symm
  rw [← (hΩ₁.hctx Γ)] at hpe₁
  have hrel_c₁ : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_out₁ τ_c :=
    SharedSubtypeVT.of_eraseCyclicSets hrel_c herase.symm
  obtain ⟨root, hlook, hpath, hjust⟩ := hres
  rw [← hΩ₁.hctx Γ] at hjust
  have hva : v_a = v_out₁ :=
    EnvRead.det (hpe₁.read_endpoint (hx.append (Read.shrLoan rfl rfl (Read.base rfl rfl))))
      (EnvRead.base hlook hpath.read)
  subst hva
  have hread_a : EnvRead Ω₁ π' v_a := EnvRead.base hlook hpath.read
  obtain ⟨ℓ', hfresh⟩ := exists_freshLoanSet Ω₁.loanSet
  have hfreshΩ : Ω₁.FreshLoan ℓ' := fun hmem =>
    hfresh (by simpa [Env.loanSet] using hmem)
  obtain ⟨out, hw⟩ := read_write_exists hpath.read (.shrLoan false ℓ' (some β) v_a)
  have hwrite : EnvWrite Ω₁ π' (.shrLoan false ℓ' (some β) v_a)
      (Ω₁.update π'.pos out) := .base hlook hw rfl
  have hclosed₁' : Env.ClosedCycles Ω₁ := by
    simpa [Env.consAnonList] using hclosed₁
  obtain ⟨hwf', hanon', hfrozen', hclosed', hto⟩ :=
    hiddenWrap_preserves hwf₁ hanon₁ hfrozen₁ hclosed₁' hlook hpath hjust hβ hfreshΩ hwrite
  have hanch' : Env.OuterAnchAtP_m160A (Env.hctx Γ Ω₁).frozen (Ω₁.update π'.pos out) :=
    hanch₁.update hlook fun _ _ _ hok => hok.shrWrap_m160A hpath.read hw
  have hhw' : Env.HiddenWf Γ (Ω₁.update π'.pos out) :=
    hhw₁.hiddenWrap hlook hpath.read hwrite
  have hhidΩ' : (Ω₁.update π'.pos out).hidden = Ω₁.hidden :=
    EnvWrite.hidden_eq hwrite hread_a (by simp only [Value.hidden])
  let target := Value.shrBorrow ℓ' β τ_c (some β) τ_c
  have hwfτc : BC.Ty.WellFormed D Δ.toBC τ_c :=
    hrel_c.wellFormedWF hwf.declsWf hwf_out
  have hβE : LftLive (Env.hctx Γ (Ω₁.update π'.pos out)) β :=
    BC.LftLive.hctx hβ
  have hwfTarget : target.WellFormed D Δ (Env.hctx Γ (Ω₁.update π'.pos out)) ∅ :=
    ⟨BC.LftLe.refl, BC.SubtypeM.refl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes (Env.hctx Γ (Ω₁.update π'.pos out)) :=
    have hal_cE : τ_c.ValidLifetimes (Env.hctx Γ (Ω₁.update π'.pos out)) :=
      BC.Ty.ValidLifetimes.hctx hal_c
    ⟨hβE, hal_cE, BC.LftValid_some.mpr hβE, hal_cE⟩
  have hrelE : SharedSubtypeVT D Δ (Env.hctx Γ (Ω₁.update π'.pos out)) v_a τ_c := by
    rw [(EnvWrite.hctx_eq hwrite hread_a (by simp [Value.folds])),
      (hΩ₁.hctx Γ)]
    exact hrel_c₁
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ (Env.consAnon target (Ω₁.update π'.pos out)) :=
    wf_consAnon_shrBorrow_existing hwf' hwfTarget halTarget
      ⟨π', false, some β, v_a, hwrite.read_written, BC.LftLe.refl, hrelE⟩
  have heval : EvalRv D Δ Γ Ω (.shrBorrow (p ++ .deref :: P)) target
      (Ω₁.update π'.pos out) :=
    .shrBorrowBorrow rfl henl hpl₁ hx hβ (hleH.lftLe (BC.LftLe.trans hαβH hα₀α))
      (hpe₁.mono (Env.hctx_le_hctx Γ Ω₁)) (hrel_c₁.mono hleH) hal_c hfreshΩ hwrite rfl
  have hfrozenT : Env.OuterFramesFrozen (Env.hctx Γ Ω₁)
      (Env.consAnon target (Ω₁.update π'.pos out)) :=
    hfrozen'.of_outFrames (fun q hq => by
      rwa [show (Env.consAnon target (Ω₁.update π'.pos out)).outFrames =
          (Ω₁.update π'.pos out).outFrames from
        Env.outFrames_consAnonList [target] _] at hq)
  have hanchT : Env.OuterAnchAtP_m160A (Env.hctx Γ Ω₁).frozen
      (Env.consAnon target (Ω₁.update π'.pos out)) :=
    hanch'.of_outFrames (fun q hq => by
      rwa [show (Env.consAnon target (Ω₁.update π'.pos out)).outFrames =
          (Ω₁.update π'.pos out).outFrames from
        Env.outFrames_consAnonList [target] _] at hq)
  refine ⟨_, target, heval, ?_, hto.trans hΩ₁.toBC.symm,
    (by simp only [target, Value.toBC]; rfl)⟩
  have hHres : ∀ a, a ∈ (Env.consAnon target (Ω₁.update π'.pos out)).hidden ↔ a ∈ Ω₁.hidden :=
    fun a => by simp only [Env.hidden_consAnon, hhidΩ', target, Value.hidden, List.nil_append]
  have hAres := hwrite.anchors_mem_iff_push (w := target) hread_a
    (by simp [Value.anchorList, Value.folds]) (by simp [target, Value.anchorList, Value.folds])
  have hkT : Env.SimKitB D Δ Γ (Env.consAnon target (Ω₁.update π'.pos out)) :=
    Env.SimKitB.hiddenWrapPush ℓ' (some β) hk₁ hread_a hwrite hHres hAres
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ _ h => by simp [target] at h)
      (fun _ _ _ _ _ _ _ _ h => by simp [target] at h)
  /- The kill-step kit: the wrapped binding reads back (`Value.OuterBackLS.hiddenWrap`), then the
     plain target is pushed. -/
  have hks : Env.SimKitKS D Δ Γ [target] (Ω₁.update π'.pos out) := by
    obtain ⟨⟨bW, rW⟩, hgetW, hrW⟩ := Option.map_eq_some_iff.mp hlook
    simp only at hrW
    subst hrW
    exact (Env.SimKitKS.update_of_backLS hinv₁c hgetW (fun a => by rw [hhidΩ'])
      (hwrite.anchors_mem_iff hread_a (by simp [Value.anchorList, Value.folds]))
      (Value.OuterBackLS.hiddenWrap hw hpath.read)).push_kst (by simp [target, Value.hidden])
  /- F‴ₕ (round m208A): across the hidden wrap (`Value.OuterBackLS.hiddenWrap`), then the plain
     target, holding no mutable borrow, is pushed. -/
  have hfvaT : Env.FksViewHidUnprot_m112D D Δ Γ
      (Env.consAnonList [target] (Ω₁.update π'.pos out)) := by
    obtain ⟨⟨bW, rW⟩, hgetW, hrW⟩ := Option.map_eq_some_iff.mp hlook
    simp only at hrW
    subst hrW
    exact Env.FksViewHidUnprot_m112D.consAnon_m114D
      ((show Env.FksViewHidUnprot_m112D D Δ Γ Ω₁ by
          simpa only [Env.consAnonList_nil] using hinv₁c.fksViewHidUnprot).update_of_backL_m114D
        hgetW (fun a => by rw [hhidΩ'])
        (hwrite.anchors_mem_iff hread_a (by simp [Value.anchorList, Value.folds]))
        (Value.OuterBackLS.hiddenWrap hw hpath.read))
      (by simp [target, Value.hidden])
      (fun P ℓ₀ α₀ a τ_p_0 τ_p₀ w₀ hr _ _ => absurd hr (Read.no_mutBorrow_of_leaf
        (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => by simp [target] at h) P ℓ₀ α₀ (some a) τ_p_0 τ_p₀ w₀))
  /- `loans_landed` across the hidden wrap (round m8): a shared loan node inserted, at any
     frame (`Env.LoansLanded.slIns_tuD`). -/
  have hloT : Env.LoansLandedOuter D Γ (Env.consAnonList [target] (Ω₁.update π'.pos out)) :=
    Env.LoansLandedOuter.slIns_m98I (by simpa [Env.consAnonList] using hinv₁c.loansLandedOuter)
      hlook hpath.read hw hHres hAres
  have hploT : Env.PromiseLandedOuter D Γ (Env.consAnonList [target] (Ω₁.update π'.pos out)) :=
    Env.PromiseLandedOuter.slIns_m98I
      (by simpa [Env.consAnonList] using hinv₁c.promiseLandedOuter) hlook hpath.read hw hHres hAres
  refine Env.SimInvariant.PreFlip.toSimBO_m90I (hlo := hloT) (hplo := hploT)
      (hkh := ⟨hkT.pmbAnchorsHidden, hkT.phiFoldExists, Env.OuterProtForms.hiddenWrapPush hdo₁ hlook
      hpath.read hw hHres hAres⟩) (hks := hks) (hfva := hfvaT)
      /- round m248B: `outer_unexposed` across the hidden wrap (a shared loan node inserted at
         any frame) and the push of the new borrow -/
      (hou := Env.MembersUnexposed_m210C.slInsPush_m248B
        (by simpa [Env.consAnonList] using hinv₁c.outerUnexposed) hlook hpath.read hw hAres)
      /- round m354A: `outer_nf_syn` across the hidden wrap (a shared loan inserted, any frame) -/
      (hnf := Env.OuterNFSyn_m349I.slInsPush_m354A
        (by simpa [Env.consAnonList] using hinv₁c.outerNFSyn) hlook hpath.read hw hHres hAres)
      /- round m367B: `outer_mb_syn` likewise -/
      /- round m418B: `rb_hidden_eq` (a shared loan inserted around the place's value, the new
         shared borrow pushed) -/
      (hrb := (show Env.RbHiddenEq Ω₁ by simpa [Env.consAnonList] using hinv₁c.rbHiddenEq)
        |>.borrowPush_m418B hread_a hwrite (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun e c he => by
          cases e with
          | loan =>
              simp only [Value.childAt] at he
              exact (Option.some.inj he).symm
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he)
        (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by simp [target] at he) (fun e c he => absurd he (by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]))
        fun a ha => (hHres a).mp ha)
      (hmb := Env.OuterMbSyn_m353I.slInsPush_m367B
        (by simpa [Env.consAnonList] using hinv₁c.outerMbSyn) hlook hpath.read hw hHres hAres)
      (hpin2V := (show Env.CurHiddenPinned2V Γ Ω₁ by
          simpa only [Env.consAnonList_nil] using hinv₁c.curHiddenPinned2V).wrapPush (E := .loan)
        hread_a hwrite
        (fun e d h => by
          cases e with
          | loan => simp [Value.childAt] at h; exact ⟨rfl, h.symm⟩
          | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (by simp [Value.childAt]) (fun _ _ _ _ _ _ h => by cases h) hHres hAres)
      (hhpin2V := (Env.HeldHiddenPinned2V.nil Γ Ω₁).cons_of_noMutBorrow hHres hAres
        (fun P ℓ' α₀ a τ₀ τ w hr => Read.no_mutBorrow_of_leaf
          (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ h => by simp [target] at h) P ℓ' α₀ (some a) τ₀ τ w hr))
      (hvf := by
    simpa [Env.consAnonList] using
      (hvf₁.write_stable hwf₁.toWellFormed hread_a hwrite (by simp [Call.varPayloads])
        fun hv hrd hwr => hv.write hrd hwr fun hf => ⟨Or.inl rfl, hf⟩).consAnon
        (v := target) (by simp [target, Call.varPayloads])) (hk := hkT)
    (hhh := Env.HeldHiddenWf.single hhw₁ (fun a ha => (hHres a).mp ha) (fun a ha => by
      simp only [target, Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at ha
      rcases ha with ha | ha
      · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
        subst ha
        exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hβ)
      · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _
          (BC.Ty.ValidLifetimes.live_of_mem τ_c hal_c ha)))) ?_
  exact ⟨⟨by simpa [Env.consAnonList, target] using hwfResult,
      fun hm hb => by
        rw [show Env.consAnonList [target] (Ω₁.update π'.pos out) =
            Env.consAnon target (Ω₁.update π'.pos out) from rfl,
          Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden]),
          (EnvWrite.hctx_eq hwrite hread_a (by simp [Value.folds]))]
        exact hanon' hm hb,
      by simpa [Env.consAnonList] using hfrozenT.toOuterFrozen (Env.hctx_frozen_le_of_eq
        ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
          (EnvWrite.hctx_eq hwrite (.base hlook hpath.read) (by simp [Value.folds])))),
      (by
        simpa [Env.consAnonList] using hanchT.toStored (Env.hctx_frozen_le_of_eq
          ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
          (EnvWrite.hctx_eq hwrite (.base hlook hpath.read) (by simp [Value.folds])))))⟩,
    Env.ClosedCycles.consAnon (w := target) hclosed' Value.ClosedCycles.shrBorrow,
    heval.borrowDepAcyclic hacyc hwfResult.toWellFormed,
    by simpa [Env.consAnonList] using hhw'.consAnon (v := target) rfl trivial,
    (Env.selfrefFields_rvShrBorrowHidden hread_a hwrite
      ⟨Env.HiddenPinned.of_cyclicSetsEq hpin hΩ₁, Env.PinnedLinks.of_cyclicSetsEq hlinks hΩ₁,
        Env.FrozenKillStepsHeld.of_cyclicSetsEq_nil hfks hΩ₁⟩).1,
    (Env.selfrefFields_rvShrBorrowHidden hread_a hwrite
      ⟨Env.HiddenPinned.of_cyclicSetsEq hpin hΩ₁, Env.PinnedLinks.of_cyclicSetsEq hlinks hΩ₁,
        Env.FrozenKillStepsHeld.of_cyclicSetsEq_nil hfks hΩ₁⟩).2.1,
    (Env.selfrefFields_rvShrBorrowHidden hread_a hwrite
      ⟨Env.HiddenPinned.of_cyclicSetsEq hpin hΩ₁, Env.PinnedLinks.of_cyclicSetsEq hlinks hΩ₁,
        Env.FrozenKillStepsHeld.of_cyclicSetsEq_nil hfks hΩ₁⟩).2.2,
    (Env.OuterRevealedCovered.hiddenWrap (horc.of_cyclicSetsEq hΩ₁) hlook hpath hwrite).consAnonList
      (held := []) (held' := [target]) (Ω' := Ω₁.update π'.pos out) (fun q hq => hq)
      (fun a => by
        rw [show Env.consAnonList [target] (Ω₁.update π'.pos out) =
          Env.consAnon target (Ω₁.update π'.pos out) from rfl, Env.hidden_consAnon]
        exact Iff.rfl)
      (by
        rw [show Env.consAnonList [target] (Ω₁.update π'.pos out) =
          Env.consAnon target (Ω₁.update π'.pos out) from rfl,
          Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden]),
          Env.consAnonList_nil]
        rfl),
    (Env.AnchorsContained.envWrite
      (Env.AnchorsContained.of_cyclicSetsEq (show Env.AnchorsContained Γ Ω from hac) hΩ₁)
      hwrite (.base hlook hpath.read) (fun a => by
        rw [EnvWrite.hidden_eq hwrite (.base hlook hpath.read) (by simp only [Value.hidden])])
      (List.Subperm.refl _)
      ((EnvRead.base hlook hpath.read).anchorsContained
        (Env.AnchorsContained.of_cyclicSetsEq (show Env.AnchorsContained Γ Ω from hac) hΩ₁))
      (fun _ h => h)).consAnon (v := target) rfl trivial,
      hp2₁.wrapPush (E := .loan) hread_a hwrite
        (fun e d h => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.childAt])
        (by simp [Value.childAt]) (fun _ _ _ _ _ _ h => by cases h)
        (fun a => by simp only [Env.hidden_consAnon, Env.consAnonList_nil, hhidΩ', target,
          Value.hidden, List.nil_append])
        (hwrite.anchors_mem_iff_push hread_a (by simp [Value.anchorList, Value.folds])
          (by simp [target, Value.anchorList, Value.folds])),
      Env.AnchorsAcyclicW.ofReal (haa₁.writePush hread_a hwrite
        (fun q hq => by simpa [target, Value.anchorList, Value.folds] using hq)),
      Env.FrozenKillSteps2W.ofReal ((hf2.of_cyclicSetsEq_nil hΩ₁).rvShrBorrowHidden hread_a hwrite),
      by
        have hup₁ : Env.UpWf Γ Ω₁ := by simpa only [Env.consAnonList_nil] using hinv₁c.upWf
        refine hup₁.congr (by simp) (fun a ha => (hHres a).mpr ha) (fun q hq => (hAres q).mp hq)
          fun x w hb β' hβ' => ?_
        rw [Env.consAnonList_cons, Env.consAnonList_nil, Env.bindings_consAnon, List.mem_cons] at hb
        rcases hb with hne | hb
        · cases hne
        · obtain ⟨⟨bW, rW⟩, hgetW, hrW⟩ := Option.map_eq_some_iff.mp hlook
          simp only at hrW
          subst hrW
          rw [Env.bindings_update Ω₁ π'.pos out hgetW] at hb
          rcases List.mem_or_eq_of_mem_set hb with hm | heq
          · exact ⟨x, w, hm, hβ'⟩
          · injection heq with hb' hw'
            subst hb' hw'
            exact ⟨x, rW, List.mem_of_getElem? hgetW,
              by rwa [hw.toBC_congr hpath.read (by simp [Value.toBC])] at hβ'⟩⟩

theorem rvShrBorrowLoan_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime} {τ_l τ_a τ_c : BC.Ty}
    {π : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .noDerefShr
      (.shrLoan (some α) τ_l) π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Ty.PlaceProj Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Ty.ValidLifetimes Γ τ_c) :
    RvSim D Δ Γ Ω (.shrBorrow (p ++ P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  have hinv₀ := hinv
  have hf2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := hinv.fks2
  obtain ⟨⟨hwfHeld, hanon, hfrozen, hanch⟩, hclosed, hacyc, hhwHeld, hpin, hlinks, hfks, horc, hac⟩ := hinv
  replace hfrozen := hfrozen.stored
  replace hanch := hanch.stored
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hhwHeld
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi_p⟩ := π
  obtain ⟨v, i_l, Pi_l, hpl, hto, hal, -, hreal, hnh⟩ :=
    BorrowCheck.LLBCA.access_toBC_noShrDeref hwf hhw hclosed hacc
  have hEl : EnvRead Ω ⟨i_l, Pi_l⟩ v :=
    place_noShrDeref_envRead hclosed hpl
  have hncl :
      PathElem.cycle ∉ (⟨i_l, Pi_l⟩ : Path).projs := by
    cases hEl with
    | base hlook _ => exact (hreal _ hlook).cycle_not_mem
  obtain ⟨Α_v, hwf_v⟩ := hwf.wellFormed_of_envRead_hctx hEl
  obtain ⟨ℓ, v_l, rfl, hto_l⟩ :=
    (toBC_shrLoan_inv (α := some α) hwf_v.fnPtrShaped hto).resolve_right
      (fun hhidden => by
        rcases hhidden with hmut | hcyc | ⟨ℓ_h, α_h, w_h, hv_h, -⟩ | hr
        · exact hiddenLoan_absurd hclosed hncl hEl
            hwf_v (hwf.allLive_read_hctx hEl) (Or.inl hmut)
        · exact hiddenLoan_absurd hclosed hncl hEl
            hwf_v (hwf.allLive_read_hctx hEl) (Or.inr hcyc)
        · exact hnh ℓ_h α_h w_h hv_h
        · exact hr.not_plain hwf_v (hwf.allLive_read_hctx hEl) trivial)
  have halAccess : BC.Ty.ValidLifetimes Γ (.shrLoan (some α) τ_l) :=
    access_toBC_allLive hwf hhw hacc
  have hread_l :
      EnvRead Ω ((⟨i_l, Pi_l⟩ : Path) ++ [PathElem.loan]) v_l :=
    hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨Α_l, hwf_vl⟩ := hwf.wellFormed_of_envRead_hctx hread_l
  have hrel_l : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_l τ_l := by
    rw [← hto_l]
    exact hwf_vl.shared_toBC hwf.declsWf
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := hhw.not_live
  have hβX : ∀ a, some β = some a → a ∉ Ω.hidden := fun a ha hm => by
    cases ha
    exact hX _ hm hβ
  have hτlX : ∀ x ∈ Ω.hidden, x ∉ τ_l.lifetimes := fun x hx hm =>
    hX x hx (BC.Ty.lifetimes_allLive halAccess.unfoldStep.2 x hm)
  obtain ⟨v_out, π', hpe, hrel_out, -⟩ :=
    placeEval_shared_subtype_hctx hwf hacyc
      (BC.Access.hctx hX hproj hτlX (fun b hb hm => by cases hb; exact hX _ hm hβ))
      (.deref β rfl rfl) v_l hrel_l
      ((⟨i_l, Pi_l⟩ : Path) ++ [PathElem.loan])
      ((⟨i_l, Pi_l⟩ : Path) ++ [PathElem.loan])
      (BC.Ty.ValidLifetimes.hctx halAccess.unfoldStep.2) hread_l
  obtain ⟨Α_out, hwf_out⟩ :=
    hwf.wellFormed_of_envRead_hctx
      (hpe.envRead_output hread_l).choose_spec
  have hwτa := hrel_out.wellFormedWF hwf.declsWf hwf_out
  have hcτc : τ_c.Closed :=
    (BorrowCheck.BC.SharedSubtype.closed_iff hwf.declsWf hss).mp (BC.Ty.WellFormed.closed _ hwτa)
  have hrel_c :=
    SharedSubtypeVT.trans hwf.declsWf hwf_out hrel_out
      (BC.SharedSubtype.hctx_hidden hwf.declsWf
        (fun x hx ha => hX x hx (BC.Ty.lifetimes_allLive halAccess.unfoldStep.2 x
          (BC.Access.lifetimes_subset hproj ha)))
        (fun x hx ha => hX x hx (BC.Ty.lifetimes_allLive hal_c x ha))
        hwτa.toL (BC.Ty.WellFormed.closed _ hwτa) hcτc hss)
  obtain ⟨Ω₁, v_out₁, henl, hinv₁, hΩ₁, hres, herase⟩ :=
    hpe.enlargeWalk hβ rfl rfl (Env.CyclicSetsEq.refl Ω) hinv₀ rfl
      (hcsk := Env.cyclicSetsLandingKit_m12)
      (hiddenWrapSite_enterLoan_read hwf (BC.LftLive.hctx hβ) hEl
        (BC.LftLe.hctx_of_not_hidden hX hαβ hβX))
  have hvf₁ : Env.VarPayloadsFrozen Γ Ω₁ := by simpa [Env.consAnonList] using hinv₁.varFrozen
  have hwf₁ := hinv₁.wellFormedAndLive
  have haa₁ : Env.AnchorsAcyclic Ω₁ := by simpa [Env.consAnonList] using hinv₁.anchorsAcyclic.real
  have hp2₁ : Env.HiddenPinned2W Γ Ω₁ := hinv₁.hiddenPinned2
  have hagree₁ := hwf₁.toWellFormed.cyclicSetsAgree
  have hk₁ : Env.SimKitB D Δ Γ Ω₁ := hinv₁.kitB
  have hdo₁ : Env.OuterProtForms D Δ Γ Ω₁ := by
    simpa [Env.consAnonList] using hinv₁.outerProtForms
  have hinv₁c := hinv₁
  obtain ⟨⟨-, hanon₁, hfrozen₁, hanch₁⟩, hclosed₁, -, hhw₁Held, hpin₁Held⟩ := hinv₁
  replace hfrozen₁ := hfrozen₁.stored
  replace hanch₁ := hanch₁.stored
  have hhw₁ : Env.HiddenWf Γ Ω₁ := by simpa [Env.consAnonList] using hhw₁Held
  have hleH : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω₁) := by
    rw [hΩ₁.hctx]
    exact Env.hctx_le_hctx Γ Ω
  obtain ⟨x, hpl₁, hxe⟩ := hpl.cyclicSetsEq hΩ₁ hagree₁
  obtain ⟨u_l, rfl, hu_l⟩ := Value.eq_shrLoan_of_eraseCyclicSets hxe.symm
  have hclosed₁' : Env.ClosedCycles Ω₁ := by
    simpa [Env.consAnonList] using hclosed₁
  have hx : EnvRead Ω₁ ⟨i_l, Pi_l⟩ (.shrLoan true ℓ (some α) u_l) :=
    place_noShrDeref_envRead hclosed₁' hpl₁
  obtain ⟨v_a, hpe₁, -⟩ := hpe.cyclicSetsEq hΩ₁ hagree₁
    (hx.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hu_l.symm
  rw [← (hΩ₁.hctx Γ)] at hpe₁
  have hrel_c₁ : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_out₁ τ_c :=
    SharedSubtypeVT.of_eraseCyclicSets hrel_c herase.symm
  obtain ⟨root, hlook, hpath, hjust⟩ := hres
  rw [← hΩ₁.hctx Γ] at hjust
  have hva : v_a = v_out₁ :=
    EnvRead.det (hpe₁.read_endpoint (hx.append (Read.shrLoan rfl rfl (Read.base rfl rfl))))
      (EnvRead.base hlook hpath.read)
  subst hva
  have hread_a : EnvRead Ω₁ π' v_a := EnvRead.base hlook hpath.read
  obtain ⟨ℓ', hfresh⟩ := exists_freshLoanSet Ω₁.loanSet
  have hfreshΩ : Ω₁.FreshLoan ℓ' := fun hmem =>
    hfresh (by simpa [Env.loanSet] using hmem)
  obtain ⟨out, hw⟩ := read_write_exists hpath.read (.shrLoan false ℓ' (some β) v_a)
  have hwrite : EnvWrite Ω₁ π' (.shrLoan false ℓ' (some β) v_a)
      (Ω₁.update π'.pos out) := .base hlook hw rfl
  obtain ⟨hwf', hanon', hfrozen', hclosed', hto'⟩ :=
    hiddenWrap_preserves hwf₁ hanon₁ hfrozen₁ hclosed₁' hlook hpath hjust hβ hfreshΩ hwrite
  have hanch' : Env.OuterAnchAtP_m160A (Env.hctx Γ Ω₁).frozen (Ω₁.update π'.pos out) :=
    hanch₁.update hlook fun _ _ _ hok => hok.shrWrap_m160A hpath.read hw
  have hhw' : Env.HiddenWf Γ (Ω₁.update π'.pos out) :=
    hhw₁.hiddenWrap hlook hpath.read hwrite
  have hhidΩ' : (Ω₁.update π'.pos out).hidden = Ω₁.hidden :=
    EnvWrite.hidden_eq hwrite hread_a (by simp only [Value.hidden])
  let target := Value.shrBorrow ℓ' β τ_c (some β) τ_c
  have hwfτc : BC.Ty.WellFormed D Δ.toBC τ_c :=
    hrel_c.wellFormedWF hwf.declsWf hwf_out
  have hβE : LftLive (Env.hctx Γ (Ω₁.update π'.pos out)) β :=
    BC.LftLive.hctx hβ
  have hwtTarget : target.WellFormed D Δ (Env.hctx Γ (Ω₁.update π'.pos out)) ∅ :=
    ⟨.refl, .refl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes (Env.hctx Γ (Ω₁.update π'.pos out)) :=
    have hal_cE : τ_c.ValidLifetimes (Env.hctx Γ (Ω₁.update π'.pos out)) :=
      BC.Ty.ValidLifetimes.hctx hal_c
    ⟨hβE, hal_cE, BC.LftValid_some.mpr hβE, hal_cE⟩
  have hrelE : SharedSubtypeVT D Δ (Env.hctx Γ (Ω₁.update π'.pos out)) v_a τ_c := by
    rw [(EnvWrite.hctx_eq hwrite hread_a (by simp [Value.folds])),
      (hΩ₁.hctx Γ)]
    exact hrel_c₁
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ (Env.consAnon target (Ω₁.update π'.pos out)) :=
    wf_consAnon_shrBorrow_existing hwf' hwtTarget halTarget
      ⟨π', false, some β, v_a, hwrite.read_written, BC.LftLe.refl, hrelE⟩
  have heval : EvalRv D Δ Γ Ω (.shrBorrow (p ++ P)) target (Ω₁.update π'.pos out) :=
    .shrBorrowLoan rfl henl hpl₁ hβ hαβ (hpe₁.mono (Env.hctx_le_hctx Γ Ω₁))
      (hrel_c₁.mono hleH) hal_c hfreshΩ hwrite rfl
  have hfrozenT : Env.OuterFramesFrozen (Env.hctx Γ Ω₁)
      (Env.consAnon target (Ω₁.update π'.pos out)) :=
    hfrozen'.of_outFrames (fun q hq => by
      rwa [show (Env.consAnon target (Ω₁.update π'.pos out)).outFrames =
          (Ω₁.update π'.pos out).outFrames from
        Env.outFrames_consAnonList [target] _] at hq)
  have hanchT : Env.OuterAnchAtP_m160A (Env.hctx Γ Ω₁).frozen
      (Env.consAnon target (Ω₁.update π'.pos out)) :=
    hanch'.of_outFrames (fun q hq => by
      rwa [show (Env.consAnon target (Ω₁.update π'.pos out)).outFrames =
          (Ω₁.update π'.pos out).outFrames from
        Env.outFrames_consAnonList [target] _] at hq)
  refine ⟨_, target, heval, ?_, hto'.trans hΩ₁.toBC.symm,
    (by simp only [target, Value.toBC]; rfl)⟩
  have hHres : ∀ a, a ∈ (Env.consAnon target (Ω₁.update π'.pos out)).hidden ↔ a ∈ Ω₁.hidden :=
    fun a => by simp only [Env.hidden_consAnon, hhidΩ', target, Value.hidden, List.nil_append]
  have hAres := hwrite.anchors_mem_iff_push (w := target) hread_a
    (by simp [Value.anchorList, Value.folds]) (by simp [target, Value.anchorList, Value.folds])
  have hkT : Env.SimKitB D Δ Γ (Env.consAnon target (Ω₁.update π'.pos out)) :=
    Env.SimKitB.hiddenWrapPush ℓ' (some β) hk₁ hread_a hwrite hHres hAres
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ _ h => by simp [target] at h)
      (fun _ _ _ _ _ _ _ _ h => by simp [target] at h)
  /- The kill-step kit: the wrapped binding reads back (`Value.OuterBackLS.hiddenWrap`), then the
     plain target is pushed. -/
  have hks : Env.SimKitKS D Δ Γ [target] (Ω₁.update π'.pos out) := by
    obtain ⟨⟨bW, rW⟩, hgetW, hrW⟩ := Option.map_eq_some_iff.mp hlook
    simp only at hrW
    subst hrW
    exact (Env.SimKitKS.update_of_backLS hinv₁c hgetW (fun a => by rw [hhidΩ'])
      (hwrite.anchors_mem_iff hread_a (by simp [Value.anchorList, Value.folds]))
      (Value.OuterBackLS.hiddenWrap hw hpath.read)).push_kst (by simp [target, Value.hidden])
  /- F‴ₕ (round m208A): across the hidden wrap (`Value.OuterBackLS.hiddenWrap`), then the plain
     target, holding no mutable borrow, is pushed. -/
  have hfvaT : Env.FksViewHidUnprot_m112D D Δ Γ
      (Env.consAnonList [target] (Ω₁.update π'.pos out)) := by
    obtain ⟨⟨bW, rW⟩, hgetW, hrW⟩ := Option.map_eq_some_iff.mp hlook
    simp only at hrW
    subst hrW
    exact Env.FksViewHidUnprot_m112D.consAnon_m114D
      ((show Env.FksViewHidUnprot_m112D D Δ Γ Ω₁ by
          simpa only [Env.consAnonList_nil] using hinv₁c.fksViewHidUnprot).update_of_backL_m114D
        hgetW (fun a => by rw [hhidΩ'])
        (hwrite.anchors_mem_iff hread_a (by simp [Value.anchorList, Value.folds]))
        (Value.OuterBackLS.hiddenWrap hw hpath.read))
      (by simp [target, Value.hidden])
      (fun P ℓ₀ α₀ a τ_p_0 τ_p₀ w₀ hr _ _ => absurd hr (Read.no_mutBorrow_of_leaf
        (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => by simp [target] at h) P ℓ₀ α₀ (some a) τ_p_0 τ_p₀ w₀))
  /- `loans_landed` across the hidden wrap (round m8): a shared loan node inserted, at any
     frame (`Env.LoansLanded.slIns_tuD`). -/
  have hloT : Env.LoansLandedOuter D Γ (Env.consAnonList [target] (Ω₁.update π'.pos out)) :=
    Env.LoansLandedOuter.slIns_m98I (by simpa [Env.consAnonList] using hinv₁c.loansLandedOuter)
      hlook hpath.read hw hHres hAres
  have hploT : Env.PromiseLandedOuter D Γ (Env.consAnonList [target] (Ω₁.update π'.pos out)) :=
    Env.PromiseLandedOuter.slIns_m98I
      (by simpa [Env.consAnonList] using hinv₁c.promiseLandedOuter) hlook hpath.read hw hHres hAres
  refine Env.SimInvariant.PreFlip.toSimBO_m90I (hlo := hloT) (hplo := hploT)
      (hkh := ⟨hkT.pmbAnchorsHidden, hkT.phiFoldExists, Env.OuterProtForms.hiddenWrapPush hdo₁ hlook
      hpath.read hw hHres hAres⟩) (hks := hks) (hfva := hfvaT)
      /- round m248B: `outer_unexposed` across the hidden wrap (a shared loan node inserted at
         any frame) and the push of the new borrow -/
      (hou := Env.MembersUnexposed_m210C.slInsPush_m248B
        (by simpa [Env.consAnonList] using hinv₁c.outerUnexposed) hlook hpath.read hw hAres)
      /- round m354A: `outer_nf_syn` across the hidden wrap (a shared loan inserted, any frame) -/
      (hnf := Env.OuterNFSyn_m349I.slInsPush_m354A
        (by simpa [Env.consAnonList] using hinv₁c.outerNFSyn) hlook hpath.read hw hHres hAres)
      /- round m367B: `outer_mb_syn` likewise -/
      /- round m418B: `rb_hidden_eq` (a shared loan inserted around the place's value, the new
         shared borrow pushed) -/
      (hrb := (show Env.RbHiddenEq Ω₁ by simpa [Env.consAnonList] using hinv₁c.rbHiddenEq)
        |>.borrowPush_m418B hread_a hwrite (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun e c he => by
          cases e with
          | loan =>
              simp only [Value.childAt] at he
              exact (Option.some.inj he).symm
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he)
        (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by simp [target] at he) (fun e c he => absurd he (by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]))
        fun a ha => (hHres a).mp ha)
      (hmb := Env.OuterMbSyn_m353I.slInsPush_m367B
        (by simpa [Env.consAnonList] using hinv₁c.outerMbSyn) hlook hpath.read hw hHres hAres)
      (hpin2V := (show Env.CurHiddenPinned2V Γ Ω₁ by
          simpa only [Env.consAnonList_nil] using hinv₁c.curHiddenPinned2V).wrapPush (E := .loan)
        hread_a hwrite
        (fun e d h => by
          cases e with
          | loan => simp [Value.childAt] at h; exact ⟨rfl, h.symm⟩
          | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (by simp [Value.childAt]) (fun _ _ _ _ _ _ h => by cases h) hHres hAres)
      (hhpin2V := (Env.HeldHiddenPinned2V.nil Γ Ω₁).cons_of_noMutBorrow hHres hAres
        (fun P ℓ' α₀ a τ₀ τ w hr => Read.no_mutBorrow_of_leaf
          (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ h => by simp [target] at h) P ℓ' α₀ (some a) τ₀ τ w hr))
      (hvf := by
    simpa [Env.consAnonList] using
      (hvf₁.write_stable hwf₁.toWellFormed hread_a hwrite (by simp [Call.varPayloads])
        fun hv hrd hwr => hv.write hrd hwr fun hf => ⟨Or.inl rfl, hf⟩).consAnon
        (v := target) (by simp [target, Call.varPayloads])) (hk := hkT)
    (hhh := Env.HeldHiddenWf.single hhw₁ (fun a ha => (hHres a).mp ha) (fun a ha => by
      simp only [target, Value.toBC, BC.Ty.lifetimes, Finset.mem_union] at ha
      rcases ha with ha | ha
      · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ha
        subst ha
        exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _ hβ)
      · exact Or.inl (BC.LftCtx.live_sub_lifetimes Γ _
          (BC.Ty.ValidLifetimes.live_of_mem τ_c hal_c ha)))) ?_
  exact ⟨⟨by simpa [Env.consAnonList, target] using hwfResult,
      fun hm hb => by
        rw [show Env.consAnonList [target] (Ω₁.update π'.pos out) =
            Env.consAnon target (Ω₁.update π'.pos out) from rfl,
          Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden]),
          (EnvWrite.hctx_eq hwrite hread_a (by simp [Value.folds]))]
        exact hanon' hm hb,
      by simpa [Env.consAnonList] using hfrozenT.toOuterFrozen (Env.hctx_frozen_le_of_eq
        ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
          (EnvWrite.hctx_eq hwrite (.base hlook hpath.read) (by simp [Value.folds])))),
      (by
        simpa [Env.consAnonList] using hanchT.toStored (Env.hctx_frozen_le_of_eq
          ((Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden])).trans
          (EnvWrite.hctx_eq hwrite (.base hlook hpath.read) (by simp [Value.folds])))))⟩,
    Env.ClosedCycles.consAnon (w := target) hclosed' Value.ClosedCycles.shrBorrow,
    heval.borrowDepAcyclic hacyc hwfResult.toWellFormed,
    by simpa [Env.consAnonList] using hhw'.consAnon (v := target) rfl trivial,
    (Env.selfrefFields_rvShrBorrowHidden hread_a hwrite
      ⟨Env.HiddenPinned.of_cyclicSetsEq hpin hΩ₁, Env.PinnedLinks.of_cyclicSetsEq hlinks hΩ₁,
        Env.FrozenKillStepsHeld.of_cyclicSetsEq_nil hfks hΩ₁⟩).1,
    (Env.selfrefFields_rvShrBorrowHidden hread_a hwrite
      ⟨Env.HiddenPinned.of_cyclicSetsEq hpin hΩ₁, Env.PinnedLinks.of_cyclicSetsEq hlinks hΩ₁,
        Env.FrozenKillStepsHeld.of_cyclicSetsEq_nil hfks hΩ₁⟩).2.1,
    (Env.selfrefFields_rvShrBorrowHidden hread_a hwrite
      ⟨Env.HiddenPinned.of_cyclicSetsEq hpin hΩ₁, Env.PinnedLinks.of_cyclicSetsEq hlinks hΩ₁,
        Env.FrozenKillStepsHeld.of_cyclicSetsEq_nil hfks hΩ₁⟩).2.2,
    (Env.OuterRevealedCovered.hiddenWrap (horc.of_cyclicSetsEq hΩ₁) hlook hpath hwrite).consAnonList
      (held := []) (held' := [target]) (Ω' := Ω₁.update π'.pos out) (fun q hq => hq)
      (fun a => by
        rw [show Env.consAnonList [target] (Ω₁.update π'.pos out) =
          Env.consAnon target (Ω₁.update π'.pos out) from rfl, Env.hidden_consAnon]
        exact Iff.rfl)
      (by
        rw [show Env.consAnonList [target] (Ω₁.update π'.pos out) =
          Env.consAnon target (Ω₁.update π'.pos out) from rfl,
          Env.hctx_consAnon_of_hidden_nil (by simp [target, Value.hidden]),
          Env.consAnonList_nil]
        rfl),
    (Env.AnchorsContained.envWrite
      (Env.AnchorsContained.of_cyclicSetsEq (show Env.AnchorsContained Γ Ω from hac) hΩ₁)
      hwrite (.base hlook hpath.read) (fun a => by
        rw [EnvWrite.hidden_eq hwrite (.base hlook hpath.read) (by simp only [Value.hidden])])
      (List.Subperm.refl _)
      ((EnvRead.base hlook hpath.read).anchorsContained
        (Env.AnchorsContained.of_cyclicSetsEq (show Env.AnchorsContained Γ Ω from hac) hΩ₁))
      (fun _ h => h)).consAnon (v := target) rfl trivial,
      hp2₁.wrapPush (E := .loan) hread_a hwrite
        (fun e d h => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.childAt])
        (by simp [Value.childAt]) (fun _ _ _ _ _ _ h => by cases h)
        (fun a => by simp only [Env.hidden_consAnon, Env.consAnonList_nil, hhidΩ', target,
          Value.hidden, List.nil_append])
        (hwrite.anchors_mem_iff_push hread_a (by simp [Value.anchorList, Value.folds])
          (by simp [target, Value.anchorList, Value.folds])),
      Env.AnchorsAcyclicW.ofReal (haa₁.writePush hread_a hwrite
        (fun q hq => by simpa [target, Value.anchorList, Value.folds] using hq)),
      Env.FrozenKillSteps2W.ofReal ((hf2.of_cyclicSetsEq_nil hΩ₁).rvShrBorrowHidden hread_a hwrite),
      by
        have hup₁ : Env.UpWf Γ Ω₁ := by simpa only [Env.consAnonList_nil] using hinv₁c.upWf
        refine hup₁.congr (by simp) (fun a ha => (hHres a).mpr ha) (fun q hq => (hAres q).mp hq)
          fun x w hb β' hβ' => ?_
        rw [Env.consAnonList_cons, Env.consAnonList_nil, Env.bindings_consAnon, List.mem_cons] at hb
        rcases hb with hne | hb
        · cases hne
        · obtain ⟨⟨bW, rW⟩, hgetW, hrW⟩ := Option.map_eq_some_iff.mp hlook
          simp only at hrW
          subst hrW
          rw [Env.bindings_update Ω₁ π'.pos out hgetW] at hb
          rcases List.mem_or_eq_of_mem_set hb with hm | heq
          · exact ⟨x, w, hm, hβ'⟩
          · injection heq with hb' hw'
            subst hb' hw'
            exact ⟨x, rW, List.mem_of_getElem? hgetW,
              by rwa [hw.toBC_congr hpath.read (by simp [Value.toBC])] at hβ'⟩⟩

theorem rvMutBorrow_sim2_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {τ_p τ_c : BC.Ty} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env} (η : Equiv.Perm SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .mut τ_c π)
    (hcompat : BC.Compat D τ_p τ_c)
    (hwfτ : BC.Ty.ValidLifetimes Γ τ_p)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds η) π (.mutLoan (some α) τ_p) Ω_r')
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.mutBorrow p) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds η = Ω_r' ∧
      v.toBCWithSymbolicIds η = .mutBorrow (some β) τ_p τ_c ∧ Env.HeldPinned Γ [v] Ω' ∧
      Env.HeldPinned2 Γ [v] Ω' := by
  have hw := hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwc := access_toBCWithSymbolicIds_wellFormed η hw hacc
  have hcp : τ_p.Closed :=
    (hcompat.closed_iff hw.declsWf).mpr (access_toBCWithSymbolicIds_closed η hw hacc)
  have hwp := (BC.Compat.wellFormedL_iff hw.declsWf hcompat hcp).mpr hwc
  have ha₀ : BC.Env.PlaceProj Γ Ω.toBC p .mut (τ_c.substSymbolicIds η.symm) π := by
    simpa only [toBCWithSymbolicIds_perm_pullback] using hacc.substSymbolicIds η.symm
  have hwr₀ : BC.Env.Write Ω.toBC π (.mutLoan (some α) (τ_p.substSymbolicIds η.symm))
      (Ω_r'.substSymbolicIds η.symm) := by
    simpa only [toBCWithSymbolicIds_perm_pullback, BC.Ty.substSymbolicIds] using
      hwr.substSymbolicIds η.symm
  have hl₀ := (allValidLifetimes_substSymbolicIds η.symm Γ τ_p).mpr hwfτ
  have hup₀ : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ (Ω_r'.substSymbolicIds η.symm).bindings → γ ∉ τ'.lifetimes := by
    intro c hc γ hle x τ' hmem
    simp only [BC.Env.substSymbolicIds, List.mem_map] at hmem
    obtain ⟨⟨x₀, τ₀⟩, hmem₀, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [BC.Ty.lifetimes_substSymbolicIds]
    exact hup_r' c hc γ hle x₀ τ₀ hmem₀
  obtain ⟨Ω', v, he, hi, hb, ht, hp⟩ := rvMutBorrow_sim hinv ha₀
    (hcompat.substSymbolicIdsRec hwp hwc (BC.Ty.ClosedIn.toLCv hcp)
      (BC.Ty.ClosedIn.toLCv (access_toBCWithSymbolicIds_closed η hw hacc)) η.symm) hl₀ hβ hαβ hwr₀ hup₀
  refine ⟨Ω', v, he, hi, ?_, ?_, hp⟩
  · exact (congrArg (BC.Env.substSymbolicIds η) hb).trans (env_substSymbolicIds_perm_symm ..)
  · simpa only [Value.toBCWithSymbolicIds, BC.Ty.substSymbolicIds, substSymbolicIds_perm_symm] using
      congrArg (BC.Ty.substSymbolicIds η) ht

/-- `rvMutBorrow_sim2_of_permutation` without the P33 conjunct (for the framing callers). -/
theorem rvMutBorrow_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {τ_p τ_c : BC.Ty} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env} (η : Equiv.Perm SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .mut τ_c π)
    (hcompat : BC.Compat D τ_p τ_c)
    (hwfτ : BC.Ty.ValidLifetimes Γ τ_p)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds η) π (.mutLoan (some α) τ_p) Ω_r')
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.mutBorrow p) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds η = Ω_r' ∧
      v.toBCWithSymbolicIds η = .mutBorrow (some β) τ_p τ_c ∧ Env.HeldPinned Γ [v] Ω' := by
  obtain ⟨Ω', v, he, hi, hb, ht, hp, -⟩ :=
    rvMutBorrow_sim2_of_permutation η hinv hacc hcompat hwfτ hβ hαβ hwr hup_r'
  exact ⟨Ω', v, he, hi, hb, ht, hp⟩
theorem rvResBorrow_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {τ_p τ_c τ_f : BC.Ty} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env} (η : Equiv.Perm SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .mut τ_c π)
    (hα : LftLive Γ α) (hβ : LftLive Γ β) (hab : BC.LftLe Γ (some α) (some β))
    (hpc : BC.Compat D τ_p τ_c) (hpf : BC.Compat D τ_p τ_f)
    (halp : τ_p.ValidLifetimes Γ) (half : τ_f.ValidLifetimes Γ)
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds η) π
      (.resLoan (some α) τ_p τ_c (some β) τ_f) Ω_r')
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.resBorrow p) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds η = Ω_r' ∧
      v.toBCWithSymbolicIds η = .resBorrow (some α) τ_p (some β) τ_f := by
  have hw := hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwc := access_toBCWithSymbolicIds_wellFormed η hw hacc
  have hcp : τ_p.Closed :=
    (hpc.closed_iff hw.declsWf).mpr (access_toBCWithSymbolicIds_closed η hw hacc)
  have hwp := (BC.Compat.wellFormedL_iff hw.declsWf hpc hcp).mpr hwc
  have hwf := (BC.Compat.wellFormedL_iff hw.declsWf hpf hcp).mp hwp
  have ha₀ : BC.Env.PlaceProj Γ Ω.toBC p .mut (τ_c.substSymbolicIds η.symm) π := by
    simpa only [toBCWithSymbolicIds_perm_pullback] using hacc.substSymbolicIds η.symm
  have hwr₀ : BC.Env.Write Ω.toBC π
      (.resLoan (some α) (τ_p.substSymbolicIds η.symm) (τ_c.substSymbolicIds η.symm)
        (some β) (τ_f.substSymbolicIds η.symm)) (Ω_r'.substSymbolicIds η.symm) := by
    simpa only [toBCWithSymbolicIds_perm_pullback, BC.Ty.substSymbolicIds] using
      hwr.substSymbolicIds η.symm
  have hup₀ : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ (Ω_r'.substSymbolicIds η.symm).bindings → γ ∉ τ'.lifetimes := by
    intro c hc γ hle x τ' hmem
    simp only [BC.Env.substSymbolicIds, List.mem_map] at hmem
    obtain ⟨⟨x₀, τ₀⟩, hmem₀, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [BC.Ty.lifetimes_substSymbolicIds]
    exact hup_r' c hc γ hle x₀ τ₀ hmem₀
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvResBorrow_sim hinv ha₀ hα hβ hab
    (hpc.substSymbolicIdsRec hwp hwc (BC.Ty.ClosedIn.toLCv hcp)
      (BC.Ty.ClosedIn.toLCv (access_toBCWithSymbolicIds_closed η hw hacc)) η.symm)
    (hpf.substSymbolicIdsRec hwp hwf (BC.Ty.ClosedIn.toLCv hcp)
      (BC.Ty.ClosedIn.toLCv ((hpf.closed_iff hw.declsWf).mp hcp)) η.symm)
    ((allValidLifetimes_substSymbolicIds η.symm Γ τ_p).mpr halp)
    ((allValidLifetimes_substSymbolicIds η.symm Γ τ_f).mpr half) hwr₀ hup₀
  refine ⟨Ω', v, he, hi, ?_, ?_⟩
  · exact (congrArg (BC.Env.substSymbolicIds η) hb).trans (env_substSymbolicIds_perm_symm ..)
  · simpa only [Value.toBCWithSymbolicIds, BC.Ty.substSymbolicIds, substSymbolicIds_perm_symm] using
      congrArg (BC.Ty.substSymbolicIds η) ht

theorem rvShrBorrowFresh_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {τ_a τ_c : BC.Ty} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env} (η : Equiv.Perm SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .noDerefShr τ_a π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : τ_c.ValidLifetimes Γ)
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds η) π (.shrLoan (some α) τ_a) Ω_r')
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.shrBorrow p) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧ Ω'.toBCWithSymbolicIds η = Ω_r' ∧
      v.toBCWithSymbolicIds η = .shrBorrow (some β) τ_c := by
  have hw := hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwa := access_toBCWithSymbolicIds_wellFormed η hw hacc
  have ha₀ : BC.Env.PlaceProj Γ Ω.toBC p .noDerefShr (τ_a.substSymbolicIds η.symm) π := by
    simpa only [toBCWithSymbolicIds_perm_pullback] using hacc.substSymbolicIds η.symm
  have hwr₀ : BC.Env.Write Ω.toBC π (.shrLoan (some α) (τ_a.substSymbolicIds η.symm))
      (Ω_r'.substSymbolicIds η.symm) := by
    simpa only [toBCWithSymbolicIds_perm_pullback, BC.Ty.substSymbolicIds] using
      hwr.substSymbolicIds η.symm
  have hca := access_toBCWithSymbolicIds_closed η hw hacc
  have hs₀ := (BC.SharedSubtype.substSymbolicIds_of_compatRec (h := hss) (hw := hwa)
    (hcv := hca) (hcw := (hss.closed_iff hw.declsWf).mp hca))
    hw.declsWf (fun hw hl => compat_substSymbolicIds_wellFormedL η.symm hw hl)
  have hup₀ : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ (Ω_r'.substSymbolicIds η.symm).bindings → γ ∉ τ'.lifetimes := by
    intro c hc γ hle x τ' hmem
    simp only [BC.Env.substSymbolicIds, List.mem_map] at hmem
    obtain ⟨⟨x₀, τ₀⟩, hmem₀, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [BC.Ty.lifetimes_substSymbolicIds]
    exact hup_r' c hc γ hle x₀ τ₀ hmem₀
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvShrBorrowFresh_sim hinv ha₀ hβ hαβ hs₀
    ((allValidLifetimes_substSymbolicIds η.symm Γ τ_c).mpr hal_c) hwr₀ hw.declsWf hup₀
  refine ⟨Ω', v, he, hi, ?_, ?_⟩
  · exact (congrArg (BC.Env.substSymbolicIds η) hb).trans (env_substSymbolicIds_perm_symm ..)
  · simpa only [Value.toBCWithSymbolicIds, BC.Ty.substSymbolicIds, substSymbolicIds_perm_symm] using
      congrArg (BC.Ty.substSymbolicIds η) ht

theorem rvShrBorrowBorrow_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {P : BC.Projs} {α β : Lifetime}
    {τ_l τ_a τ_c : BC.Ty} {π_b : BC.Path} {Pi : BC.PathElems}
    (η : Equiv.Perm SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .immut
      (.shrBorrow (some α) τ_l) π_b)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Ty.PlaceProj Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : τ_c.ValidLifetimes Γ) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.shrBorrow (p ++ .deref :: P)) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds η ∧
      v.toBCWithSymbolicIds η = .shrBorrow (some β) τ_c := by
  have hw := hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwl := BC.Ty.WellFormedL.shrBorrow_iff.mp
    (access_toBCWithSymbolicIds_wellFormed η hw hacc)
  have hwa := hproj.wellFormed hwl
  have ha₀ : BC.Env.PlaceProj Γ Ω.toBC p .immut
      (.shrBorrow (some α) (τ_l.substSymbolicIds η.symm)) π_b := by
    simpa only [toBCWithSymbolicIds_perm_pullback, BC.Ty.substSymbolicIds] using
      hacc.substSymbolicIds η.symm
  have hvl := access_toBCWithSymbolicIds_valid η hw hhw hacc
  replace hvl := BC.Ty.ValidLifetimes_shrBorrow.mp hvl
  have hca := hproj.closed (access_toBCWithSymbolicIds_closed η hw hacc).2
  have hs₀ := (BC.SharedSubtype.substSymbolicIds_of_compatRec (h := hss) (hw := hwa)
    (hcv := hca) (hcw := (hss.closed_iff hw.declsWf).mp hca))
    hw.declsWf (fun hw hl => compat_substSymbolicIds_wellFormedL η.symm hw hl)
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvShrBorrowBorrow_sim hinv ha₀ hβ hαβ
    (hproj.substSymbolicIds η.symm) hs₀
    ((allValidLifetimes_substSymbolicIds η.symm Γ τ_c).mpr hal_c)
  refine ⟨Ω', v, he, hi, congrArg (BC.Env.substSymbolicIds η) hb, ?_⟩
  simpa only [Value.toBCWithSymbolicIds, BC.Ty.substSymbolicIds, substSymbolicIds_perm_symm] using
    congrArg (BC.Ty.substSymbolicIds η) ht

theorem rvShrBorrowLoan_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {p : BC.Place} {P : BC.Projs} {α β : Lifetime}
    {τ_l τ_a τ_c : BC.Ty} {π : BC.Path} {Pi : BC.PathElems}
    (η : Equiv.Perm SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .noDerefShr
      (.shrLoan (some α) τ_l) π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β))
    (hproj : BC.Ty.PlaceProj Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : τ_c.ValidLifetimes Γ) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.shrBorrow (p ++ P)) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds η ∧
      v.toBCWithSymbolicIds η = .shrBorrow (some β) τ_c := by
  have hw := hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwl := BC.Ty.WellFormedL.shrLoan_iff.mp
    (access_toBCWithSymbolicIds_wellFormed η hw hacc)
  have hwa := hproj.wellFormed hwl
  have ha₀ : BC.Env.PlaceProj Γ Ω.toBC p .noDerefShr
      (.shrLoan (some α) (τ_l.substSymbolicIds η.symm)) π := by
    simpa only [toBCWithSymbolicIds_perm_pullback, BC.Ty.substSymbolicIds] using
      hacc.substSymbolicIds η.symm
  have hvl := access_toBCWithSymbolicIds_valid η hw hhw hacc
  replace hvl := BC.Ty.ValidLifetimes_shrLoan.mp hvl
  have hca := hproj.closed (access_toBCWithSymbolicIds_closed η hw hacc).2
  have hs₀ := (BC.SharedSubtype.substSymbolicIds_of_compatRec (h := hss) (hw := hwa)
    (hcv := hca) (hcw := (hss.closed_iff hw.declsWf).mp hca))
    hw.declsWf (fun hw hl => compat_substSymbolicIds_wellFormedL η.symm hw hl)
  obtain ⟨Ω', v, he, hi, hb, ht⟩ := rvShrBorrowLoan_sim hinv ha₀ hβ hαβ
    (hproj.substSymbolicIds η.symm) hs₀
    ((allValidLifetimes_substSymbolicIds η.symm Γ τ_c).mpr hal_c)
  refine ⟨Ω', v, he, hi, congrArg (BC.Env.substSymbolicIds η) hb, ?_⟩
  simpa only [Value.toBCWithSymbolicIds, BC.Ty.substSymbolicIds, substSymbolicIds_perm_symm] using
    congrArg (BC.Ty.substSymbolicIds η) ht

/-- The lifetimes of a type whose lifetimes are live and nonempty are not `∅`. -/
private theorem allLive_lftsSat_ne_none {Γ : LftCtx} {τ : BC.Ty}
    (h : τ.LiveLifetimes Γ) : τ.LftsSat (· ≠ none) := by
  have hv : ∀ {Γ : LftCtx} {α : Option BC.LftVar}, BC.LftLiveOptV Γ α → α ≠ none := by
    rintro Γ (_ | a) ha
    · exact absurd ha (by simp [BC.LftLiveOptV, BC.LftLiveOpt, BC.LftVar.toFree?])
    · exact nofun
  have hl : ∀ {Γ : LftCtx} {τs : List BC.Ty},
      (∀ τ ∈ τs, ∀ {Γ : LftCtx}, τ.LiveLifetimes Γ → τ.LftsSat (· ≠ none)) →
      (∀ τ ∈ τs, τ.LiveLifetimes Γ) → BC.Tys.LftsSat (· ≠ none) τs := by
    intro Γ τs ih h
    rw [BC.Tys.lftsSat_iff]
    exact fun τ hτ => ih τ hτ (h τ hτ)
  revert Γ
  refine BC.Ty.induct_open (motive := fun τ => ∀ {Γ : LftCtx}, τ.LiveLifetimes Γ →
      τ.LftsSat (· ≠ none)) ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants τ
  case lit => intros; trivial
  case var => intros; trivial
  case bot => intros; trivial
  case symbolic => intros; trivial
  case tuple =>
    intro τs ih Γ h
    simp only [BC.Ty.LftsSat]
    exact hl ih (BC.Ty.LiveLifetimes_tuple.mp h)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ h
    obtain ⟨hα, hp, hc⟩ := BC.Ty.LiveLifetimes_mutBorrow.mp h
    exact ⟨hv hα, ihp hp, ihc hc⟩
  case shrBorrow =>
    intro α τ ih Γ h
    obtain ⟨hα, hτ⟩ := BC.Ty.LiveLifetimes_shrBorrow.mp h
    exact ⟨hv hα, ih hτ⟩
  case mutLoan =>
    intro α τ ih Γ h
    obtain ⟨hα, hτ⟩ := BC.Ty.LiveLifetimes_mutLoan.mp h
    exact ⟨hv hα, ih hτ⟩
  case shrLoan =>
    intro α τ ih Γ h
    obtain ⟨hα, hτ⟩ := BC.Ty.LiveLifetimes_shrLoan.mp h
    exact ⟨hv hα, ih hτ⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ h
    obtain ⟨hα, hβ, hp, hc, hf⟩ := BC.Ty.LiveLifetimes_resLoan.mp h
    exact ⟨hv hα, hv hβ, ihp hp, ihc hc, ihf hf⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ h
    obtain ⟨hα, hβ, hp, hf⟩ := BC.Ty.LiveLifetimes_resBorrow.mp h
    exact ⟨hv hα, hv hβ, ihp hp, ihf hf⟩
  case box =>
    intro τ ih Γ h
    exact ih (BC.Ty.LiveLifetimes_box.mp h)
  case adt =>
    intro T αs τs ih Γ h
    obtain ⟨hαs, hτs⟩ := BC.Ty.LiveLifetimes_adt.mp h
    simp only [BC.Ty.LftsSat]
    exact ⟨fun α hα => hv (hαs α hα), hl ih hτs⟩
  case cons =>
    intro T n τs υs _ ihυ Γ h
    simp only [BC.Ty.LftsSat]
    exact hl ihυ (BC.Ty.LiveLifetimes_cons.mp h)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h
    obtain ⟨h₀, h₁⟩ := BC.Ty.LiveLifetimes_ifThenElse.mp h
    exact ⟨ih₀ h₀, ih₁ h₁⟩
  case fnPtr =>
    intro n C τs τ ihτs ihτ _ Γ h
    obtain ⟨-, hτs, hτ⟩ := BC.Ty.LiveLifetimes_fnPtr.mp h
    simp only [BC.Ty.LftsSat]
    exact ⟨fun _ _ => nofun, hl ihτs hτs, ihτ hτ⟩
  case variants =>
    intro T τs V _ ihV Γ h
    have hV := BC.Ty.LiveLifetimes_variants.mp h
    simp only [BC.Ty.LftsSat]
    rw [BC.Variants.lftsSat_iff]
    exact fun υs hυs υ hυ => ihV υs hυs υ hυ (hV υs hυs υ hυ)

/-- **An extension by constraints with live longer endpoints kills nothing**: a
    lifetime of `Γ` or one of the opened `β⃗` stays live in `Γ ∪ {β⃗, C}` when the
    longer endpoint of every constraint of `C` is such a lifetime. -/
theorem mem_extend_live_of_longer_live {Γ : LftCtx} {βs : List Lifetime}
    {C : List BC.LftOptConstraint}
    (hC : ∀ c ∈ C, ∃ y, c.longer = some y ∧ (y ∈ Γ.live ∨ y ∈ βs)) {x : Lifetime}
    (hx : x ∈ Γ.live ∨ x ∈ βs) : x ∈ (Γ.extend βs C).live := by
  rw [BC.LftCtx.extend_eq_killSet]
  simp only [BC.LftCtx.kill, Finset.mem_filter]
  refine ⟨BC.LftCtx.mem_extendPre_live.mpr hx, ?_⟩
  rintro ⟨α, hα, -⟩
  obtain ⟨-, c, hc, -, hd⟩ := BC.LftCtx.mem_extendKilled.mp hα
  obtain ⟨y, hy, hyl⟩ := hC c hc
  rw [hy] at hd
  exact BC.LftDead.some_iff.mp hd (BC.LftCtx.mem_extendPre_live.mpr hyl)

/-- The longer endpoints of the opened constraints of an instantiated signature are
    lifetime arguments. -/
theorem sig_openFree_longer_mem {f_d : BC.FunDecl} (hwf : f_d.WellFormed D)
    {βs : List Lifetime} {κs : List (Option Lifetime)} (hlen : κs.length = f_d.lifetimes.length)
    {τs : List BC.Ty} {n : Nat} {C : List BC.LftVarConstraint} {τs' : List BC.Ty}
    {τ' : BC.Ty} (hshape : f_d.sig βs κs τs = .fnPtr n C τs' τ') :
    ∀ c ∈ BC.LftVarConstraint.openFree (βs.map some) C, c.longer ∈ κs := by
  rw [BC.FunDecl.sig_eq] at hshape
  injection hshape with hn hC
  subst hC
  rw [BC.LftOptConstraint.openFree_closeBody]
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact BC.TypeDecl.lftArg_mem
    (by simpa [BC.TypeDecl.boundLifetimes, BC.FunDecl.binders] using (hwf.validLftCtx c₀ hc₀).2)
    (by simp [BC.FunDecl.binders, hlen])

/-- The function pointer built by `Rv-FnPtr` is well formed and has valid
    lifetimes. -/
private theorem Value.WellFormed.of_rvFnPtr {Δ : TyVarCtx} {Γ Γ' Γl : LftCtx}
    {f : String} {f_d : BC.FunDecl} {n : Nat} {κs : List BC.LftVar} {τs : List BC.Ty}
    {βs : List Lifetime} {τ_fn : BC.Ty} {C : List BC.LftVarConstraint}
    {τs' : List BC.Ty} {τ' : BC.Ty}
    (hD : D.WellFormed) (hf : D.HasFunDecl f f_d)
    (hlκ : κs.length = f_d.lifetimes.length) (hlτ : τs.length = f_d.typeVars.length)
    (hfresh : BC.Fresh n βs (Γ.lifetimes ∪ BC.LftVar.lifetimesOf κs ∪ BC.Tys.lifetimes τs))
    (hsig : τ_fn = D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) κs) τs)
    (hshape : τ_fn = .fnPtr n C τs' τ')
    (hκ : ∀ κ ∈ κs, BC.LftLiveOpt (Γ.addLives βs) (BC.LftVar.openFree (βs.map some) κ))
    (hΓ' : Γ' = Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C))
    (hτl : ∀ τ_j ∈ τs, BC.Ty.LiveLifetimes Γl τ_j)
    (hτv : ∀ τ_j ∈ τs, BC.Ty.ValidLifetimes Γ τ_j)
    (hτw : ∀ τ_j ∈ τs, BC.Ty.WellFormed D Δ.toBC τ_j)
    (hτsym : ∀ τ_j ∈ τs, τ_j.symbolicIds = ∅)
    (hmove : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsMove j = true →
      τ_j.Moveable D Δ.toBC)
    (hcopy : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsCopy j = true →
      BC.Copyable D Δ.toBC τ_j)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ' ∅ false τ_j) :
    (Value.fnPtr f τs τ_fn τ_fn).WellFormed D Δ Γ ∅ ∧
      Value.AllValidLifetimes Γ (.fnPtr f τs τ_fn τ_fn) := by
  have hfdecl := hD.funDecl hf
  have hsigeq : τ_fn = f_d.sig βs (BC.LftVar.openFreeList (βs.map some) κs) τs :=
    hsig.trans (hf.fnSig_eq _ _ _)
  have hlenβ : βs.length = n := hfresh.1
  have hβ : BC.Fresh βs.length βs Γ.lifetimes :=
    hlenβ ▸ hfresh.mono fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hτc : ∀ τ ∈ τs, τ.Closed := fun τ hτ => (hτw τ hτ).closed

  have hκ' : ∀ κ ∈ BC.LftVar.openFreeList (βs.map some) κs,
      BC.LftValid (Γ.addLives βs) κ := by
    intro κ hκm
    obtain ⟨κ₀, hκ₀, rfl⟩ := List.mem_map.mp hκm
    exact (hκ κ₀ hκ₀).liveOpt
  have hwsig := BC.FunDecl.sig_wellFormed hD hf (Δ := Δ.toBC) βs
    (BC.LftVar.openFreeList (βs.map some) κs) hlτ hτw
  have hvsig := BC.FunDecl.sig_allValid hD hf hκ' hτv hτc
  rw [← hsigeq] at hwsig hvsig
  have hβsig : ∀ β ∈ βs, β ∉ τ_fn.lifetimes := fun β hb => by
    rw [hsigeq]
    exact BC.FunDecl.not_mem_lifetimes_sig f_d βs _ τs (Or.inl hb)
  obtain ⟨hCv, -, -⟩ := BC.Ty.lifetimes_fnPtr_components (n := n) (C := C) (τs := τs')
    (τ := τ')
  rw [← hshape] at hCv
  have hfrX : ∀ τ_j ∈ τs, BC.Fresh n βs (Γ.lifetimes ∪ (τ_fn.lifetimes ∪ τ_j.lifetimes)) := by
    intro τ_j hτj
    have h1 : BC.Fresh n βs (Γ.lifetimes ∪ τ_j.lifetimes) := hfresh.mono fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · exact Finset.mem_union_right _ (BC.Tys.mem_foldl_lifetimes hτj hx)
    exact (h1.union_of_not_mem hβsig).mono fun x hx => by
      simp only [Finset.mem_union] at hx ⊢
      tauto
  have hfrF : BC.Fresh n βs (Γ.lifetimes ∪ τ_fn.lifetimes ∪ BC.Tys.lifetimes τs) := by
    have h1 : BC.Fresh n βs (Γ.lifetimes ∪ BC.Tys.lifetimes τs) := hfresh.mono fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · exact Finset.mem_union_right _ hx
    exact (h1.union_of_not_mem hβsig).mono fun x hx => by
      simp only [Finset.mem_union] at hx ⊢
      tauto
  refine ⟨⟨f_d, hf, hlτ, n, C, τs', τ', hshape,
    ⟨βs, BC.LftVar.openFreeList (βs.map some) κs, hfresh.mono fun x hx => by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_right _ hx,
      by simp [BC.LftVar.openFreeList, hlκ], hsigeq ▸ .refl,
      hsigeq ▸ hvsig⟩,
    hwsig, hτw, hτsym, hτv, hmove, fun j τ_j hj hc => ?_,
    fun γ hγ j τ_j hj => ?_, .refl, hwsig, ⟨n, C, τs', τ', hshape⟩⟩,
    ⟨hτv, hvsig, hvsig⟩⟩
  · -- the forget clause, at the opening lifetimes of `Rv-FnPtr`
    exact ⟨βs, hfrF, hΓ' ▸ hforget j τ_j hj hc⟩
  · -- the `γ`-instance is the type argument itself: the extension kills nothing, so
    -- ending the type argument in it changes nothing, and its lifetimes are nonempty
    have hτj : τ_j ∈ τs := List.mem_of_getElem? hj
    have hγΓ : γ ∉ Γ.live := hγ
    obtain ⟨βs₁, ρ, hfr₁, hmap, hfix, -, -⟩ :=
      BC.Fresh.exists_swap (Y := Γ.lifetimes ∪ {γ} ∪ (τ_fn.lifetimes ∪ τ_j.lifetimes))
        (hfrX τ_j hτj)
    have hfixΓ : ∀ x ∈ Γ.lifetimes, ρ x = x := fun x hx => hfix x (Finset.mem_union_left _ hx)
    have hfixX : ∀ x ∈ τ_fn.lifetimes ∪ τ_j.lifetimes, ρ x = x :=
      fun x hx => hfix x (Finset.mem_union_right _ hx)
    have hE : BC.LftCtx.substLifetimes ρ
        (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)) =
        Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C) := by
      rw [BC.LftCtx.extend_substLifetimesR, BC.LftVarConstraint.substLifetimes_openFree, hmap,
        BC.LftVarConstraint.substLifetimes_eq_self
          (fun x hx => hfixX x (Finset.mem_union_left _ (hCv x hx))),
        show BC.LftCtx.substLifetimes ρ Γ = Γ from BC.LftCtx.substLifetimes_eq_self ρ hfixΓ]
    -- the extension at `β⃗` kills nothing
    have hlong : ∀ c ∈ BC.LftVarConstraint.openFree (βs.map some) C,
        ∃ y, c.longer = some y ∧ (y ∈ Γ.live ∨ y ∈ βs) := by
      intro c hc
      have hmem := sig_openFree_longer_mem hfdecl (by simp [BC.LftVar.openFreeList, hlκ])
        (hshape.symm.trans hsigeq).symm c hc
      obtain ⟨κ₀, hκ₀, hκeq⟩ := List.mem_map.mp hmem
      have hlive := hκ κ₀ hκ₀
      rw [hκeq] at hlive
      cases hcl : c.longer with
      | none => rw [hcl] at hlive; exact hlive.elim
      | some y =>
          rw [hcl] at hlive
          exact ⟨y, rfl, BC.LftLive.addLives_iff.mp hlive⟩
    have hliveE : ∀ x, BC.LftLive Γ x →
        BC.LftLive (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)) x := by
      intro x hx
      have hxE := mem_extend_live_of_longer_live hlong (Or.inl hx)
      rw [← hfixΓ x ((BC.LftCtx.mem_lifetimes_iff_live Γ).mpr hx), ← hE]
      exact Finset.mem_image_of_mem ρ hxE
    have hend : τ_j.endDeadLifetimes
        (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)) = τ_j :=
      endDead_self_of_valid ((hτv τ_j hτj).mono hliveE)
    have hγβ₁ : γ ∉ βs₁ := fun hm => hfr₁.not_mem hm (by simp)
    have hγτ : γ ∉ τ_j.lifetimes := fun hm =>
      hγΓ (BC.Ty.lifetimes_allLive (hτv τ_j hτj) γ hm)
    have hγA : γ ∉ (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)).live :=
      BC.LftCtx.not_mem_extend_live hγΓ hγβ₁
    refine ⟨βs₁, BC.Ty.replaceDead
        (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C)) γ τ_j,
      hfr₁.mono fun x hx => ?_, rfl, BC.Ty.wellFormed_mapOptLifetimes hD _ (hτw τ_j hτj),
      fun hm => isMoveable_mapOpt_of_allLive (hτl τ_j hτj) (hmove j τ_j hj hm) _,
      fun hc => ?_, fun hc => ?_⟩
    · rcases Finset.mem_union.mp hx with hx | hx
      · simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢
        tauto
      · have hx' := BC.Ty.lifetimes_mapOpt_substDead_subset _ γ τ_j hx
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hx' ⊢
        tauto
    · simp only [BC.Ty.replaceDead]
      refine copyable_mapOpt_of_nonEmpty (g₁ := fun α => α) (substDead_ne_none _ γ) τ_j ?_
      rw [BC.Ty.mapOptLifetimes_id]
      exact hcopy j τ_j hj hc
    -- the permutation exchanging `β⃗` with `β⃗₁` fixes `τ_j` outside its layout annotations
    -- (which may contain `β⃗`), and forgettability only depends on these
    have hF₀ := BC.Forgettable.substLifetimesR ρ (hΓ' ▸ hforget j τ_j hj hc)
    rw [hE, BC.Ty.substLifetimes_eq_mapOpt, Finset.image_empty] at hF₀
    have hF₁ := forgettable_mapOpt_agree hD (hτw τ_j hτj) (k₂ := fun α => α)
      (fun x hx => by simp only [Option.map_some, hfixX x (Finset.mem_union_right _ hx)])
      (.inl rfl) hF₀
    rw [BC.Ty.mapOptLifetimes_id] at hF₁
    have hF₂ := BC.Forgettable.freshBelow hD hγA hγτ (hτw τ_j hτj).toL (hτc τ_j hτj) hF₁
    rw [← BC.Ty.mapOptLifetimes_id τ_j] at hF₂
    -- the type argument is its own `replace_dead` instance outside the layout annotations
    refine forgettable_mapOpt_agree hD (hτw τ_j hτj) (fun x hx => ?_)
      (Or.inr ⟨Γl, hτl τ_j hτj⟩) hF₂
    have hnd : ¬ BC.LftDead (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C))
        (some x) := fun hd => BC.LftDead.some_iff.mp hd
          (hliveE x (BC.Ty.lifetimes_allLive (hτv τ_j hτj) x hx))
    simp only [BC.LftCtx.replaceDead, if_neg hnd]

/-- The opened lifetime arguments follow a renaming of the opening lifetimes that fixes their
    free lifetimes. -/
private theorem openFree_rename {ρ : Lifetime → Lifetime} {βs : List Lifetime}
    {κ : BC.LftVar} (hfix : ∀ a, κ = .free a → ρ a = a) :
    (BC.LftVar.openFree (βs.map some) κ).map ρ =
      BC.LftVar.openFree ((βs.map ρ).map some) κ := by
  cases κ with
  | free a =>
      simp [BC.LftVar.openFree, BC.LftVar.open, BC.LftVar.open, BC.LftVar.toFree?,
        hfix a rfl]
  | bound b =>
      obtain ⟨d, i⟩ := b
      by_cases hd : d = 0
      · subst hd
        simp only [BC.LftVar.openFree, BC.LftVar.open, BC.LftVar.open, if_true,
          List.getElem?_map]
        cases βs[i]? with
        | none => simp [BC.LftVar.toFree?]
        | some β => simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]
      · simp [BC.LftVar.openFree, BC.LftVar.open, BC.LftVar.open, hd,
          BC.LftVar.toFree?]

/-- Forgettability in an extension that kills nothing survives adding, below the extension,
    lifetimes unknown to the type. -/
private theorem forgettable_extend_nil_extend {Δ : TyVarCtx} {Γ : LftCtx}
    {X βs : List Lifetime} {C : List BC.LftOptConstraint} {τ : BC.Ty} (hD : D.WellFormed)
    (hC : ∀ c ∈ C, ∃ y, c.longer = some y ∧ (y ∈ Γ.live ∨ y ∈ βs))
    (hτ : τ.lifetimes ⊆ (Γ.extend βs C).live) (hw : τ.WellFormedL D Δ.toBC)
    (hc : τ.Closed) (h : BC.Forgettable D Δ.toBC (Γ.extend βs C) ∅ false τ) :
    BC.Forgettable D Δ.toBC ((Γ.extend X []).extend βs C) ∅ false τ := by
  have hpre : ∀ Γ₀ : LftCtx, (∀ y, y ∈ Γ.live → y ∈ Γ₀.live) →
      Γ₀.extend βs C = Γ₀.extendPre βs C := by
    intro Γ₀ hsub
    have hK : Γ₀.extendKilled βs C = ∅ := by
      ext α
      simp only [Finset.notMem_empty, iff_false]
      intro hα
      obtain ⟨-, c, hc, -, hd⟩ := BC.LftCtx.mem_extendKilled.mp hα
      obtain ⟨y, hy, hyl⟩ := hC c hc
      rw [hy] at hd
      refine BC.LftDead.some_iff.mp hd (BC.LftCtx.mem_extendPre_live.mpr ?_)
      rcases hyl with hyl | hyl
      · exact Or.inl (hsub y hyl)
      · exact Or.inr hyl
    rw [BC.LftCtx.extend_eq_killSet, hK, BC.LftCtx.killSet_empty]
  have hsubE : ∀ y, y ∈ Γ.live → y ∈ (Γ.extend X []).live :=
    fun _ hy => BC.LftCtx.live_extend_nil hy
  have hliveE : ∀ y, y ∈ (Γ.extendPre βs C).live → y ∈ ((Γ.extend X []).extendPre βs C).live := by
    intro y hy
    rcases BC.LftCtx.mem_extendPre_live.mp hy with h | h
    · exact BC.LftCtx.mem_extendPre_live.mpr (Or.inl (hsubE _ h))
    · exact BC.LftCtx.mem_extendPre_live.mpr (Or.inr h)
  refine BorrowCheck.BC.Forgettable.keep hD (F := (Γ.extend βs C).live) (subset_refl _) ?_
    (fun x hx hn => (hn hx).elim) (fun β hβ => by simp at hβ) hτ hw hc h
  intro c hc
  rw [hpre Γ (fun _ hy => hy)] at hc
  rw [hpre _ hsubE]
  obtain ⟨u, v⟩ := c
  rcases BC.LftCtx.mem_extendPre_constraints_iff.mp hc with hc | ⟨hcC, hul, hvl⟩
  · exact BC.LftCtx.mem_extendPre_constraints_iff.mpr
      (Or.inl (BC.LftCtx.mem_extend_nil_constraints.mpr hc))
  · exact BC.LftCtx.mem_extendPre_constraints_iff.mpr
      (Or.inr ⟨hcC, hliveE _ hul, hliveE _ hvl⟩)

/-- A function pointer stays well formed when its (pinned initial) visible type is replaced by a
    layout-equivalent function-pointer type with the same binder and constraints: layout
    annotations are invisible to subtyping and to the lifetimes outside them. -/
private theorem Value.WellFormed.fnPtr_layoutEquivalent {Δ : TyVarCtx} {Γ : LftCtx}
    {f : String} {τs : List BC.Ty} {τ₁ τ : BC.Ty} (hD : D.WellFormed)
    (hw : (Value.fnPtr f τs τ₁ τ₁).WellFormed D Δ Γ ∅)
    (hLE : BC.Ty.LayoutEquivalent D τ₁ τ) (hwτ : BC.Ty.WellFormed D Δ.toBC τ)
    (hC : ∀ n C a b, τ₁ = .fnPtr n C a b → ∃ a' b', τ = .fnPtr n C a' b') :
    (Value.fnPtr f τs τ τ).WellFormed D Δ Γ ∅ := by
  simp only [Value.WellFormed, Bool.false_eq_true, ↓reduceIte] at hw ⊢
  obtain ⟨f_d, hf, hlτ, n, C₀, a, b, h₁, ⟨βs, κs, hfr, hlκ, hss, hval⟩, -, hτw, hsym, hτv,
    hmove, hforget, hγ, -, hw₁, -⟩ := hw
  obtain ⟨a', b', h₂⟩ := hC n C₀ a b h₁
  have hlif := hLE.lifetimes_eq
  refine ⟨f_d, hf, hlτ, n, C₀, a', b', h₂, ⟨βs, κs, hfr, hlκ, ?_, hval⟩, hwτ, hτw, hsym, hτv,
    hmove, ?_, ?_, .refl, hwτ, ⟨n, C₀, a', b', h₂⟩⟩
  · exact BC.SharedSubtype.trans hD (BC.FunDecl.sig_wellFormed hD hf βs κs hlτ hτw) hss
      (hLE.subtype hD Δ.toBC Γ ∅ hw₁ hwτ).1.toSharedRec
  · intro j τ_j hj hc
    rw [← hlif]
    exact hforget j τ_j hj hc
  · intro γ hγΓ j τ_j hj
    rw [← hlif]
    exact hγ γ hγΓ j τ_j hj

/-- **The function pointer built by `Rv-FnPtr` is well formed and valid in `Γ ∪ {X, ∅}`**: its
    binder lifetimes `β⃗` are renamed to `β⃗₁`, away from `X` and from every lifetime of the type
    arguments. `Rv-FnPtr` only asks `β⃗` to be fresh for the lifetimes of the type arguments
    outside their layout annotations, so the renamed signature is only layout-equivalent to the
    original one (`FunDecl.sig_layoutEquivalent_rename`): the well-formedness is first established
    for the renamed signature (`Value.WellFormed.of_rvFnPtr`) and then transported
    (`Value.WellFormed.fnPtr_layoutEquivalent`). The forget clauses are transported to the
    extension of `Γ ∪ {X, ∅}` (it kills nothing). -/
private theorem Value.WellFormed.of_rvFnPtr_extend {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {X : List Lifetime}
    {f : String} {f_d : BC.FunDecl} {n : Nat} {κs : List BC.LftVar} {τs : List BC.Ty}
    {βs : List Lifetime} {τ_fn : BC.Ty} {C : List BC.LftVarConstraint}
    {τs' : List BC.Ty} {τ' : BC.Ty}
    (hD : D.WellFormed) (hf : D.HasFunDecl f f_d)
    (hlκ : κs.length = f_d.lifetimes.length) (hlτ : τs.length = f_d.typeVars.length)
    (hfresh : BC.Fresh n βs (Γ.lifetimes ∪ BC.LftVar.lifetimesOf κs ∪ BC.Tys.lifetimes τs))
    (hsig : τ_fn = D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) κs) τs)
    (hshape : τ_fn = .fnPtr n C τs' τ')
    (hκ : ∀ κ ∈ κs, BC.LftLiveOpt (Γ.addLives βs) (BC.LftVar.openFree (βs.map some) κ))
    (hΓ' : Γ' = Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C))
    (hτl : ∀ τ_j ∈ τs, BC.Ty.LiveLifetimes Γ τ_j)
    (hτw : ∀ τ_j ∈ τs, BC.Ty.WellFormed D Δ.toBC τ_j)
    (hτsym : ∀ τ_j ∈ τs, τ_j.symbolicIds = ∅)
    (hmove : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsMove j = true →
      τ_j.Moveable D Δ.toBC)
    (hcopy : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsCopy j = true →
      BC.Copyable D Δ.toBC τ_j)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ' ∅ false τ_j) :
    (Value.fnPtr f τs τ_fn τ_fn).WellFormed D Δ (Γ.extend X []) ∅ ∧
      Value.AllValidLifetimes (Γ.extend X []) (.fnPtr f τs τ_fn τ_fn) := by
  have hfdecl := hD.funDecl hf
  have hsigeq : τ_fn = f_d.sig βs (BC.LftVar.openFreeList (βs.map some) κs) τs :=
    hsig.trans (hf.fnSig_eq _ _ _)
  have hβsig : ∀ β ∈ βs, β ∉ τ_fn.fullLifetimes := fun β hb => by
    rw [hsigeq]
    exact BC.FunDecl.not_mem_fullLifetimes_sig f_d βs _ τs (Or.inl hb)
  obtain ⟨hCv, -, -⟩ := BC.Ty.fullLifetimes_fnPtr_components (n := n) (C := C) (τs := τs')
    (τ := τ')
  rw [← hshape] at hCv
  obtain ⟨βs₁, ρ, hfr₁, hmap, hfix, hβ₁X, hfixOut⟩ :=
    BC.Fresh.exists_swap (Y := (Γ.extend X []).lifetimes ∪ BC.LftVar.lifetimesOf κs ∪
      BC.Tys.lifetimes τs ∪ BC.Tys.fullLifetimes τs ∪ τ_fn.fullLifetimes ∪ βs.toFinset) hfresh
  have hfixΓ : ∀ x ∈ Γ.lifetimes, ρ x = x := fun x hx => hfix x (by simp [hx])
  have hfixκ : ∀ x ∈ BC.LftVar.lifetimesOf κs, ρ x = x := fun x hx => hfix x (by simp [hx])
  have hfixτs : ∀ x ∈ BC.Tys.lifetimes τs, ρ x = x := fun x hx => hfix x (by simp [hx])
  have hβ₁fn : ∀ x ∈ βs₁, x ∉ τ_fn.fullLifetimes := fun x hx hm =>
    hfr₁.not_mem hx (by simp [hm])
  have hβ₁βs : ∀ x ∈ βs₁, x ∉ βs := fun x hx hm => hfr₁.not_mem hx (by simp [hm])
  have hβ₁τs : ∀ x ∈ βs₁, x ∉ BC.Tys.fullLifetimes τs := fun x hx hm =>
    hfr₁.not_mem hx (by simp [hm])
  have hfixFn : ∀ x ∈ τ_fn.fullLifetimes, ρ x = x := fun x hx =>
    hfixOut x (fun h => hβsig x h hx) (fun h => hβ₁fn x h hx)
  have hopen : ∀ κ ∈ κs, (BC.LftVar.openFree (βs.map some) κ).map ρ =
      BC.LftVar.openFree (βs₁.map some) κ := by
    intro κ hκm
    rw [← hmap]
    refine openFree_rename (fun a ha => hfixκ a ?_)
    subst ha
    simp only [BC.LftVar.lifetimesOf, List.mem_toFinset, List.mem_filterMap]
    exact ⟨_, hκm, rfl⟩
  have hκΓ₁ : ∀ κ ∈ κs, ∃ y, BC.LftVar.openFree (βs₁.map some) κ = some y ∧
      (y ∈ Γ.live ∨ y ∈ βs₁) := by
    intro κ hκm
    have hl := hκ κ hκm
    rw [← hopen κ hκm]
    cases ho : BC.LftVar.openFree (βs.map some) κ with
    | none =>
        rw [ho] at hl
        exact hl.elim
    | some y =>
        rw [ho] at hl
        refine ⟨ρ y, rfl, ?_⟩
        rcases BC.LftLive.addLives_iff.mp hl with hy | hy
        · left
          rw [hfixΓ y ((BC.LftCtx.mem_lifetimes_iff_live Γ).mpr hy)]
          exact hy
        · right
          rw [← hmap]
          exact List.mem_map_of_mem hy
  have hlist : (BC.LftVar.openFreeList (βs.map some) κs).map (Option.map ρ) =
      BC.LftVar.openFreeList (βs₁.map some) κs := by
    simp only [BC.LftVar.openFreeList, List.map_map]
    exact List.map_congr_left (fun κ hκm => hopen κ hκm)
  have hκnot : ∀ x ∈ βs₁, some x ∉ BC.LftVar.openFreeList (βs.map some) κs := by
    intro x hx hm
    obtain ⟨κ, hκm, hκeq⟩ := List.mem_map.mp hm
    have hl := hκ κ hκm
    rw [hκeq] at hl
    rcases BC.LftLive.addLives_iff.mp hl with hy | hy
    · exact hβ₁X x hx (by simp [(BC.LftCtx.mem_lifetimes_iff_live Γ).mpr hy])
    · exact hβ₁βs x hx hy
  -- the signature at `β⃗₁` is layout-equivalent to `τ_fn`
  have hLE : BC.Ty.LayoutEquivalent D τ_fn
      (f_d.sig βs₁ (BC.LftVar.openFreeList (βs₁.map some) κs) τs) := by
    rw [hsigeq, ← hlist]
    exact BC.FunDecl.sig_layoutEquivalent_rename hD hf ρ hmap hfixOut hκnot
      (fun x hx v hv hm => hβ₁τs x hx (BC.Tys.mem_foldl_fullLifetimes hv hm))
      (fun x hx v hv hm => hfresh.not_mem hx
        (Finset.mem_union_right _ (BC.Tys.mem_foldl_lifetimes hv hm)))
      hlτ (fun τ hτ => (hτw τ hτ).toLayout)
  -- it has the binder and the constraints of `τ_fn`
  have hshape₁ : ∀ n₀ C₀ a b, τ_fn = .fnPtr n₀ C₀ a b → ∃ a' b',
      f_d.sig βs₁ (BC.LftVar.openFreeList (βs₁.map some) κs) τs = .fnPtr n₀ C₀ a' b' := by
    intro n₀ C₀ a b hτ
    have hLE' := hLE
    rw [hτ, BC.FunDecl.sig_eq] at hLE'
    rw [BC.FunDecl.sig_eq]
    cases hLE' with
    | refl he =>
        injection he with hn hC
        subst hn
        subst hC
        exact ⟨_, _, rfl⟩
    | fnPtr he₀ he₁ =>
        injection he₀ with hn hC
        injection he₁ with hn' hC'
        subst hn
        subst hC
        rw [← hn', ← hC']
        exact ⟨_, _, rfl⟩
    | tuple he₀ | mutBorrow he₀ | shrBorrow he₀ | mutLoan he₀ | shrLoan he₀ | resBorrow he₀
    | resLoan he₀ | box he₀ | adt he₀ | cons he₀ | bot he₀ | ifThenElse he₀ | variants he₀ =>
        cases he₀
  obtain ⟨τs₁', τ₁', hshape₁'⟩ := hshape₁ n C τs' τ' hshape
  have hsig₁ : f_d.sig βs₁ (BC.LftVar.openFreeList (βs₁.map some) κs) τs =
      D.fnSig f βs₁ (BC.LftVar.openFreeList (βs₁.map some) κs) τs :=
    (hf.fnSig_eq _ _ _).symm
  have hfresh₁ : BC.Fresh n βs₁
      ((Γ.extend X []).lifetimes ∪ BC.LftVar.lifetimesOf κs ∪ BC.Tys.lifetimes τs) :=
    hfr₁.mono fun x hx => by
      simp only [Finset.mem_union] at hx ⊢
      tauto
  have hκ₁ : ∀ κ ∈ κs, BC.LftLiveOpt ((Γ.extend X []).addLives βs₁)
      (BC.LftVar.openFree (βs₁.map some) κ) := by
    intro κ hκm
    obtain ⟨y, hy, hyl⟩ := hκΓ₁ κ hκm
    rw [hy]
    exact BC.LftLive.addLives_iff.mpr (hyl.imp (fun h => BC.LftCtx.live_extend_nil h) id)
  have hτv₁ : ∀ τ_j ∈ τs, BC.Ty.ValidLifetimes (Γ.extend X []) τ_j := fun τ_j hτj =>
    BC.Ty.ValidLifetimes.monoLive (fun _ ha => BC.LftCtx.live_extend_nil ha)
      (hτl τ_j hτj).allValid
  have hlong₁ : ∀ c ∈ BC.LftVarConstraint.openFree (βs₁.map some) C,
      ∃ y, c.longer = some y ∧ (y ∈ Γ.live ∨ y ∈ βs₁) := by
    intro c hc
    have hmem := sig_openFree_longer_mem hfdecl (by simp [BC.LftVar.openFreeList, hlκ])
      hshape₁' c hc
    obtain ⟨κ₀, hκ₀, hκeq⟩ := List.mem_map.mp hmem
    obtain ⟨y, hy, hyl⟩ := hκΓ₁ κ₀ hκ₀
    exact ⟨y, by rw [← hκeq, hy], hyl⟩
  have hE : BC.LftCtx.substLifetimes ρ
      (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)) =
      Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C) := by
    rw [BC.LftCtx.extend_substLifetimesR, BC.LftVarConstraint.substLifetimes_openFree, hmap,
      BC.LftVarConstraint.substLifetimes_eq_self (fun x hx => hfixFn x (hCv x hx)),
      show BC.LftCtx.substLifetimes ρ Γ = Γ from BC.LftCtx.substLifetimes_eq_self ρ hfixΓ]
  have hforget₁ : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC ((Γ.extend X []).extend βs₁
        (BC.LftVarConstraint.openFree (βs₁.map some) C)) ∅ false τ_j := by
    intro j τ_j hj hc
    have hτj : τ_j ∈ τs := List.mem_of_getElem? hj
    have hF₀ := BC.Forgettable.substLifetimesR ρ (hΓ' ▸ hforget j τ_j hj hc)
    rw [hE, BC.Ty.substLifetimes_eq_mapOpt, Finset.image_empty] at hF₀
    -- `ρ` fixes `τ_j` outside its layout annotations, and forgettability only depends on these
    have hF₁ := forgettable_mapOpt_agree hD (hτw τ_j hτj) (k₂ := fun α => α)
      (fun x hx => by
        simp only [Option.map_some, hfixτs x (BC.Tys.mem_foldl_lifetimes hτj hx)])
      (.inl rfl) hF₀
    rw [BC.Ty.mapOptLifetimes_id] at hF₁
    refine forgettable_extend_nil_extend hD hlong₁ (fun x hx => ?_) (hτw τ_j hτj).toL
      (hτw τ_j hτj).closed hF₁
    exact mem_extend_live_of_longer_live hlong₁
      (Or.inl (BC.Ty.lifetimes_allLive (hτl τ_j hτj).allValid x hx))
  obtain ⟨hw₁, hv₁⟩ := Value.WellFormed.of_rvFnPtr hD hf hlκ hlτ hfresh₁ hsig₁ hshape₁' hκ₁ rfl
    hτl hτv₁ hτw hτsym hmove hcopy hforget₁
  have hwτ : BC.Ty.WellFormed D Δ.toBC τ_fn := by
    rw [hsigeq]
    exact BC.FunDecl.sig_wellFormed hD hf βs _ hlτ hτw
  have hval : ∀ {τ₀ : BC.Ty}, BC.Ty.ValidLifetimes (Γ.extend X []) τ₀ →
      BC.Ty.LayoutEquivalent D τ₀ τ_fn → BC.Ty.ValidLifetimes (Γ.extend X []) τ_fn := by
    intro τ₀ h₀ hle
    rw [BC.Ty.allValidLifetimes_iff_lifetimes] at h₀ ⊢
    rw [← hle.lifetimes_eq]
    exact h₀
  refine ⟨Value.WellFormed.fnPtr_layoutEquivalent hD hw₁ hLE.symm hwτ fun n₀ C₀ a b h => ?_,
    hv₁.1, hval hv₁.2.1 hLE.symm, hval hv₁.2.2 hLE.symm⟩
  rw [hshape₁'] at h
  injection h with hn hC
  subst hn
  subst hC
  exact ⟨τs', τ', hshape⟩

private theorem rvFnPtr_sim_of_namespace {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    {f : String} {f_d : BC.FunDecl} {n : Nat} {κs : List BC.LftVar} {τs : List BC.Ty}
    {βs : List Lifetime} {τ_fn : BC.Ty} {C : List BC.LftVarConstraint}
    {τs' : List BC.Ty} {τ' : BC.Ty}
    {C_o : List BC.LftOptConstraint}
    (ν : SymbolicId → SymbolicId)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hf : D.HasFunDecl f f_d)
    (hlκ : κs.length = f_d.lifetimes.length) (hlτ : τs.length = f_d.typeVars.length)
    (hfresh : BC.Fresh n βs (Γ.lifetimes ∪ BC.LftVar.lifetimesOf κs ∪ BC.Tys.lifetimes τs))
    (hsig : τ_fn = D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) κs) τs)
    (hshape : D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) κs) τs = .fnPtr n C τs' τ')
    (hκ : ∀ i (hi : i < κs.length),
      BC.LftLiveOpt (Γ.addLives βs) (BC.LftVar.openFree (βs.map some) κs[i]))
    (hCo : BC.LftVarConstraint.open (βs.map some) 0 C = C_o.map BC.LftOptConstraint.toVar)
    (hΓ' : Γ' = Γ.extend βs C_o)
    (hτl : ∀ j (hj : j < τs.length), BC.Ty.LiveLifetimes Γ τs[j])
    (hτw : ∀ j (hj : j < τs.length), BC.Ty.WellFormed D Δ.toBC τs[j])
    (hτsym : ∀ τ_j ∈ τs, τ_j.symbolicIds = ∅)
    (hmove : ∀ j (hj : j < τs.length), f_d.varIsMove j = true →
      τs[j].Moveable D Δ.toBC)
    (hcopy : ∀ j (hj : j < τs.length), f_d.varIsCopy j = true →
      BC.Copyable D Δ.toBC τs[j])
    (hforget : ∀ j (hj : j < τs.length), f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ' ∅ false τs[j])
    (hsigSymb : τ_fn.substSymbolicIds ν = τ_fn) :
    ∃ Ω' v, EvalRv D Δ Γ Ω (.fnPtr f n κs τs) v Ω' ∧
      Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω.toBCWithSymbolicIds ν ∧
      v.toBCWithSymbolicIds ν = τ_fn := by
  /- `Rv-FnPtr`'s premises, read in the membership form of `Value.WellFormed.of_rvFnPtr`
     and of the LLBCα rule. -/
  have hshape' : τ_fn = .fnPtr n C τs' τ' := hsig.trans hshape
  have hκ' : ∀ κ ∈ κs, BC.LftLiveOpt (Γ.addLives βs) (BC.LftVar.openFree (βs.map some) κ) := by
    intro κ hκm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hκm
    exact hκ i hi
  have hΓ'' : Γ' = Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C) := by
    rw [(BC.LftVarConstraint.openFree_of_openBody_eq hCo).2]
    exact hΓ'
  have hτl' : ∀ τ_j ∈ τs, BC.Ty.LiveLifetimes Γ τ_j := by
    intro τ_j hτj
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτj
    exact hτl j hj
  have hτw' : ∀ τ_j ∈ τs, BC.Ty.WellFormed D Δ.toBC τ_j := by
    intro τ_j hτj
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτj
    exact hτw j hj
  have hmove' : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsMove j = true →
      τ_j.Moveable D Δ.toBC := by
    intro j τ_j h hc
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact hmove j hj hc
  have hcopy' : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsCopy j = true →
      BC.Copyable D Δ.toBC τ_j := by
    intro j τ_j h hc
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact hcopy j hj hc
  have hforget' : ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ' ∅ false τ_j := by
    intro j τ_j h hc
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact hforget j hj hc
  have hvf₀ : Env.VarPayloadsFrozen Γ Ω := hinv.varFrozen.of_consAnonList (vs := [])
  have hp2 := hinv.hiddenPinned2
  have haa := hinv.anchorsAcyclic
  have hf2 := hinv.fks2
  have hkS : Env.SimKitH D Δ Γ [] Ω := hinv.kitH
  /- The stored landing clauses (round m98I): the push keeps the frames below the current one. -/
  obtain ⟨hloT, hploT⟩ := hinv.outerPushPlain_m98I (u := Value.fnPtr f τs τ_fn τ_fn) rfl
  have hksT : Env.SimKitKS D Δ Γ [Value.fnPtr f τs τ_fn τ_fn] Ω :=
    Env.SimKitKS.pushPlain_kst hinv rfl
  /- round m248B: `outer_unexposed` across the push of a function pointer -/
  have houT : Env.MembersUnexposed_m210C D Γ
      (Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn] Ω) :=
    hinv.outerUnexposed.pushNoHidden_m244B (held := []) rfl
  /- round m354A: `outer_nf_syn` across the push -/
  have hnfT : Env.OuterNFSyn_m349I Γ (Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn] Ω) :=
    hinv.outerNFSyn.consAnon_m354A
  have hmbT : Env.OuterMbSyn_m353I Γ (Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn] Ω) :=
    hinv.outerMbSyn.consAnon_m367B
  /- round m203A (plan K3): F‴ₕ across the push of a function pointer (no mutable borrow), no row
     `Env.SimKitOpen.fksVA` -/
  have hfvaT : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn] Ω) :=
    Env.FksViewHidUnprot_m112D.pushNoMB_m114D hinv rfl fun _ _ _ _ _ _ _ hr => (Read.no_mutBorrow_of_leaf
        (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => by cases h) _ _ _ _ _ _ _ hr).elim
  have hrbF₀ : Env.RbHiddenEq Ω := hinv.rbNil_m418B
  have hupF₀ : Env.UpWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.upWf
  have hpin2VF₀ : Env.CurHiddenPinned2V Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
  obtain ⟨⟨hwf, hanon, hfrozen, hanch⟩, hclosed, hacyc, hhwHeld, hpin, hlinks, hfks, horc, hac⟩ := hinv
  replace hfrozen := hfrozen.stored
  replace hanch := hanch.stored
  have hhw : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hhwHeld
  have hwf₀ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hwf
  obtain ⟨hwt, -⟩ := Value.WellFormed.of_rvFnPtr_extend (X := Ω.hidden) hwf₀.declsWf hf hlκ hlτ
    hfresh hsig hshape' hκ' hΓ'' hτl' hτw' hτsym hmove' hcopy' hforget'
  obtain ⟨-, hal⟩ := Value.WellFormed.of_rvFnPtr hwf₀.declsWf hf hlκ hlτ hfresh hsig hshape'
    hκ' hΓ'' hτl' (fun τ_j hτj => (hτl' τ_j hτj).allValid) hτw' hτsym hmove' hcopy' hforget'
  have leaf : ∀ {Q r}, Read (Value.fnPtr f τs τ_fn τ_fn) Q r → r = .fnPtr f τs τ_fn τ_fn := by
    intro Q r hr
    cases Q with
    | nil => exact hr.det (.base rfl rfl)
    | cons e Q =>
        obtain ⟨c, hc, _⟩ := Read.cons_iff.mp hr
        simp [Value.childAt] at hc
  have hwf' := wf_consAnon_loanFree hwf₀ rfl rfl (Value.WellFormed.toHctx hwf₀.declsWf hwt)
    (hal.monoLive fun _ h => BC.LftCtx.live_extend_nil h)
    (fun hr' => absurd (leaf hr') (by simp))
    (fun hr' => absurd (leaf hr') (by simp))
  have hcc : (Value.fnPtr f τs τ_fn τ_fn).ClosedCycles := by
    refine .of_children trivial ?_
    intro e w hc
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  have hnb : (Value.fnPtr f τs τ_fn τ_fn).NoMutOrCyclicBorrow := by
    intro Q w w_c ℓ hread
    rw [leaf hread]
    simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow]
  have heval := EvalRv.fnPtr (D := D) (Δ := Δ) (Ω := Ω) rfl hf hlκ hlτ hfresh hsig hshape' hκ'
    hCo hΓ' hτl' hτw' hmove' hcopy' hforget' hτsym rfl rfl
  obtain ⟨hpin', hlinks', hfks'⟩ := Env.selfrefFields_consAnon_leaf
    (w := .fnPtr f τs τ_fn τ_fn) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun he => by cases he)
    (fun he => by cases he) rfl ⟨hpin, hlinks, hfks⟩
  have hkT : Env.SimKitH D Δ Γ [Value.fnPtr f τs τ_fn τ_fn] Ω :=
    hkS.pushPlain rfl
      (fun hr => Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => by cases h) _ _ _ _ _ _ _ hr)
      (.of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ _ h => by cases h))
      (.of_leafNode (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ _ h => by cases h))
  refine ⟨Ω, _, heval,
    Env.SimInvariant.PreFlip.toSimHO_m90I (hvf := hvf₀.consAnon (by simp [Call.varPayloads])) (hkh := hkT)
      (hlo := hloT) (hplo := hploT) (hks := hksT) (hfva := hfvaT) (hou := houT)
      (hnf := hnfT)
      /- round m418B: `rb_hidden_eq` (a function pointer pushed) -/
      (hrb := hrbF₀.consAnon (.leafNo (fun e => by
          cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        fun a ha => by simp [Value.hidden] at ha)
      (hmb := hmbT)
      (hpin2V := hpin2VF₀.consAnon rfl)
      (hhpin2V := (Env.HeldHiddenPinned2V.nil Γ Ω).cons_of_noMutBorrow
        (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
        (fun p => by simp [Env.consAnonList, Env.anchors_consAnon, Value.anchorList, Value.folds])
        (fun P ℓ' α₀ a τ₀ τ w hr => Read.no_mutBorrow_of_leaf
          (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ h => by cases h) P ℓ' α₀ (some a) τ₀ τ w hr))
      (hhh := Env.HeldHiddenWf.single hhw
        (fun a ha => by simpa [Env.hidden_consAnon, Value.hidden] using ha)
        (fun a ha => Or.inl (BC.LftCtx.live_sub_lifetimes Γ _
          (BC.Ty.ValidLifetimes.live_of_mem _ hal.2.1 (by simpa only [Value.toBC] using ha))))) ⟨⟨by simpa [Env.consAnonList] using hwf', fun hm hb => by
        rw [show Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn] Ω =
            Env.consAnon (.fnPtr f τs τ_fn τ_fn) Ω from rfl,
          Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden])]
        exact hanon hm hb,
        (hfrozen.consAnonList (held' := [_]) (fun _ hp => hp)).toOuterFrozen
          (Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_of_hidden_nil rfl)), (hanch.consAnonList (held' := [_]) (fun _ hp => hp)).toStored
          (Env.hctx_frozen_le_of_eq (Env.hctx_consAnon_of_hidden_nil rfl))⟩,
      hclosed.consAnon hcc, hacyc.consAnon_noMutOrCyclicBorrow hnb,
      by simpa [Env.consAnonList] using hhw.consAnon (v := .fnPtr f τs τ_fn τ_fn) rfl trivial,
      hpin', hlinks', hfks',
      horc.consAnonList (held' := [_]) (fun _ hp => hp)
        (fun a => by simp [Env.consAnonList, Env.hidden_consAnon, Value.hidden])
        (by
          rw [show Env.consAnonList [Value.fnPtr f τs τ_fn τ_fn] Ω =
              Env.consAnon (.fnPtr f τs τ_fn τ_fn) Ω from rfl,
            Env.hctx_consAnon_of_hidden_nil (by simp [Value.hidden])]
          rfl),
      Env.AnchorsContained.consAnon (show Env.AnchorsContained Γ Ω from hac) rfl trivial,
      hp2.consAnonList_cons rfl, haa.consAnonList_cons (Value.anchorList_eq_nil_of_hidden rfl),
      Env.FrozenKillSteps2W.ofReal (Env.FrozenKillStepsHeld2.consAnon_leaf
        (w := .fnPtr f τs τ_fn τ_fn) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun he => by cases he)
        rfl hf2),
      hupF₀.consAnon_of_hidden_nil rfl⟩,
    rfl, ?_⟩
  simpa only [Value.toBCWithSymbolicIds, Value.toBC] using hsigSymb

theorem rvalue_sim_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {rv : BC.Rvalue} {τ : BC.Ty} {Ω_r' : BC.Env}
    (η : Equiv.Perm SymbolicId)
    (hbc : BC.EvalRv D Δ.toBC Γ (Ω.toBCWithSymbolicIds η) rv τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsym : RvalueFnArgsSymbolFree rv)
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) :
    (∃ Ω' v, EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds η = Ω_r' ∧ v.toBCWithSymbolicIds η = τ) ∨
      EvalRvAbort D Δ Γ Ω rv := by
  cases hbc with
  | resBorrow hrv hacc hα hab hpc hpf halp half hwr hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvResBorrow_sim_of_permutation η hinv hacc hα (BC.LftLe.live hab hα) hab hpc hpf
        halp half hwr hup_r'
  | op hrv ho =>
      refine Or.inl ?_
      subst hrv
      obtain ⟨Ω', v, he, hi, hb, ht⟩ := operand_sim_of_namespace η.injective ho hinv
      exact ⟨Ω', v, .op rfl he, hi, hb, ht⟩
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, -⟩ :=
        rvMutBorrow_sim2_of_permutation η hinv hacc hcompat hwfτ hβ hαβ hwr hup_r'
      exact ⟨Ω', v, he, hi, hb, ht⟩
  | shrBorrowFresh hrv hacc hβ hαβ hal_c hwr hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvShrBorrowFresh_sim_of_permutation η hinv hacc hβ hαβ (.refl) hal_c hwr hup_r'
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hal_c hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvShrBorrowBorrow_sim_of_permutation η hinv hacc hβ hαβ hproj .refl hal_c
  | shrBorrowLoan hrv hacc hβ hαβ hproj hal_c hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvShrBorrowLoan_sim_of_permutation η hinv hacc hβ hαβ hproj .refl hal_c
  | boolNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBoolNot_sim_of_namespace η.injective hinv ho
  | binOpArith hrv ho₁ ho₂ hτ =>
      subst hrv; subst hτ
      exact rvBinOpArith_sim_of_namespace η.injective hinv ho₁ ho₂
  | binOpCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpCmp_sim_of_namespace η.injective hinv ho₁ ho₂
  | binOpBoolCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpBoolCmp_sim_of_namespace η.injective hinv ho₁ ho₂
  | intNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvIntNot_sim_of_namespace η.injective hinv ho
  | intNeg hrv ho hsigned hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvIntNeg_sim_of_namespace η.injective hinv ho hsigned
  | binOpBit hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpBit_sim_of_namespace η.injective hinv ho₁ ho₂
  | binOpBoolBit hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpBoolBit_sim_of_namespace η.injective hinv ho₁ ho₂
  | binOpShift hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBinOpShift_sim_of_namespace η.injective hinv ho₁ ho₂
  | intCast hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvIntCast_sim_of_namespace η.injective hinv ho
  | boolCast hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      exact rvBoolCast_sim_of_namespace η.injective hinv ho
  | new hrv ho hτ =>
      refine Or.inl ?_
      subst hrv; subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, -⟩ := rvNew_sim_of_namespace η.injective hinv ho
      exact ⟨Ω', v, he, hi, hb, ht⟩
  | fnPtr hrv hf hlκ hlτ hfresh hsig hshape hκ hCo hΓ' hτl hτw hmove hcopy hforget _ =>
      refine Or.inl ?_
      subst hrv
      have hτsym : ∀ τ ∈ _, BC.Ty.symbolicIds τ = ∅ := hsym
      exact rvFnPtr_sim_of_namespace η hinv hf hlκ hlτ hfresh hsig hshape hκ hCo hΓ' hτl hτw
        hτsym hmove hcopy hforget (by
          rw [hsig, hf.fnSig_eq]
          exact BC.Ty.substSymbolicIds_eq_self_of_symbolicIds _
            (BC.FunDecl.sig_symbolicIds_empty (hinv.1.1.declsWf.funDecl hf) hτsym))

/-- The held-value fact of the rvalues that move nothing: new borrows have live initial
    lifetimes, literals and function pointers none. -/
theorem EvalRv.heldPinned_simple {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {rv : BC.Rvalue}
    {v : Value} (he : EvalRv D Δ Γ Ω rv v Ω')
    (hhw : Env.HiddenWf Γ (Env.consAnonList [v] Ω'))
    (hop : ∀ o, rv ≠ .op o) (hnew : ∀ o, rv ≠ .new o) (hmb : ∀ p, rv ≠ .mutBorrow p) :
    Env.HeldPinned Γ [v] Ω' := by
  refine Env.HeldPinned.of_live hhw ?_
  intro u hu a ha
  simp only [List.mem_singleton] at hu
  subst hu
  cases he with
  | op hrv => exact absurd hrv (hop _)
  | new hrv => exact absurd hrv (hnew _)
  | mutBorrow hrv => exact absurd hrv (hmb _)
  | shrBorrowFresh _ _ hβ _ _ _ _ _ hv =>
      subst hv
      simp only [Value.initLfts, reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
      subst ha
      exact hβ
  | shrBorrowBorrow _ _ _ _ hβ _ _ _ _ _ _ hv =>
      subst hv
      simp only [Value.initLfts, reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
      subst ha
      exact hβ
  | shrBorrowLoan _ _ _ hβ _ _ _ _ _ _ hv =>
      subst hv
      simp only [Value.initLfts, reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
      subst ha
      exact hβ
  | resBorrow _ _ _ hα hβ _ _ _ _ _ _ hv =>
      subst hv
      simp only [Value.initLfts, reduceCtorEq, ↓reduceIte, Finset.mem_union,
        Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hα
      · exact hβ
  | boolNot _ _ _ hv | intNot _ _ _ hv | intCast _ _ _ hv | boolCast _ _ _ hv
  | intNeg _ _ _ _ hv | binOpCmp _ _ _ _ _ hv | binOpBoolCmp _ _ _ _ _ hv
  | binOpBit _ _ _ _ _ hv | binOpBoolBit _ _ _ _ _ hv | binOpShift _ _ _ _ _ hv
  | binOpArith _ _ _ _ _ _ hv =>
      subst hv
      simp [Value.initLfts] at ha
  | fnPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv _ =>
      subst hv
      simp [Value.initLfts] at ha

/-- Clause 2 (P33) of the rvalues that move nothing: their results hold no mutable borrow. -/
theorem EvalRv.heldPinned2_simple {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {rv : BC.Rvalue}
    {v : Value} (he : EvalRv D Δ Γ Ω rv v Ω')
    (hop : ∀ o, rv ≠ .op o) (hnew : ∀ o, rv ≠ .new o) (hmb : ∀ p, rv ≠ .mutBorrow p) :
    Env.HeldPinned2 Γ [v] Ω' := by
  intro u hu
  simp only [List.mem_singleton] at hu
  subst hu
  refine Value.Pinned2In.of_noMB (Read.no_mutBorrow_of_leaf ?_ ?_)
  · cases he with
    | op hrv => exact absurd hrv (hop _)
    | new hrv => exact absurd hrv (hnew _)
    | mutBorrow hrv => exact absurd hrv (hmb _)
    | fnPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv _ =>
        subst hv
        intro e
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => rfl
    | shrBorrowFresh | shrBorrowBorrow | shrBorrowLoan | resBorrow | boolNot | binOpArith
      | binOpCmp | binOpBoolCmp | intNot | intNeg | binOpBit | binOpBoolBit | binOpShift
      | intCast | boolCast =>
        rename_i hv _
        subst hv
        intro e
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  · cases he with
    | op hrv => exact absurd hrv (hop _)
    | new hrv => exact absurd hrv (hnew _)
    | mutBorrow hrv => exact absurd hrv (hmb _)
    | fnPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv _ =>
        subst hv
        intro _ _ _ _ _ _ h
        cases h
    | shrBorrowFresh | shrBorrowBorrow | shrBorrowLoan | resBorrow | boolNot | binOpArith
      | binOpCmp | binOpBoolCmp | intNot | intNeg | binOpBit | binOpBoolBit | binOpShift
      | intCast | boolCast =>
        rename_i hv _
        subst hv
        intro _ _ _ _ _ _ h
        cases h

/-- `rvalue_sim_of_permutation`, also giving the held-value fact of the result. -/
theorem rvalue_sim_pinned_of_permutation {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {rv : BC.Rvalue} {τ : BC.Ty} {Ω_r' : BC.Env}
    (η : Equiv.Perm SymbolicId)
    (hbc : BC.EvalRv D Δ.toBC Γ (Ω.toBCWithSymbolicIds η) rv τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hsym : RvalueFnArgsSymbolFree rv)
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) :
    (∃ Ω' v, EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
      Env.HeldPinned Γ [v] Ω' ∧ Env.HeldPinned2 Γ [v] Ω' ∧
      Ω'.toBCWithSymbolicIds η = Ω_r' ∧ v.toBCWithSymbolicIds η = τ) ∨
      EvalRvAbort D Δ Γ Ω rv := by
  by_cases hspecial : (∃ o, rv = .op o) ∨ (∃ o, rv = .new o) ∨ (∃ p, rv = .mutBorrow p)
  · refine Or.inl ?_
    rcases hspecial with ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨p, rfl⟩
    · cases hbc with
      | op hrv ho =>
          cases hrv
          obtain ⟨Ω', v, he, hi, hb, ht, hp, hp2⟩ :=
            operand_sim_held_pinned2_of_namespace η.injective ho hinv rfl (fun _ h => by cases h)
              (fun _ h => by cases h)
          exact ⟨Ω', v, .op rfl he, hi, hp, hp2, hb, ht⟩
      | resBorrow hrv | mutBorrow hrv | shrBorrowFresh hrv | shrBorrowBorrow hrv
      | shrBorrowLoan hrv | boolNot hrv | binOpArith hrv | binOpCmp hrv | binOpBoolCmp hrv
      | intNot hrv | intNeg hrv | binOpBit hrv | binOpBoolBit hrv | binOpShift hrv
      | intCast hrv | boolCast hrv | new hrv | fnPtr hrv => cases hrv
    · cases hbc with
      | new hrv ho hτ =>
          cases hrv
          subst hτ
          obtain ⟨Ω', v, he, hi, hb, ht, hp, hp2⟩ := rvNew_sim_of_namespace η.injective hinv ho
          exact ⟨Ω', v, he, hi, hp, hp2, hb, ht⟩
      | resBorrow hrv | mutBorrow hrv | shrBorrowFresh hrv | shrBorrowBorrow hrv
      | shrBorrowLoan hrv | boolNot hrv | binOpArith hrv | binOpCmp hrv | binOpBoolCmp hrv
      | intNot hrv | intNeg hrv | binOpBit hrv | binOpBoolBit hrv | binOpShift hrv
      | intCast hrv | boolCast hrv | op hrv | fnPtr hrv => cases hrv
    · cases hbc with
      | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
          cases hrv
          subst hτ
          obtain ⟨Ω', v, he, hi, hb, ht, hp, hp2⟩ :=
            rvMutBorrow_sim2_of_permutation η hinv hacc hcompat hwfτ hβ hαβ hwr hup_r'
          exact ⟨Ω', v, he, hi, hp, hp2, hb, ht⟩
      | resBorrow hrv | new hrv | shrBorrowFresh hrv | shrBorrowBorrow hrv
      | shrBorrowLoan hrv | boolNot hrv | binOpArith hrv | binOpCmp hrv | binOpBoolCmp hrv
      | intNot hrv | intNeg hrv | binOpBit hrv | binOpBoolBit hrv | binOpShift hrv
      | intCast hrv | boolCast hrv | op hrv | fnPtr hrv => cases hrv
  · rcases rvalue_sim_of_permutation η hbc hinv hsym hup_r' with ⟨Ω', v, he, hi, hb, ht⟩ | hab
    · refine Or.inl ⟨Ω', v, he, hi, EvalRv.heldPinned_simple he hi.hiddenWf ?_ ?_ ?_,
        EvalRv.heldPinned2_simple he ?_ ?_ ?_, hb, ht⟩
      · exact fun o h => hspecial (Or.inl ⟨o, h⟩)
      · exact fun o h => hspecial (Or.inr (Or.inl ⟨o, h⟩))
      · exact fun p h => hspecial (Or.inr (Or.inr ⟨p, h⟩))
      · exact fun o h => hspecial (Or.inl ⟨o, h⟩)
      · exact fun o h => hspecial (Or.inr (Or.inl ⟨o, h⟩))
      · exact fun p h => hspecial (Or.inr (Or.inr ⟨p, h⟩))
    · exact Or.inr hab

theorem rvalue_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : BC.Rvalue}
    {τ : BC.Ty} {Ω_r' : BC.Env}
    (hbc : BC.EvalRv D Δ.toBC Γ Ω.toBC rv τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hD : D.WellFormed) (hsym : RvalueFnArgsSymbolFree rv)
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) :
    RvSim D Δ Γ Ω rv τ Ω_r' ∨ EvalRvAbort D Δ Γ Ω rv := by
  cases hbc with
  | resBorrow hrv hacc hα hab hpc hpf halp half hwr hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvResBorrow_sim hinv hacc hα (BC.LftLe.live hab hα) hab hpc hpf halp half hwr hup_r'
  | op hrv ho =>
      refine Or.inl ?_
      subst hrv
      exact rvOp_sim (operand_sim ho hinv)
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      obtain ⟨Ω', v, he, hi, hb, ht, -⟩ := rvMutBorrow_sim hinv hacc hcompat hwfτ hβ hαβ hwr hup_r'
      exact ⟨Ω', v, he, hi, hb, ht⟩
  | shrBorrowFresh hrv hacc hβ hαβ hal_c hwr hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvShrBorrowFresh_sim hinv hacc hβ hαβ
        (.refl) hal_c hwr hD hup_r'
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hal_c hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvShrBorrowBorrow_sim hinv hacc hβ hαβ hproj .refl hal_c
  | shrBorrowLoan hrv hacc hβ hαβ hproj hal_c hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvShrBorrowLoan_sim hinv hacc hβ hαβ hproj .refl hal_c
  | boolNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvBoolNot_sim hinv ho
  | binOpArith hrv ho₁ ho₂ hτ =>
      subst hrv
      subst hτ
      exact rvBinOpArith_sim hinv ho₁ ho₂
  | binOpCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvBinOpCmp_sim hinv ho₁ ho₂
  | binOpBoolCmp hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvBinOpBoolCmp_sim hinv ho₁ ho₂
  | intNot hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvIntNot_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbolicIds_id] using ho)
  | intNeg hrv ho hsigned hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvIntNeg_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbolicIds_id] using ho) hsigned
  | binOpBit hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvBinOpBit_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbolicIds_id] using ho₁) ho₂
  | binOpBoolBit hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvBinOpBoolBit_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbolicIds_id] using ho₁) ho₂
  | binOpShift hrv ho₁ ho₂ hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvBinOpShift_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbolicIds_id] using ho₁) ho₂
  | intCast hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvIntCast_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbolicIds_id] using ho)
  | boolCast hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvBoolCast_sim_of_namespace Function.injective_id hinv
          (by simpa only [Env.toBCWithSymbolicIds_id] using ho)
  | new hrv ho hτ =>
      refine Or.inl ?_
      subst hrv
      subst hτ
      exact rvNew_sim hinv ho
  | fnPtr hrv hf hlκ hlτ hfresh hsig hshape hκ hCo hΓ' hτl hτw hmove hcopy hforget _ =>
      refine Or.inl ?_
      subst hrv
      simpa only [RvSim, Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
        rvFnPtr_sim_of_namespace id hinv hf hlκ hlτ hfresh hsig hshape hκ hCo hΓ' hτl hτw
          hsym hmove hcopy hforget (BC.Ty.substSymbolicIds_id _)

end BorrowCheck.LLBCA

end
