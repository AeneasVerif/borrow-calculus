module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqHide418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterLandingTransport98
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Pin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedFormSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FormTransfer
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports

/-!
# Reorg-Subtype at a named binding that keeps its BC view

A Reorg-Subtype step that rewrites one named binding `x` into a subtype with the *same* BC view
and no new initial lifetime keeps `sim_inv`, given `frozen_kill_steps` of the result. This is the
step policy P needs inside a folded value before it is exposed (Reorg-Unfold, the Eval-Match
reveals, the exposure G1 of `Reorg/Subtype.lean`, `reports/bc3-r10w2-unfold.md` Checkpoint 3):
the subtyping only rewrites fields of a folded value, which BC does not see.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- The lifetimes of the other variants of a set of variants are lifetimes of its BC view (a
    local copy of `Value.lifetimes_variants_set_none_subset_toBC`, `Environment/VariantsValid.lean`,
    which this module does not import). -/
private theorem Value.lifetimes_variants_set_none_subset_toBC_si {T : String} {n : Nat}
    {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))} :
    (BC.Ty.variants T τs (V.set n none)).lifetimes ⊆
      (Value.variants T n τs vs V).toBC.lifetimes := by
  intro x hx
  obtain ⟨υs, hυs, υ, hυ, hx⟩ := BC.Ty.mem_lifetimes_variants.mp hx
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem hυs
  have hmn : m ≠ n := by
    rintro rfl
    simp at he
  rw [List.getElem_set_ne (Ne.symm hmn)] at he
  simp only [Value.toBC]
  refine BC.Ty.mem_lifetimes_variants.mpr ⟨υs, List.mem_iff_getElem.mpr ⟨m, by simpa using hm, ?_⟩,
    υ, hυ, hx⟩
  rw [List.getElem_set_ne (Ne.symm hmn)]
  exact he

/-- `Env.VariantsValid` from `Env.AllValidLifetimes` and the third conjunct of `hidden_wf` (a local
    copy of `Env.VariantsValid.of_hidden`, `Environment/VariantsValid.lean`). -/
private theorem Env.VariantsValid.of_hidden_si {Γ : BC.LftCtx} {Ω : Env}
    (hal : Env.AllValidLifetimes Γ Ω)
    (h3 : ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings →
      Ω.hidden.toFinset ∩ v.toBC.lifetimes = ∅) : Env.VariantsValid Γ Ω := by
  intro x v hv P T n τs vs V hvis hr
  have hV : (BC.Ty.variants T τs V).ValidLifetimes (Env.hctx Γ Ω) := ((hal _ hv).read hr).2
  rw [BC.Ty.allValidLifetimes_iff_lifetimes] at hV ⊢
  intro a ha
  have hlive := hV a (BC.Ty.mem_lifetimes_variants.mpr
    (by
      obtain ⟨υs, hυs, υ, hυ, hx⟩ := BC.Ty.mem_lifetimes_variants.mp ha
      exact ⟨υs, (List.mem_or_eq_of_mem_set hυs).resolve_right (by simp), υ, hυ, hx⟩))
  have hbc := Read.toBC_lifetimes_subset hr hvis
    (Value.lifetimes_variants_set_none_subset_toBC_si ha)
  rcases Finset.mem_union.mp hlive with h | h
  · exact h
  · have hmem : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes := Finset.mem_inter.mpr ⟨h, hbc⟩
    rw [h3 x v hv] at hmem
    simp at hmem

/-- **The kit conjuncts across a view-preserving Reorg-Subtype at a named binding**
    (`Env.SimKitB`): PMB and PFE across the retargeting. No dead forms (the former residue R-DF-RT
    is deleted, `reports/bc3-w2-r2b.md`). -/
theorem Env.SimKitB.updateNamed {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {i : Nat} {out : Value}
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings) :
    Env.SimKitB D Δ Γ (Ω.update i out) := by
  have hW : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := hbindings.hctx_eq
  have hk₀ : Env.SimKitB D Δ Γ Ω := hinv.kitB
  exact ⟨hk₀.pmbAnchorsHidden.of_retarget hW hbindings.forall₂,
    Env.PhiFoldExists.of_retarget hk₀.phiFoldExists hbindings.forall₂⟩

/-- **A view-preserving Reorg-Subtype at a named binding keeps `sim_inv`.** The new value `out`
    of the named binding `x` is an LLBCα subtype of the old one with the same BC view and no new
    initial lifetime; it is valid, well formed and linked; `frozen_kill_steps` and
    `outer_revealed_covered` hold of the result. The latter is not a consequence of the
    subtyping when `x` is outside the current frame: Subtype-Adt subtypes the fields of a folded
    value pointwise, which can raise a cover above every forgettable view
    (`reports/bc3-assess-orc-subtype.md` §2.1); each caller supplies it
    (`Env.SimInvariant.subtypeAt`: current frame; `Env.SimInvariant.lowerLive`:
    `BC.Forgettable.lowerCur`). L7.2 (`hp2`) and the outer-view conjunct of FKS v2 (`hO`) of the
    result are given from the retargeting; (R) of FKS v2 follows from L7.2
    (`Env.HiddenPinned2.revealLive`). -/
theorem Env.SimInvariant.subtypeNamed_ofG {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {i : Nat} {x : String} {old out : Value}
    (hget : Ω.bindings[i]? = some (.named x, old))
    (hsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet old out)
    (halOut : Value.AllValidLifetimes (Env.hctx Γ Ω) out)
    (hwfOut : Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ out)
    (hmutOut : out.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hsharedOut : out.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hto : out.toBC = old.toBC) (hinit : out.initLfts ⊆ old.initLfts)
    (hanch : Ω.curFrame.bindings.length ≤ i → old.AnchStep_m155I out)
    (hfks : Env.FrozenKillStepsV1 D Δ Γ (Ω.update i out))
    (horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out))
    (hp2 : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings →
      (Ω.update i out).HiddenPinned2 Γ)
    (hO : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings →
      Env.FksOuter D Δ Γ (Ω.update i out)) (hac : old.ACKept out)
    (hfva : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings →
      Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out))
    (hp2V : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings →
      Env.CurHiddenPinned2V Γ (Ω.update i out))
    (fin : Ω.curFrame.bindings.length ≤ i → Env.SimInvariant.PreFlip D Δ Γ [] (Ω.update i out) →
      Env.VarPayloadsFrozen Γ (Ω.update i out) → Env.SimKitB D Δ Γ (Ω.update i out) →
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings →
      Env.SimInvariant D Δ Γ [] (Ω.update i out)) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hl : Ω.lookup i = some old := by simp [Env.lookup, hget]
  have hbindings := RetargetedBindings.updateNamed hwf hget rfl hsub halOut hwfOut hmutOut
    hsharedOut hac
  have hbind : (Ω.update i out).bindings = Ω.bindings.set i (.named x, out) :=
    Env.bindings_update Ω i out hget
  have hmem {b : BC.Binder} {v : Value} (h : (b, v) ∈ (Ω.update i out).bindings) :
      (b, v) ∈ Ω.bindings ∨ (b = .named x ∧ v = out) := by
    rw [hbind] at h
    rcases List.mem_or_eq_of_mem_set h with h | h
    · exact .inl h
    · simp only [Prod.mk.injEq] at h
      exact .inr h
  have hmem₀ : (BC.Binder.named x, old) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hhid, hval, hhw'⟩ := hbindings.hiddenWf_selfref hhw
  have hheq : (Ω.update i out).hidden = Ω.hidden := hbindings.hidden_eq
  have hhw'' : Env.HiddenWf Γ (Ω.update i out) := hhw' fun y v' hv a ha => by
    rcases hmem hv with hv | ⟨-, rfl⟩
    · intro hah
      have h : a ∈ Ω.hidden.toFinset ∩ v'.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, ha⟩
      rw [hhw.2.2.1 y v' hv] at h
      simp at h
    · intro hah
      rw [hto] at ha
      have h : a ∈ Ω.hidden.toFinset ∩ old.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, ha⟩
      rw [hhw.2.2.1 x old hmem₀] at h
      simp at h
  have hfrozen : Env.OuterFrozen Γ (Ω.update i out) :=
    ((hinv.core.outerFrozen.stored : Env.OuterFramesFrozen (Env.hctx Γ Ω) Ω).update hl
      (fun h a ha => by
        rcases Finset.mem_union.mp ha with ha | ha
        · rw [hto] at ha
          exact h (Finset.mem_union_left _ ha)
        · exact h (Finset.mem_union_right _ (hinit ha)))).toOuterFrozen
      (Env.hctx_frozen_mono_of_anchors subset_rfl
        (Ω' := Ω.update i out) (fun p hp => by rw [hbindings.anchors_eq]; exact hp))
  obtain ⟨hcore, hcc, hacyc, hhw3⟩ :=
    hbindings.coreFacts_of_shrink hD hwf.mono_allowDead hinv.core.anonDroppable
      hinv.closedCycles hinv.borrowDepAcyclic hval hhw'' hfrozen
      (hbindings.outerAnchOut_m166A (Env.RetargetOut_m166A.update hl
        (by rw [hto]; exact Finset.union_subset_union subset_rfl hinit) hanch) hfrozen
        hinv.core.outerAnch)
  have hpl := hbindings.pinnedLinks hD hwf hinv.pinnedLinks
  have hhp : (Ω.update i out).HiddenPinned Γ := by
    refine (hinv.hiddenPinned : Ω.HiddenPinned Γ).transportW (fun a => by rw [hheq]; rfl)
      (fun p hp => by rw [hbindings.anchors_eq]; exact hp)
      (fun y v hv => ?_)
    rcases hmem hv with hv | ⟨hy, rfl⟩
    · exact ⟨v, hv, subset_rfl⟩
    · injection hy with hy
      subst hy
      exact ⟨old, hmem₀, hinit⟩
  have hwal' : Env.WellFormedAndLive D Δ Γ (Ω.update i out) := by
    simpa only [Env.consAnonList_nil] using hcore.wellFormedAndLive
  have hheld : Env.FrozenKillStepsHeld2 D Δ Γ 0 (Ω.update i out) :=
    .of_v1_zero hfks ((hp2 hbindings).revealLive hwal'.consHidesNothing) (hO hbindings)
  have hk := Env.SimKitB.updateNamed hinv hbindings
  have hup' : Env.UpWf Γ (Env.consAnonList [] (Ω.update i out)) := by
    rw [Env.consAnonList_nil]
    refine (by simpa only [Env.consAnonList_nil] using hinv.upWf : Env.UpWf Γ Ω).congr
      (by rw [Env.upConstraints_update])
      (fun a ha => by rwa [hheq])
      (fun p hp => by rwa [hbindings.anchors_eq] at hp)
      (fun y v' hv β hβ => ?_)
    rcases hmem hv with hv | ⟨-, rfl⟩
    · exact ⟨y, v', hv, hβ⟩
    · exact ⟨x, old, hmem₀, hto ▸ hβ⟩
  have hpf : Env.SimInvariant.PreFlip D Δ Γ [] (Ω.update i out) :=
    ⟨hcore, hcc, hacyc, hhw3, hhp, hpl, Env.frozenKillStepsHeld_zero.mpr hfks, horc,
      Env.AnchorsContained.update hinv.anchorsContained hl (fun a => by rw [hheq])
        (fun p hp => by rw [hsub.anchorList_eq]; exact hp)
        (hac (hhw.2.2.2 _ _ hmem₀).anchorsDead).2,
      Env.HiddenPinned2W.ofReal (hp2 hbindings),
      hinv.anchorsAcyclic.of_anchors_eq hbindings.anchors_eq,
      Env.FrozenKillSteps2W.ofReal hheld, hup'⟩
  have hvf : Env.VarPayloadsFrozen Γ (Ω.update i out) := hinv.varFrozen.update hl
    fun w hw => (Call.subtype_varPayloads hsub) ▸ hw
  /- `outer_prot_forms`: for a binding of the current frame, the outer bindings are unchanged; for
    an outer binding, the finisher `fin`. -/
  have hsim : Env.SimInvariant D Δ Γ [] (Ω.update i out) := by
    by_cases hi : i < Ω.curFrame.bindings.length
    · have hdo₀ : Env.OuterProtForms D Δ Γ Ω := by
        simpa only [Env.consAnonList_nil] using hinv.outerProtForms
      have hcur := Env.curFrame_bindings_length_update Ω i out
      have hout : ∀ j, Ω.curFrame.bindings.length ≤ j →
          (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj => by
        rw [hbind, List.getElem?_set_ne (by omega)]
      have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hheq]
      have hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by
        rw [hbindings.anchors_eq]
      /- The stored landing clauses (round m98I): the frames below the current one are unchanged
         (no retarget row needed for a current-frame binding). -/
      have hshift : ∀ k, (Ω.update i out).bindings[k + (Ω.update i out).curFrame.bindings.length]? =
          Ω.bindings[k + Ω.curFrame.bindings.length]? := fun k => by
        rw [hcur]
        exact hout _ (Nat.le_add_left _ _)
      obtain ⟨hlo, hplo⟩ := hinv.outerShift_m98I (held' := []) (Ω' := Ω.update i out) hshift hH
        fun p hp => (hA p).mpr hp
      exact hpf.toSimOO_m98I hvf hk
        (hdo := Env.OuterProtForms.of_outerSame (Ω' := Ω.update i out) hdo₀ hcur hout hH hA)
        (hlo := hlo) (hplo := hplo)
        (hks := Env.SimKitKS.of_outerSame hinv hcur hout hH hA)
        (hfva := by simpa only [Env.consAnonList_nil] using hfva hbindings)
        /- round m248B: `outer_unexposed` (a current-frame binding: the outer ones are kept) -/
        (hou := by
          simpa only [Env.consAnonList_nil] using
            (show Env.MembersUnexposed_m210C D Γ Ω by
              simpa only [Env.consAnonList_nil] using hinv.outerUnexposed).of_outerSub_m248B
              (fun j hj => ⟨hcur ▸ hj, hout j (hcur ▸ hj)⟩)
              (Env.memLfts_m210C_subset_m244B subset_rfl subset_rfl hA))
        /- round m354A: `outer_nf_syn` (outer frames, hidden lifetimes and anchor pairs kept) -/
        (hnf := hinv.outerNFSyn_outerSame_m354A hcur hout hH hA)
        (hmb := hinv.outerMbSyn_outerSame_m367B hcur hout hH hA)
        /- round m418B: `rb_hidden_eq` (the subtyped value keeps every reserved borrow's initial
           lifetimes; hidden lifetimes kept) -/
        (hrb := by
          rw [Env.consAnonList_nil]
          exact hinv.rbNil_m418B.update ((hinv.rbNil_m418B.lookup hl).subtype hsub)
            fun a ha => by rwa [hheq] at ha)
        (hpin2V := by simpa only [Env.consAnonList_nil] using hp2V hbindings)
    · /- round m203A (plan K4): the finisher gets the retargeting and chooses where the stored
         landing clauses and the kill-step kit of an outer binding come from -/
      exact fin (Nat.le_of_not_lt hi) hpf hvf hk hbindings
  refine ⟨Reorg.single (DirectReorg.subtype rfl
      (hbindings.envSubtype (Env.frames_update Ω i out).symm) hval
      (Env.VariantsValid.of_hidden_si hval hhw''.2.2.1)), hsim,
    Env.toBC_update_of_toBC hl hto⟩

/-- `Env.SimInvariant.subtypeNamed` for a subtyping that keeps the unreserved loans: L7.2 by
    `RetargetedBindings.hiddenPinned2_res`, the outer-view conjunct of FKS v2 by
    `RetargetedBindings.outerView_of_residual` with the residual borrows' kill-steps of
    `RetargetedBindings.residualOuterKillStepsOn` on `{i}` (`reports/bc3-hcs-design-v17.md` R24.2,
    consumer (ii)): the outer-class kill-steps of the updated binding are `houtcls`. -/
theorem Env.SimInvariant.subtypeNamed_resOnG {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {i : Nat} {x : String} {old out : Value}
    (hget : Ω.bindings[i]? = some (.named x, old))
    (hsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet old out)
    (halOut : Value.AllValidLifetimes (Env.hctx Γ Ω) out)
    (hwfOut : Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ out)
    (hmutOut : out.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hsharedOut : out.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hto : out.toBC = old.toBC) (hinit : out.initLfts ⊆ old.initLfts)
    (hanch : Ω.curFrame.bindings.length ≤ i → old.AnchStep_m155I out)
    (hfks : Env.FrozenKillStepsV1 D Δ Γ (Ω.update i out))
    (horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out)) (hres : old.ResKept out)
    (hac : old.ACKept out) (hvk : old.ViewKept (Env.hctx Γ Ω) out)
    (houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω (Ω.update i out) {i})
    (fin : Ω.curFrame.bindings.length ≤ i → Env.SimInvariant.PreFlip D Δ Γ [] (Ω.update i out) →
      Env.VarPayloadsFrozen Γ (Ω.update i out) → Env.SimKitB D Δ Γ (Ω.update i out) →
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings →
      Env.SimInvariant D Δ Γ [] (Ω.update i out)) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC :=
  have hresB : BindingsResKept Ω.bindings (Ω.update i out).bindings := by
    rw [Env.bindings_update Ω i out hget]
    exact BindingsResKept.set hget hres
  have hvkB : BindingsViewKept (Env.hctx Γ Ω) Ω.bindings (Ω.update i out).bindings := by
    unfold BindingsViewKept
    rw [Env.bindings_update Ω i out hget]
    refine List.forall₂_iff_get.mpr ⟨by simp, fun j hj hj' => ?_⟩
    by_cases hji : j = i
    · subst hji
      simp only [List.get_eq_getElem, List.getElem_set_self]
      have hget' : Ω.bindings[j] = (.named x, old) := (List.getElem?_eq_some_iff.mp hget).2
      rw [hget']
      exact hvk
    · simp only [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hji)]
      exact Value.ViewKept.refl _ _
  have hview : ∀ y v', (BC.Binder.named y, v') ∈ (Ω.update i out).bindings →
      ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden := by
    intro y v' hv a ha hah
    have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
    rw [Env.bindings_update Ω i out hget] at hv
    rcases List.mem_or_eq_of_mem_set hv with hv | hv
    · have h := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, ha⟩
      rw [hhw.2.2.1 y v' hv] at h
      exact Finset.notMem_empty a h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj hv
      have h := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, hto ▸ ha⟩
      rw [hhw.2.2.1 x old (List.mem_of_getElem? hget)] at h
      exact Finset.notMem_empty a h
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hv2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h := hinv.frozenKillSteps2.real
    simpa only [Env.consAnonList_nil] using h.1
  have hcur := Env.curFrame_bindings_length_update Ω i out
  have hrest : ∀ j ∉ ({i} : Finset Nat), (Ω.update i out).bindings[j]? = Ω.bindings[j]? :=
    fun j hj => by
      rw [Env.bindings_update Ω i out hget]
      exact List.getElem?_set_ne fun h => hj (Finset.mem_singleton.mpr h.symm)
  hinv.subtypeNamed_ofG hget hsub halOut hwfOut hmutOut hsharedOut hto hinit hanch hfks horc
    (fun hb => hb.hiddenPinned2_res hinv hresB)
    (fun hb => hb.outerView_of_residual hD
      (fun p hp => UnfoldedClean.of_wellFormed hD (hwf.bindingsWf p hp))
      hinv.core.anonDroppable hv2 hcur (hb.residualOuterKillStepsOn {i} hinv hcur hrest houtcls)) hac
    (fun hb => hb.fksViewHidUnprot_of_sim_m221I hinv hresB hvkB hview (Env.upConstraints_update Ω i out))
    (fun hb => hb.curHiddenPinned2V_res hinv.toNoP3 hcur hresB hvkB hview) fin

/-- `Env.SimInvariant.subtypeNamed_resOnG` given `outer_prot_forms` of the update (`hdo`). -/
theorem Env.SimInvariant.subtypeNamed_resOnO {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {i : Nat} {x : String} {old out : Value}
    (hget : Ω.bindings[i]? = some (.named x, old))
    (hsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet old out)
    (halOut : Value.AllValidLifetimes (Env.hctx Γ Ω) out)
    (hwfOut : Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ out)
    (hmutOut : out.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hsharedOut : out.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hto : out.toBC = old.toBC) (hinit : out.initLfts ⊆ old.initLfts)
    (hanch : Ω.curFrame.bindings.length ≤ i → old.AnchStep_m155I out)
    (hfks : Env.FrozenKillStepsV1 D Δ Γ (Ω.update i out))
    (horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out)) (hres : old.ResKept out)
    (hac : old.ACKept out) (hvk : old.ViewKept (Env.hctx Γ Ω) out)
    (houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω (Ω.update i out) {i})
    (hdo : Env.OuterProtForms D Δ Γ (Ω.update i out))
    /- round m203A (plan K4): the two stored landing clauses of an outer binding's update;
       `Env.SimInvariant.lowerLive` passes them (round m227A: no default any more, the former
       default was the deleted row `Env.SimKitOpen.subtypeRetarget`) -/
    (hlpo : Ω.curFrame.bindings.length ≤ i →
        Env.LoansLandedOuter D Γ (Env.consAnonList [] (Ω.update i out)) ∧
        Env.PromiseLandedOuter D Γ (Env.consAnonList [] (Ω.update i out)))
    /- round m223A: the kill-step kit of an outer binding's update (formerly the row
       `Env.SimKitOpen.subtypeRetargetKS`); `Env.SimInvariant.lowerLive` passes it -/
    (hksf : Ω.curFrame.bindings.length ≤ i →
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings →
      Env.SimKitKS D Δ Γ [] (Ω.update i out))
    /- round m258B: `outer_unexposed` of an outer binding's update (formerly the builder default,
       the temporary row `outerUnexposed_m238I`, deleted round m268B); `Env.SimInvariant.lowerLive`
       passes it (`Env.MembersUnexposed_m210C.mbNone_m248B`) -/
    (houo : Ω.curFrame.bindings.length ≤ i →
      Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] (Ω.update i out)))
    /- round m354A: `outer_nf_syn` of an outer binding's update (no default) -/
    (hnfo : Ω.curFrame.bindings.length ≤ i →
      Env.OuterNFSyn_m349I Γ (Env.consAnonList [] (Ω.update i out)))
    /- round m367B: `outer_mb_syn` of an outer binding's update (no default) -/
    (hmbo : Ω.curFrame.bindings.length ≤ i →
      Env.OuterMbSyn_m353I Γ (Env.consAnonList [] (Ω.update i out))) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC :=
  have hresB : BindingsResKept Ω.bindings (Ω.update i out).bindings := by
    rw [Env.bindings_update Ω i out hget]
    exact BindingsResKept.set hget hres
  have hvkB : BindingsViewKept (Env.hctx Γ Ω) Ω.bindings (Ω.update i out).bindings := by
    unfold BindingsViewKept
    rw [Env.bindings_update Ω i out hget]
    refine List.forall₂_iff_get.mpr ⟨by simp, fun j hj hj' => ?_⟩
    by_cases hji : j = i
    · subst hji
      simp only [List.get_eq_getElem, List.getElem_set_self]
      have hget' : Ω.bindings[j] = (.named x, old) := (List.getElem?_eq_some_iff.mp hget).2
      rw [hget']
      exact hvk
    · simp only [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hji)]
      exact Value.ViewKept.refl _ _
  have hview : ∀ y v', (BC.Binder.named y, v') ∈ (Ω.update i out).bindings →
      ∀ a ∈ v'.toBC.lifetimes, a ∉ Ω.hidden := by
    intro y v' hv a ha hah
    have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
    rw [Env.bindings_update Ω i out hget] at hv
    rcases List.mem_or_eq_of_mem_set hv with hv | hv
    · have h := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, ha⟩
      rw [hhw.2.2.1 y v' hv] at h
      exact Finset.notMem_empty a h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj hv
      have h := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, hto ▸ ha⟩
      rw [hhw.2.2.1 x old (List.mem_of_getElem? hget)] at h
      exact Finset.notMem_empty a h
  hinv.subtypeNamed_resOnG hget hsub halOut hwfOut hmutOut hsharedOut hto hinit hanch hfks horc
    hres hac hvk houtcls
    fun hle hpf hvf hk hb => hpf.toSimOO_m98I hvf hk (hdo := hdo) (hlo := (hlpo hle).1)
      (hplo := (hlpo hle).2)
      (hks := hksf hle hb) (hou := houo hle) (hnf := hnfo hle) (hmb := hmbo hle)
      /- round m418B: `rb_hidden_eq` (as in `subtypeNamed_ofG`) -/
      (hrb := by
        rw [Env.consAnonList_nil]
        exact hinv.rbNil_m418B.update
          ((hinv.rbNil_m418B.lookup (i := i) (v := old) (by simp [Env.lookup, hget])).subtype hsub)
          fun a ha => by rwa [hb.hidden_eq] at ha)
      /- F‴ₕ: no row `Env.SimKitOpen.fksVA` (round m223A) -/
      (hfva := by
        simpa only [Env.consAnonList_nil] using hb.fksViewHidUnprot_of_sim_m221I hinv
          hresB hvkB hview (Env.upConstraints_update Ω i out))
      (hpin2V := by
        simpa only [Env.consAnonList_nil] using hb.curHiddenPinned2V_res hinv.toNoP3
          (Env.curFrame_bindings_length_update Ω i out) hresB hvkB hview)

/-- The clauses of `frozen_kill_steps` at the mutable borrows read at `π ++ S` (`S` possibly
    empty) of `Ω`. -/
def Env.FrozenKillStepsBelow (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (π : Path) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω (π ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath (π ++ S) ∧
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame (π ++ S) ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
    (¬ Ω.InsideFoldedHidingChain (π ++ S) α₀) →
    (α = none ∨ Ω.InsideFoldedNotHiding (π ++ S) α₀ → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p)

/-- **`frozen_kill_steps` across a write that keeps the BC view of the written node**: outside
    the written node the clauses are those of the source (an ancestor mutable borrow keeps the
    BC view of its content); at and below it they are given. -/
theorem Env.FrozenKillStepsV1.write_sameView {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hfks : Env.FrozenKillStepsV1 D Δ Γ Ω) {π : Path} {root old new out : Value}
    (hl : Ω.lookup π.pos = some root) (hold : Read root π.projs old)
    (hw : Write root π.projs new out) (hto : new.toBC = old.toBC)
    (hhid : (Ω.update π.pos out).hidden = Ω.hidden)
    (hW : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω)
    (ha : ∀ p, p ∈ (Ω.update π.pos out).anchors ↔ p ∈ Ω.anchors)
    (hin : Env.FrozenKillStepsBelow D Δ Γ (Ω.update π.pos out) π) :
    Env.FrozenKillStepsV1 D Δ Γ (Ω.update π.pos out) := by
  have hP : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω := Env.prot_congr_perm rfl ha
  have hch : ∀ a₀, ∀ η ∈ Env.chain Ω a₀, η ∈ Env.chain (Ω.update π.pos out) a₀ :=
    fun a₀ η hη => by
      rwa [Env.chain_congr_perm (fun x => by rw [hhid]) (fun p => (ha p).symm) a₀] at hη
  have hew : EnvWrite Ω π new (Ω.update π.pos out) := .base hl hw rfl
  have hout' : ∀ ρ : Path,
      ((Ω.update π.pos out).OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ) := by
    intro ρ
    unfold Env.OutsideCurFrame
    rw [Env.curFrame_bindings_length_update]
  rintro π_b ℓ a₀ a p₀ p w ⟨hx, hnv, hcond, hfold⟩
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    exact hin S ℓ a₀ a p₀ p w ⟨hx, hnv, hcond, hfold⟩
  have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
    fun e S h => hbelow ⟨e :: S, h⟩
  rw [hhid, hP] at hcond
  rw [hW]
  have hcond₀ : a₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ a₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset) :=
    hcond.imp_right fun h => ⟨(hout' _).mp h.1, h.2⟩
  have hnv₀ : ¬ Ω.VisiblePath π_b := fun h => hnv ((hew.visiblePath_iff _ hρ).mpr h)
  have hfold₀ : ¬ Ω.InsideFoldedHidingChain π_b a₀ :=
    fun hi => hfold (hi.transport (hch a₀)
      fun β h => (hew.insideFoldedHiding_iff _ hρ).mpr h)
  have hnh : a = none ∨ (Ω.update π.pos out).InsideFoldedNotHiding π_b a₀ →
      a = none ∨ Ω.InsideFoldedNotHiding π_b a₀ :=
    fun h => h.imp_right (hew.insideFoldedNotHiding_iff _ hρ).mp
  obtain ⟨pos_b, R⟩ := π_b
  cases hx with
  | base hlx hrx =>
      by_cases hpos : π.pos = pos_b
      · subst hpos
        rw [Env.lookup_update_self hl] at hlx
        cases hlx
        rcases hw.read_cases hrx with ⟨-, hr₀⟩ | ⟨S, hRS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
        · exact (hfks ⟨π.pos, R⟩ ℓ a₀ a p₀ p w ⟨.base hl hr₀, hnv₀, hcond₀, hfold₀⟩).imp
            (fun h hα => h (hnh hα)) id
        · exact absurd ⟨S, by subst hRS; rfl⟩ hbelow
        · cases S with
          | nil => exact absurd rfl hSne
          | cons e S =>
              obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
              have hread₀ : Read w₀ S old := by
                have h := hold
                rw [hS] at h
                obtain ⟨m, hm₁, hm₂⟩ := h.split
                have := hm₁.det hy
                subst this
                obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hm₂
                simp only [Value.childAt, Option.some.injEq] at hce
                subst hce
                exact hcs
              have hto₀ : w.toBC = w₀.toBC := hw₀.toBC_congr hread₀ hto
              obtain ⟨hn₀, hs₀⟩ :=
                hfks ⟨π.pos, R⟩ ℓ a₀ a p₀ p w₀ ⟨.base hl hy, hnv₀, hcond₀, hfold₀⟩
              refine ⟨fun ha => ?_, fun ha => ?_⟩
              · unfold HasType
                rw [hto₀]
                exact hn₀ (hnh ha)
              · unfold HasType
                rw [hto₀]
                exact hs₀ ha
      · rw [Env.lookup_update_ne hpos] at hlx
        exact (hfks ⟨pos_b, R⟩ ℓ a₀ a p₀ p w ⟨.base hlx hrx, hnv₀, hcond₀, hfold₀⟩).imp
          (fun h hα => h (hnh hα)) id

/-- **A view-preserving Reorg-Subtype at a node of a named binding keeps `sim_inv`.** The node
    `old`, read along a writable path `π` of a named binding, is replaced by an LLBCα subtype
    `new` with the same BC view, at least as well formed, and with no initial lifetime that the
    binding does not already have; `frozen_kill_steps` is given at and below `π`, and `π` is in
    the current frame (a reveal goes through a mutable place). Typical use:
    `old` is a folded ADT value and `new` the same value with its fields subtyped (policy P
    before an exposure). -/
theorem Env.SimInvariant.subtypeAt {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {π : Path} {x : String} {root old new out : Value}
    (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hwr : WriteRead root π.projs old) (hpa : root.PinAlong π.projs)
    (hw : Write root π.projs new out)
    (hsub : Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root π.projs) Ω.loanSet old new)
    (hkept : old.ForgetKept D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root π.projs) new)
    (hnv : Value.AllValidLifetimes (Env.hctx Γ Ω) new)
    (hto : new.toBC = old.toBC)
    (hnode : ∀ Α ad, old.WellFormed D Δ (Env.hctx Γ Ω) Α ad →
      new.WellFormed D Δ (Env.hctx Γ Ω) Α ad)
    (hinit : new.initLfts ⊆ root.initLfts)
    (hin : Env.FrozenKillStepsBelow D Δ Γ (Ω.update π.pos out) π)
    (hcur : π.pos < Ω.curFrame.bindings.length) (hres : old.ResKept new)
    (hac : old.ACKept new) (hvk : root.ViewKept (Env.hctx Γ Ω) out) :
    Reorg D Δ Γ Ω Γ (Ω.update π.pos out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update π.pos out) ∧
      (Ω.update π.pos out).toBC = Ω.toBC := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hmem₀ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hrwf : root.WellFormed D Δ (Env.hctx Γ Ω) ∅ := hwf.bindingsWf _ hmem₀
  have hrval : root.AllValidLifetimes (Env.hctx Γ Ω) :=
    Value.AllValidLifetimes.hctx_iff.mpr (Value.AllValidLifetimes.hctx_iff.mp (hwf.allLive _ hmem₀))
  have hrsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet root out :=
    hwr.subtype_write hD hnv hw hrwf (Env.loanSet_subset_of_mem_bindings hmem₀) hsub hkept
      (fun _ _ => by rw [hto]; exact .reflOld rfl) hrval
      (fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr
        ((BC.LftCtx.extend_nil_live Γ Ω.hidden η).mp (Env.hiddenLive_of_lookup hl Γ η hη)))
  have hread : EnvRead Ω ⟨π.pos, []⟩ root := .base hl (.base rfl rfl)
  obtain ⟨hmb, hsb⟩ := hrsub.linked (hwf.mutBorrowLinked_hctx_of_envRead hread)
    (hwf.sharedBorrowLinked_hctx_of_envRead hread)
  have hrto : out.toBC = root.toBC := hw.toBC_congr hwr.toRead hto
  have hrinit : out.initLfts ⊆ root.initLfts := fun a ha => by
    rcases Finset.mem_union.mp (hw.initLfts_subset_new ha) with h | h
    · exact h
    · exact hinit h
  have hwfOut : out.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
    Value.WellFormed.write_pinAlong hw hto hnode hrwf hwr.toRead hpa
  have hacOut : root.ACKept out := hw.acKept hwr.toRead hpa.bot_not_mem hac
  have hheq : (Ω.update π.pos out).hidden = Ω.hidden :=
    (RetargetedBindings.updateNamed hwf hget rfl hrsub (hrval.write hw hnv) hwfOut hmb
      hsb hacOut).hidden_eq
  have hW : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    id (Env.hctx_congr (fun a => by rw [hheq])
      (Env.anchors_update_iff hl (fun p => by rw [hrsub.anchorList_eq])))
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update π.pos out) :=
    (by simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered :
      Env.OuterRevealedCovered D Δ Γ Ω).envWrite_of_lt_hctx (.base hl hw rfl) hcur
      (fun a => by rw [hheq]) hW
  have houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω (Ω.update π.pos out)
      {π.pos} :=
    .of_curFrame (Env.curFrame_bindings_length_update Ω π.pos out)
      fun j hj => (Finset.mem_singleton.mp hj) ▸ hcur
  have hdo : Env.OuterProtForms D Δ Γ (Ω.update π.pos out) :=
    Env.OuterProtForms.of_outerSame (Ω' := Ω.update π.pos out)
      (by simpa only [Env.consAnonList_nil] using hinv.outerProtForms)
      (Env.curFrame_bindings_length_update Ω π.pos out)
      (fun j hj => by rw [Env.bindings_update Ω π.pos out hget, List.getElem?_set_ne (by omega)])
      (fun a => by rw [hheq]) (Env.anchors_update_iff hl (fun p => by rw [hrsub.anchorList_eq]))
  exact hinv.subtypeNamed_resOnO hget hrsub (hrval.write hw hnv) hwfOut hmb hsb hrto
    hrinit (fun h => absurd hcur (Nat.not_lt.mpr h)) (hinv.frozenKillSteps.1.write_sameView hl hwr.toRead hw hto hheq hW
      (Env.anchors_update_iff hl (fun p => by rw [hrsub.anchorList_eq])) hin) horc
    (hw.resKept_of fun r hr => by
      obtain rfl := Read.det hr hwr.toRead
      exact hres) hacOut hvk houtcls hdo (hlpo := fun h => absurd hcur (Nat.not_lt.mpr h))
    (houo := fun h => absurd hcur (Nat.not_lt.mpr h))
    (hnfo := fun h => absurd hcur (Nat.not_lt.mpr h))
    (hmbo := fun h => absurd hcur (Nat.not_lt.mpr h))
    (hksf := fun h => absurd hcur (Nat.not_lt.mpr h))

/-- **Reorg-Subtype inside a folded value keeps `sim_inv`** (policy P before Reorg-Unfold, the
    Eval-Match reveals and the exposure G1, `reports/bc3-r10w2-unfold.md` Checkpoint 3). The
    folded value at the writable pin path `π` of a named binding keeps its header (constructor,
    lifetime and type arguments, hidden lifetimes, anchor), hence its BC view, and its fields
    are replaced by an LLBCα subtype; the new value is at least as well formed and valid,
    `frozen_kill_steps` holds at and below `π`, and `π` is in the current frame. Composed with `Env.SimInvariant.pinDeadMutBorrow`
    (which accepts folded-field paths), this gives the order lower → pin → fit. -/
theorem Env.SimInvariant.subtypeInsideFolded {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {π : Path} {x : String} {root out : Value}
    {T : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Ty}
    {υs υs' : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hwr : WriteRead root π.projs (.adt T n false αs τs υs ηs ζ φ))
    (hpa : root.PinAlong π.projs)
    (hw : Write root π.projs (.adt T n false αs τs υs' ηs ζ φ) out)
    (hsub : Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root π.projs) Ω.loanSet
      (.adt T n false αs τs υs ηs ζ φ) (.adt T n false αs τs υs' ηs ζ φ))
    (hkept : (Value.adt T n false αs τs υs ηs ζ φ).ForgetKept D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root π.projs) (.adt T n false αs τs υs' ηs ζ φ))
    (hnv : Value.AllValidLifetimes (Env.hctx Γ Ω) (.adt T n false αs τs υs' ηs ζ φ))
    (hnode : ∀ Α ad,
      (Value.adt T n false αs τs υs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω) Α ad →
      (Value.adt T n false αs τs υs' ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω) Α ad)
    (hin : Env.FrozenKillStepsBelow D Δ Γ (Ω.update π.pos out) π)
    (hcur : π.pos < Ω.curFrame.bindings.length)
    (hres : (Value.adt T n false αs τs υs ηs ζ φ).ResKept (.adt T n false αs τs υs' ηs ζ φ))
    (hac : (Value.adt T n false αs τs υs ηs ζ φ).ACKept (.adt T n false αs τs υs' ηs ζ φ))
    (hvk : root.ViewKept (Env.hctx Γ Ω) out) :
    Reorg D Δ Γ Ω Γ (Ω.update π.pos out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update π.pos out) ∧
      (Ω.update π.pos out).toBC = Ω.toBC :=
  hinv.subtypeAt hget hwr hpa hw hsub hkept hnv
    (by
      cases αs with
      | none => simp only [Value.toBC]
      | some a => obtain ⟨a, θ₀⟩ := a; simp only [Value.toBC]) hnode
    (by simp [Value.initLfts]) hin hcur hres hac hvk

end BorrowCheck.LLBCA

end
