/-
  Checked environment refinement preserves the simulation invariant.
  See `doc/Proofs/llbca.typ`, § Environment refinement.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicAnchors
public import BorrowCheck.LLBCA.Proofs.CheckedRefinement
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RetargetAcyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViewsInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePreserve
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementPinned
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefineVarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.CyclicRevealed
public import BorrowCheck.LLBCA.Proofs.WfCtxP2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.KitCyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinePinned2
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.SimInvariantRes
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitOuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.SpineFixedLanding
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterMbSynWrite367B
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchPeel
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchCyclicRepr
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.MembersRefine258

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Refine.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω₂ : Env} (h : Refine D Δ Γ Ω Ω₁) (h' : Refine D Δ Γ Ω₁ Ω₂) :
    Refine D Δ Γ Ω Ω₂ := by
  induction h with
  | refl heq =>
      subst_vars
      exact h'
  | step hstep htail ih => exact .step hstep (ih h')

open BorrowCheck.BC (LftCtx)

/-- A root write is precisely the corresponding binding update. -/
theorem EnvWrite.root_eq {Ω Ω' : Env} {i : Nat} {v v' : Value}
    (hlook : Ω.lookup i = some v) (hwrite : EnvWrite Ω ⟨i, []⟩ v' Ω') :
    Ω' = Ω.update i v' :=
  hwrite.det (.base hlook (.base rfl rfl) rfl)

/-- A checked root replacement keeps the hidden list of the environment. -/
theorem CheckBinding.hidden_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {v v' : Value}
    (h : CheckBinding D Δ Γ Ω i v') (hlook : Ω.lookup i = some v) :
    (Ω.update i v').hidden = Ω.hidden := by
  obtain ⟨b, old, hget, -, -, -, -, -, -, hh, -, -⟩ := h
  have hlookOld : Ω.lookup i = some old := by
    simp only [Env.lookup, hget, Option.map_some]
  have heq : old = v := Option.some.inj (hlookOld.symm.trans hlook)
  subst old
  exact Env.hidden_update_eq hget hh

/-- Replacing a binding by a value with the same anchor pairs keeps the anchor pairs of the
    environment. -/
theorem Env.anchors_update_iff {Ω : Env} {i : Nat} {v v' : Value} (hlook : Ω.lookup i = some v)
    (h : ∀ p, p ∈ v'.anchorList ↔ p ∈ v.anchorList) :
    ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors := by
  have hsub : ∀ {Ω₀ : Env} {w : Value}, Ω₀.lookup i = some w →
      ∀ p ∈ w.anchorList, p ∈ Ω₀.anchors := by
    intro Ω₀ w hl p hp
    obtain ⟨⟨b, w'⟩, hget, hw⟩ := Option.map_eq_some_iff.mp hl
    change w' = w at hw
    subst hw
    rw [Env.anchors_eq_flatMap]
    exact List.mem_flatMap.mpr ⟨(b, w'), List.mem_of_getElem? hget, hp⟩
  have hperm := Env.anchors_update_perm (v' := v') hlook
  intro p
  constructor
  · intro hp
    rcases List.mem_append.mp (hperm.mem_iff.mp (List.mem_append_left _ hp)) with hp | hp
    · exact hp
    · exact hsub hlook p ((h p).mp hp)
  · intro hp
    rcases List.mem_append.mp (hperm.mem_iff.mpr (List.mem_append_left _ hp)) with hp | hp
    · exact hp
    · exact hsub (Env.lookup_update_self hlook) p ((h p).mpr hp)

/-- A checked root replacement with the anchor pairs of the replaced value keeps `Γ^Ω`. -/
theorem CheckBinding.hctx_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {v v' : Value}
    (h : CheckBinding D Δ Γ Ω i v') (hlook : Ω.lookup i = some v)
    (hanc : ∀ p, p ∈ v'.anchorList ↔ p ∈ v.anchorList) :
    Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω :=
  Env.hctx_congr (fun x => by rw [h.hidden_eq hlook]) (Env.anchors_update_iff hlook hanc)

/-- A cyclic representation whose target is well formed keeps the anchor pairs. -/
theorem CyclicRepr.anchorList_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α : BC.LftSet} {ad : Bool} {v v' : Value} (hD : D.WellFormed)
    (h : CyclicRepr D Δ Γ v v') (hwf : v'.WellFormed D Δ Γ' Α ad) :
    ∀ p, p ∈ v'.anchorList ↔ p ∈ v.anchorList := fun p =>
  ⟨h.anchorList_sup (Value.WellFormed.cons_hidden hD hwf) p,
    h.anchorList_sub (Value.WellFormed.cons_hidden hD hwf) p⟩

/-- A checked root replacement keeps `hidden_wf`. -/
theorem CheckBinding.hiddenWf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {v' : Value}
    (h : CheckBinding D Δ Γ Ω i v') (hhw : Env.HiddenWf Γ Ω) :
    Env.HiddenWf Γ (Ω.update i v') := by
  obtain ⟨b, old, hget, -, -, -, -, -, -, hh, hanc, hnamed, -⟩ := h
  exact (hhw.update hget (hh ▸ List.Perm.refl _) hanc hnamed).2

/-- A checked root replacement respects the frozen outer frames, whether the
    selected binding lies in the current frame or an outer frame. -/
theorem CheckBinding.outerFramesFrozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {v v' : Value}
    (h : CheckBinding D Δ Γ Ω i v') (hlook : Ω.lookup i = some v)
    (hf : Env.OuterFrozen Γ Ω) (hhctx : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω) :
    Env.OuterFrozen Γ (Ω.update i v') := by
  refine Env.OuterFramesFrozen.toOuterFrozen ?_ (Env.hctx_frozen_le_of_eq hhctx)
  by_cases hi : i < Ω.curFrame.bindings.length
  · exact hf.stored.update_of_lt hi
  · obtain ⟨b, w, hget, -, -, -, -, -, houter, -⟩ := h
    have hw : w = v := by
      have hl : Ω.lookup i = some w := by simp [Env.lookup, hget]
      exact Option.some.inj (hl.symm.trans hlook)
    subst hw
    exact hf.stored.update hlook (houter (Nat.le_of_not_lt hi))

/-- `outer_anchor` (stored form) across a checked root replacement (round m151D; round m154D: the
    per-root step `hroot` is supplied by the refinement): a current-frame binding leaves the outer
    frames alone; an outer one keeps its per-root form by `hroot`, against a set containing its
    BC view and initial lifetimes (the `outer_frozen` check of `CheckBinding`). -/
theorem CheckBinding.outerAnch_m151D {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {v v' : Value}
    (h : CheckBinding D Δ Γ Ω i v') (hlook : Ω.lookup i = some v)
    (hf : Env.OuterFrozen Γ Ω) (hA : Env.OuterAnchStoredP_m155I Γ Ω)
    (hhctx : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω)
    (hroot : Ω.curFrame.bindings.length ≤ i → ∀ G : Finset Lifetime, v.AnchStoredP_m155I G →
      v'.toBC.lifetimes ∪ v'.initLfts ⊆ G → v'.AnchStoredP_m155I G) :
    Env.OuterAnchStoredP_m155I Γ (Ω.update i v') := by
  refine Env.OuterAnchAtP_m160A.toStored ?_ (Env.hctx_frozen_le_of_eq hhctx)
  by_cases hi : i < Ω.curFrame.bindings.length
  · exact hA.stored.update_of_lt hi
  · obtain ⟨b, w, hget, -, -, -, -, -, houter, -⟩ := h
    have hw : w = v := by
      have hl : Ω.lookup i = some w := by simp [Env.lookup, hget]
      exact Option.some.inj (hl.symm.trans hlook)
    subst hw
    exact hA.stored.update hlook fun x hm _ hok =>
      hroot (Nat.le_of_not_lt hi) _ hok (houter (Nat.le_of_not_lt hi) (hf x w hm))

/-- A checked root replacement supplies local guards for every output binding, in
    `Env.hctx Γ Ω`; all outgoing pointers here are still checked against the source. -/
theorem CheckBinding.bindings {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {v' : Value}
    (h : CheckBinding D Δ Γ Ω i v')
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hanon : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω) :
    ∀ p ∈ (Ω.update i v').bindings,
      p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ false ∧
      p.2.AllValidLifetimes (Env.hctx Γ Ω) ∧
      p.2.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω ∧
      p.2.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω ∧
      (p.1 = .anon → Forgettable D Δ (Env.hctx Γ Ω) ∅ false p.2) := by
  obtain ⟨b, old, hget, hwf', hal, hmb, hsb, hforget, hfrozen, -⟩ := h
  intro p hp
  rw [Env.bindings_update Ω i v' hget] at hp
  rcases List.mem_or_eq_of_mem_set hp with hp | rfl
  · obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hp
    have hlook : Ω.lookup j = some p.2 := by
      simp only [Env.lookup, List.getElem?_eq_getElem hj, heq, Option.map_some]
    have hr : EnvRead Ω ⟨j, []⟩ p.2 := .base hlook (.base rfl rfl)
    exact ⟨hwf.bindingsWf p hp, hwf.allLive_read_hctx hr,
      hwf.mutBorrowLinked_of_envRead_hctx hr, hwf.sharedBorrowLinked_of_envRead_hctx hr,
      hanon hp⟩
  · exact ⟨hwf', hal, hmb, hsb, hforget⟩

/-- The self-referential invariants of a simulation invariant without held values. -/
private theorem Env.SimInvariant.selfref_nil {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Ω.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillStepsV1 D Δ Γ Ω := by
  simpa only [Env.consAnonList_nil] using
    (⟨hinv.hiddenPinned, hinv.pinnedLinks, hinv.frozenKillSteps.1⟩ :
      (Env.consAnonList [] Ω).HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ (Env.consAnonList [] Ω) ∧
        Env.FrozenKillStepsV1 D Δ Γ (Env.consAnonList [] Ω))

/-- `var_frozen` after a checked root replacement: the replacement's own payloads are frozen in
    the stored `Γ` (the last check of `CheckBinding`), and the other bindings are unchanged. -/
theorem CheckBinding.varFrozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {i : Nat} {v v' : Value} (h : CheckBinding D Δ Γ Ω i v')
    (hvf : Env.VarPayloadsFrozen Γ Ω) (hlook : Ω.lookup i = some v) :
    Env.VarPayloadsFrozen Γ (Ω.update i v') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hvar, -⟩ := h
  exact hvf.write (π := ⟨i, []⟩) (.base hlook (.base rfl rfl) rfl) (by simp) fun w hw => by
    obtain ⟨name, P, hr⟩ := Call.mem_payloads_read v' hw
    exact hvar hr

/-- FKS v2's outer-view conjunct after a one-binding update whose mutable borrows, outside the
    visible part of a named binding, come back to borrows of the old value with a kill-step
    transfer at their current lifetime (`Env.FrozenKillStepsHeld2.of_keptShape`, lemma 2). -/
theorem Env.FksOuter.update_of_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : Binder} {v v' : Value}
    (hget : Ω.bindings[i]? = some (b, v)) (hhid : v'.hidden = v.hidden)
    (hW : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω)
    (hvis : ∀ {P : PathElems}, v.VisibleAlong P → v'.VisibleAlong P)
    (hmb : ∀ {P : PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {c' : Value},
      Read v' P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p c') →
      (∀ x, b = .named x → ¬ v'.VisibleAlong P) →
      ∃ c, Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p c) ∧
        (HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ c τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ c' τ_p))
    (h : Env.FksOuter D Δ Γ Ω) : Env.FksOuter D Δ Γ (Ω.update i v') := by
  rintro π ℓ α₀ a τ_p_0 τ_p w' ⟨hr, hnv, hout, hα₀, hah, ha⟩
  have hH : (Ω.update i v').hidden = Ω.hidden := Env.hidden_update_eq hget hhid
  have hlook : Ω.lookup i = some v := by
    simp only [Env.lookup, hget, Option.map_some]
  have hlook' : (Ω.update i v').lookup i = some v' := Env.lookup_update_self hlook
  have hbind := Env.bindings_update Ω i v' hget
  have hi : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hget' : (Ω.update i v').bindings[i]? = some (b, v') := by
    rw [hbind]
    simp [hi]
  have hgetne : ∀ {k : Nat}, k ≠ i → (Ω.update i v').bindings[k]? = Ω.bindings[k]? := by
    intro k hk
    rw [hbind, List.getElem?_set_ne (Ne.symm hk)]
  have houtE : Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [Env.curFrame_bindings_length_update] at hout
  rw [hH] at hα₀ hah
  rw [hW]
  cases hr with
  | base hl hrd =>
      by_cases hpos : π.pos = i
      · rw [hpos, hlook'] at hl
        cases hl
        have hnvb : ∀ x, b = .named x → ¬ v'.VisibleAlong π.projs := by
          rintro x rfl hv
          exact hnv ⟨x, v', by rw [hpos]; exact hget', hv⟩
        obtain ⟨c, hc, ht⟩ := hmb hrd hnvb
        refine ht (h π ℓ α₀ a τ_p_0 τ_p c
          ⟨.base (by rw [hpos]; exact hlook) hc, ?_, houtE, hα₀, hah, ha⟩)
        rintro ⟨x, u, hu, hvu⟩
        rw [hpos, hget] at hu
        cases hu
        exact hnvb x rfl (hvis hvu)
      · rw [Env.lookup_update_ne (Ne.symm hpos)] at hl
        refine h π ℓ α₀ a τ_p_0 τ_p w' ⟨.base hl hrd, ?_, houtE, hα₀, hah, ha⟩
        rintro ⟨x, u, hu, hvu⟩
        exact hnv ⟨x, u, by rw [hgetne hpos]; exact hu, hvu⟩

/-- The common tail of the view refinements: the guards give the invariant of the updated
    environment before its kit's `outer_prot_forms`, once its well-formedness and its
    self-referential invariants are known. -/
private theorem CheckBinding.preFlip {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {v v' : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcheck : CheckBinding D Δ Γ Ω i v') (hlook : Ω.lookup i = some v)
    (hhctx : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω)
    (hwf' : Env.WellFormed D Δ Γ (Ω.update i v'))
    (hclosed' : Env.ClosedCycles (Ω.update i v'))
    (hacyc' : (Ω.update i v').BorrowDepAcyclic)
    (hsel : (Ω.update i v').HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ (Ω.update i v') ∧
      Env.FrozenKillStepsV1 D Δ Γ (Ω.update i v'))
    (horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i v'))
    (hac' : Env.AnchorsContained Γ (Ω.update i v'))
    (hanc : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hpin2 : Env.HiddenPinned2W Γ (Ω.update i v'))
    (hO : Env.FksOuter D Δ Γ Ω → Env.FksOuter D Δ Γ (Ω.update i v'))
    (hpfe : Value.PhiFoldExistsV v → Value.PhiFoldExistsV v')
    (hpmb : Value.PmbAnchorsHidden (Env.hctx Γ Ω) v → Value.PmbAnchorsHidden (Env.hctx Γ Ω) v')
    (hroot : Ω.curFrame.bindings.length ≤ i → ∀ G : Finset Lifetime, v.AnchStoredP_m155I G →
      v'.toBC.lifetimes ∪ v'.initLfts ⊆ G → v'.AnchStoredP_m155I G) :
    Env.SimInvariant.PreFlip D Δ Γ [] (Ω.update i v') ∧ Env.SimKitB D Δ Γ (Ω.update i v') := by
  have hk : Env.SimKitB D Δ Γ (Ω.update i v') := by
    obtain ⟨⟨b, old⟩, hget, hold⟩ := Option.map_eq_some_iff.mp hlook
    simp only at hold
    subst old
    exact Env.SimKitB.updateBinding hinv.kitB hget
      (fun a => by rw [hcheck.hidden_eq hlook]) hanc hpfe hpmb
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hctx : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω := id hhctx
  have hf := hcheck.outerFramesFrozen hlook
    (by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen) hhctx
  have hguards := hcheck.bindings hwf hinv.core.anonDroppable
  have hhid := hcheck.hidden_eq hlook
  have hwal : Env.WellFormedAndLive D Δ Γ (Ω.update i v') :=
    ⟨hwf', fun p hp => by
      rw [Value.AllValidLifetimes.hctx_iff, ← Value.AllValidLifetimes.hctx_iff, hctx]
      exact (hguards p hp).2.1⟩
  have hheld : Env.FrozenKillStepsHeld2 D Δ Γ 0 (Ω.update i v') := by
    have hsrc : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := by
      have h := hinv.frozenKillSteps2.real
      simpa only [Env.consAnonList_nil, List.length_nil] using h
    have hR := hpin2.real.revealLive (D := D) (Δ := Δ) hwal.consHidesNothing
    refine ⟨Env.FrozenKillStepsV2.of_v1 hsel.2.2 hR
      (hO (Env.frozenKillStepsHeld2_iff.mp hsrc).2), fun π_b _ _ _ _ _ _ _ _ _ hi => ?_⟩
    rcases hi with hi | ⟨-, ⟨_, hlt, -⟩⟩
    · exact absurd hi Env.not_insideFoldedNotHidingHeld_zero
    · exact absurd hlt (Nat.not_lt_zero _)
  refine ⟨?_, hk⟩
  refine ⟨⟨?_, ?_, hf, hcheck.outerAnch_m151D hlook
    (by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen)
    (by simpa only [Env.consAnonList_nil] using hinv.core.outerAnch) hhctx hroot⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, by simpa only [Env.consAnonList_nil] using horc,
    by simpa only [Env.consAnonList_nil] using hac',
    by simpa only [Env.consAnonList_nil] using hpin2,
    by
      have h : Env.AnchorsAcyclicW Ω := by
        simpa only [Env.consAnonList_nil] using hinv.anchorsAcyclic
      simpa only [Env.consAnonList_nil] using h.of_anchors_iff hanc,
    by simpa only [Env.consAnonList_nil, List.length_nil] using Env.FrozenKillSteps2W.ofReal hheld,
    by
      rw [Env.consAnonList_nil]
      obtain ⟨b, old, hget, -, -, -, -, -, -, -, -, -, -, hlft⟩ := hcheck
      refine (show Env.UpWf Γ Ω by simpa only [Env.consAnonList_nil] using hinv.upWf).congr
        (by simp) (fun _ h => hhid.symm ▸ h) (fun _ h => (hanc _).mp h) ?_
      intro x w hb β hβ
      rw [Env.bindings_update Ω i v' hget] at hb
      obtain ⟨j, hgetj⟩ := List.mem_iff_getElem?.mp hb
      by_cases hji : j = i
      · subst hji
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hgetj
        cases hgetj
        exact ⟨x, old, List.mem_of_getElem? hget, hlft hβ⟩
      · rw [List.getElem?_set_ne (Ne.symm hji)] at hgetj
        exact ⟨x, w, List.mem_of_getElem? hgetj, hβ⟩⟩
  rotate_left 5
  · simpa only [Env.consAnonList_nil] using hsel.1
  · simpa only [Env.consAnonList_nil] using hsel.2.1
  · simpa only [Env.consAnonList_nil, List.length_nil] using
      Env.frozenKillStepsHeld_zero.mpr hsel.2.2
  · simpa only [Env.consAnonList_nil] using hwal
  · change Env.AnonDroppable D Δ (Env.hctx Γ (Ω.update i v')) _
    rw [hctx]
    intro b w hp hAnon
    exact (hguards (b, w) hp).2.2.2.2 hAnon
  · rw [Env.consAnonList_nil]
    exact hclosed'
  · rw [Env.consAnonList_nil]
    exact hacyc'
  · simpa only [Env.consAnonList_nil] using hcheck.hiddenWf hhw

/-- Round m418B: reads pull back across a cyclic representation. -/
theorem CyclicRepr.read_back_m418B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (P : PathElems) {v w r : Value}, CyclicRepr D Δ Γ v w → Read w P r →
      ∃ s, Read v P s ∧ CyclicRepr D Δ Γ s r
  | [], v, _, _, h, hr => ⟨v, .base rfl rfl, (Read.det (.base rfl rfl) hr) ▸ h⟩
  | e :: P, _, _, _, h, hr => by
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      have hc := h.childAt e
      rw [hc'] at hc
      obtain ⟨c, hcv, hcd⟩ := Option.Rel.some_right_tu hc
      obtain ⟨s, hs, hrel⟩ := CyclicRepr.read_back_m418B P hcd hr'
      exact ⟨s, Read.cons_iff.mpr ⟨c, hcv, hs⟩, hrel⟩

/-- Round m418B: **a cyclic representation keeps the value-level form of `rb_hidden_eq`** (every
    reserved borrow of the target is one of the source with the same initial lifetimes). -/
theorem Value.RbEqOn.cyclicRepr_m418B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {H : List Lifetime} {v w : Value} (hv : v.RbEqOn H) (h : CyclicRepr D Δ Γ v w) :
    w.RbEqOn H := by
  refine hv.back fun P res ℓ a₀ α τ_p τs b₀ β g f hr => ?_
  obtain ⟨s, hs, hrel⟩ := CyclicRepr.read_back_m418B P h hr
  obtain ⟨ts₀, rfl, -⟩ := hrel.invert_back
  exact ⟨P, res, ℓ, α, τ_p, ts₀, β, g, f, hs⟩

/-- `CheckBinding.preFlip` with `outer_prot_forms` carried from the source (`hP`), and the landing
    and promise kits of the target (`hkits`, round m17). -/
private theorem CheckBinding.simInvariant {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {v' : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : Env.SimInvariant.PreFlip D Δ Γ [] (Ω.update i v') ∧ Env.SimKitB D Δ Γ (Ω.update i v'))
    (hvf' : Env.VarPayloadsFrozen Γ (Ω.update i v'))
    (hP : Env.OuterProtForms D Δ Γ Ω → Env.OuterProtForms D Δ Γ (Ω.update i v'))
    (hkits : Env.LoansLandedOuter D Γ (Env.consAnonList [] (Ω.update i v')) ∧
      Env.PromiseLandedOuter D Γ (Env.consAnonList [] (Ω.update i v')))
    (hks : Env.SimKitKS D Δ Γ [] (Ω.update i v'))
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i v'))
    (hou : Env.MembersUnexposed_m210C D Γ (Ω.update i v'))
    (hnf : Env.OuterNFSyn_m349I Γ (Ω.update i v'))
    (hmb : Env.OuterMbSyn_m353I Γ (Ω.update i v'))
    (hrb : Env.RbHiddenEq (Ω.update i v'))
    (hpin2V : Env.CurHiddenPinned2V Γ (Ω.update i v')) :
    Env.SimInvariant D Δ Γ [] (Ω.update i v') :=
  h.1.toSimBO_m90I hvf' h.2 ⟨h.2.pmbAnchorsHidden, h.2.phiFoldExists,
      hP (by simpa only [Env.consAnonList_nil] using hinv.outerProtForms)⟩
    (Env.HeldHiddenWf.nil _) hkits.1 hkits.2 (hks := hks)
    (hfva := by simpa only [Env.consAnonList_nil] using hfva)
    (hou := by rw [Env.consAnonList_nil]; exact hou)
    (hnf := by rw [Env.consAnonList_nil]; exact hnf)
    (hmb := by rw [Env.consAnonList_nil]; exact hmb)
    (hrb := by rw [Env.consAnonList_nil]; exact hrb)
    (hpin2V := by rw [Env.consAnonList_nil]; exact hpin2V)

/-- Every checked ordinary root subtype preserves the complete invariant and
    counted acyclicity. It rewrites a binding of the current frame, anonymous ones included. The
    residual kill-steps come from `RetargetedBindings.residualKillStepsOn` with `S = {i}`. -/
theorem DirectRefine.physical_preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v)
    (hsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet v v') (hk : v.ResKept v')
    (hac : v.ACKept v') (hcheck : CheckBinding D Δ Γ Ω i v')
    (hwrite : EnvWrite Ω ⟨i, []⟩ v' Ω') (hcur : i < Ω.curFrame.bindings.length)
    (hff : v.FoldFieldsKept v') (hvk : v.ViewKept (Env.hctx Γ Ω) v') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hf : Env.RetargetOut_m166A Ω (Ω.update i v') :=
    .of_outFrames fun p hp => by rwa [Env.outFrames_bindings_update_of_lt Ω _ _ hcur] at hp
  have hhid := hcheck.hidden_eq hlook
  have hhw' := hcheck.hiddenWf hhw
  obtain ⟨b, old, hget, hwf', hal, hmb, hsb, hforget, hfrozen, -, -, -, -, hlft⟩ := hcheck
  have hlookOld : Ω.lookup i = some old := by
    simp only [Env.lookup, hget, Option.map_some]
  have heq : old = v := Option.some.inj (hlookOld.symm.trans hlook)
  subst old
  have hbindings :=
    RetargetedBindings.updateAt hwf hget hforget hsub hal hwf' hmb hsb hac
  have hΩ := hwrite.root_eq hlook
  subst Ω'
  have hW : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω :=
    id (Env.hctx_congr (fun a => by rw [hhid])
      (fun p => by rw [hbindings.anchors_eq]))
  obtain ⟨hrest, hder⟩ := Env.update_residualOn hget hff hk
  /- `outer_prot_forms`, the kill-step kit and the stored landing clauses: the update is in the
     current frame, the outer bindings are unchanged (no row `Env.SimKitOpen.subtypeRetarget` /
     `subtypeRetargetKS`, round m197A) -/
  have hout : ∀ j, Ω.curFrame.bindings.length ≤ j → (Ω.update i v').bindings[j]? = Ω.bindings[j]? :=
    fun j hj => hrest j fun hm => by
      rw [Finset.mem_singleton.mp hm] at hj
      omega
  have hdo : Env.OuterProtForms D Δ Γ (Ω.update i v') :=
    Env.OuterProtForms.of_outerSame (by simpa only [Env.consAnonList_nil] using hinv.outerProtForms)
      (Env.curFrame_bindings_length_update Ω i v') hout
      (fun a => by rw [hhid]) (fun p => by rw [hbindings.anchors_eq])
  have hland := hinv.outerSame_m197A (Env.curFrame_bindings_length_update Ω i v') hout
    (fun a => by rw [hhid]) (fun p => by rw [hbindings.anchors_eq])
  have hup' : Env.UpWf Γ (Ω.update i v') := by
    refine (show Env.UpWf Γ Ω by simpa only [Env.consAnonList_nil] using hinv.upWf).congr
      (by simp) (fun _ h => hhid.symm ▸ h) (fun _ h => hbindings.anchors_eq ▸ h) ?_
    intro x w hb β hβ
    rw [Env.bindings_update Ω i v' hget] at hb
    obtain ⟨j, hgetj⟩ := List.mem_iff_getElem?.mp hb
    by_cases hji : j = i
    · subst hji
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hgetj
      cases hgetj
      exact ⟨x, v, List.mem_of_getElem? hget, hlft hβ⟩
    · rw [List.getElem?_set_ne (Ne.symm hji)] at hgetj
      exact ⟨x, w, List.mem_of_getElem? hgetj, hβ⟩
  exact hbindings.simInvariant_of_sim_hiddenEq_resOnO hwf.declsWf hinv (fun a => by rw [hhid]) hhw'
    hf (Env.curFrame_bindings_length_update Ω i v')
    ((by simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered :
      Env.OuterRevealedCovered D Δ Γ Ω).envWrite_of_lt_hctx hwrite hcur
      (fun a => by rw [hhid]) hW)
    (BindingsResKept.update hget hk) (BindingsViewKept.update hget hvk) {i} hrest hder
    (.of_curFrame (Env.curFrame_bindings_length_update Ω i v')
      fun j hj => (Finset.mem_singleton.mp hj) ▸ hcur) hdo hup'
    (hp3f := fun _ => hland.1) (hplf := fun _ => hland.2)
    (hksf := fun _ => Env.SimKitKS.of_outerSame hinv (Env.curFrame_bindings_length_update Ω i v')
      hout (fun a => by rw [hhid]) (fun p => by rw [hbindings.anchors_eq]))
    /- round m248B: `outer_unexposed` (a current-frame binding) -/
    (houf := fun _ => hinv.outerUnexposed_outerSame_m248B
      (Env.curFrame_bindings_length_update Ω i v') hout (fun p => by rw [hbindings.anchors_eq]))
    /- round m354A: `outer_nf_syn` (outer bindings kept) -/
    (hnff := fun _ => hinv.outerNFSyn_outerSame_m354A (Env.curFrame_bindings_length_update Ω i v')
      hout (fun a => by rw [hhid]) (fun p => by rw [hbindings.anchors_eq]))
    (hmbf := fun _ => hinv.outerMbSyn_outerSame_m367B (Env.curFrame_bindings_length_update Ω i v')
      hout (fun a => by rw [hhid]) (fun p => by rw [hbindings.anchors_eq]))

/-- Lift a value-level initial refinement through its actual root write. -/
theorem EnvWrite.initialViews {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {i : Nat} {v w : Value}
    (hwrite : EnvWrite Ω ⟨i, []⟩ w Ω') (hlook : Ω.lookup i = some v)
    (hrel : InitialViews D Δ Γ v w) : Env.InitialViews D Δ Γ Ω Ω' := by
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have heq := hwrite.root_eq hlook
  subst Ω'
  exact Env.InitialViews.update hget hrel

/-- Every initial-view generator preserves counted acyclicity. Its local
    checks are needed for typing/linkage preservation, but not for this exact
    runtime-graph transport. -/
theorem DirectRefine.initial_acyclic
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value} {Pi : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Ty}
    {α : Option Lifetime}
    (hacyc : Ω.BorrowDepAcyclic) (hlook : Ω.lookup i = some v)
    (hread : Read v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (hwrite : Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ) v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') : Ω'.BorrowDepAcyclic :=
  (hroot.initialViews hlook (InitialViews.of_write hread hsub hwrite)).borrowDepAcyclic hacyc

theorem Value.not_isContentContainer_of_visibleChildAt {v c : Value} {e : PathElem}
    (h : v.visibleChildAt e = some c) : ¬ v.IsContentContainer := by
  intro hct
  cases v with
  | pinnedMutBorrow => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.visibleChildAt] at h
  | cyclicMutBorrow => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.visibleChildAt] at h
  | activatedResLoan => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.visibleChildAt] at h
  | activatedResBorrow => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.visibleChildAt] at h
  | adt T n cons =>
      cases cons with
      | false => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.visibleChildAt] at h
      | true => simp [Value.IsContentContainer] at hct
  | _ => simp [Value.IsContentContainer] at hct

/-- No node along a current-view spine is a typed container: the spine is visible. -/
theorem CurrentViewSpine.not_isContentContainer {Γ : LftCtx} {v w : Value} {Pi : PathElems}
    (h : CurrentViewSpine Γ v Pi w) (hw : ¬ w.IsContentContainer) {Q : PathElems} {y : Value}
    (hQ : Q <+: Pi) (hy : Read v Q y) : ¬ y.IsContentContainer := by
  obtain ⟨S, rfl⟩ := hQ
  obtain ⟨x, hx, hxs⟩ := CurrentViewSpine.split h
  have hxy : x = y := Read.det hx hy
  subst hxy
  cases S with
  | nil =>
      have hxw : x = w := hxs
      subst hxw
      exact hw
  | cons e S =>
      obtain ⟨c, hc, -⟩ := CurrentViewSpine.cons_child hxs
      exact Value.not_isContentContainer_of_visibleChildAt hc

/-- `Env.OuterRevealedCovered.cyclicRepr`, with the source binding well-formed in any context
    (only its weak well-formedness is read). -/
private theorem Env.OuterRevealedCovered.cyclicRepr_anyCtx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γw : BC.LftCtx}
    {Ω : Env} {i : Nat} {v v' : Value} (h : Env.OuterRevealedCovered D Δ Γ Ω)
    (hD : D.WellFormed) (hl : Ω.lookup i = some v)
    (hwf : ∃ Α a, v.WellFormed D Δ Γw Α a)
    (hwf' : ∃ Α a, v'.WellFormed D Δ (Env.hctx Γ Ω) Α a)
    (hanc : v'.AnchorsHidden)
    (hrel : LLBCA.CyclicRepr D Δ (Env.hctx Γ Ω) v v')
    (hob : LLBCA.CyclicRepr.OrdinaryBases D Δ (Env.hctx Γ Ω) v v')
    (hhid : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (hW : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω) :
    Env.OuterRevealedCovered D Δ Γ (Ω.update i v') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct' hyc' hu' hfree' hmb' ⟨a, ha, hfz, hh⟩
  have hh₀ : a ∉ Ω.hidden := fun h' => hh ((hhid a).mpr h')
  simp only [hW]
  rcases Env.mem_outFrames_bindings_update Ω i v' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · exact h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct' hyc' hu' hfree' hmb' ⟨a, ha, hfz, hh₀⟩
  have hw₀ : w₀ = v := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = v' := hr'
  subst r'
  obtain ⟨Αv, av, hwv⟩ := hwf
  obtain ⟨Αv', av', hwv'⟩ := hwf'
  have hchild' : ∀ {p p' : Value} {e : PathElem} {q : Value},
      LLBCA.CyclicRepr D Δ (Env.hctx Γ Ω) p p' → p.childAt e = some q →
      ∃ q', p'.childAt e = some q' ∧ LLBCA.CyclicRepr D Δ (Env.hctx Γ Ω) q q' := by
    intro p p' e q hpp hq
    have hr := hpp.childAt e
    rw [hq] at hr
    cases hd : p'.childAt e with
    | none =>
        rw [hd] at hr
        cases hr
    | some d =>
        rw [hd] at hr
        cases hr with
        | some hrel => exact ⟨d, rfl, hrel⟩
  have hP' : Read v' (Q₀ ++ e :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c', hyc', hu'⟩)
  obtain ⟨u, hu, huu⟩ := hrel.read_back hP'
  have hfree : v.ForgetFreeAlong (Q₀ ++ e :: R) :=
    Value.rel_forgetFreeAlong_back (Rel := LLBCA.CyclicRepr D Δ (Env.hctx Γ Ω)) hchild'
      (fun hpp hf => hpp.forgetSourceAt_none hf) hrel hfree'
  have hmbu := huu.not_mutBorrow hmb'
  have hau : a ∈ u.hardInitLfts := by
    rw [← huu.hardInitLfts_eq]
    exact ha
  -- the source container: `y` itself, or the outermost folded value the target exposes
  obtain ⟨Z₀, ez, Rz, z, hPZ, hZvis, hz, hzct⟩ : ∃ Z₀ ez Rz z,
      Q₀ ++ e :: R = Z₀ ++ ez :: Rz ∧ v.VisibleAlong Z₀ ∧ Read v Z₀ z ∧
        z.IsContentContainer := by
    rcases LLBCA.CyclicRepr.visibleAlong_back_outer hrel
        (hwv.variants_reads_lt_length hD) hvis with hv |
      ⟨S₁, k, S₂, z, rfl, hv₁, hz, hzct⟩
    · obtain ⟨y, hy, hyy⟩ := hrel.read_back hy'
      exact ⟨Q₀, e, R, y, rfl, hv, hy, hyy.isContentContainer_back hct'⟩
    · exact ⟨S₁, .field k, S₂ ++ e :: R, z, by simp, hv₁, hz, hzct⟩
  rw [hPZ] at hu hfree
  obtain ⟨z₁, hz₁, hzu⟩ := hu.split
  have hzz : z₁ = z := Read.det hz₁ hz
  subst z₁
  obtain ⟨cz, hzc, hcz⟩ := Read.cons_iff.mp hzu
  obtain ⟨R₁, R₂, w, hRz, hw, Α, inside, hf⟩ :=
    h x v Z₀ ez Rz z cz u hmem₀ hZvis hz hzct hzc hcz hfree hmbu ⟨a, hau, hfz, hh₀⟩
  -- the source cover, lowered to the target
  have hW : Read v (Z₀ ++ ez :: R₁) w := hz.append (Read.cons_iff.mpr ⟨cz, hzc, hw⟩)
  obtain ⟨w', hw', hww⟩ := hrel.read hW
  have hf' : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α inside w'.toBC :=
    BC.Forgettable.of_subtypeRecCS
      (hww.toBC_subtype (hob.subread hW hw') ((hwv.read_at hW hD).weak hD)) hf
  have hfull : Q₀ ++ e :: R = (Z₀ ++ ez :: R₁) ++ R₂ := by
    rw [hPZ, hRz]
    simp
  have hbelow : ∀ R₁', Z₀ ++ ez :: R₁ = Q₀ ++ e :: R₁' →
      ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧
        ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α inside w.toBC := by
    intro R₁' hW'
    rw [hW'] at hfull hw'
    have hR : R = R₁' ++ R₂ := by simpa using hfull
    obtain ⟨y₂, hy₂, hy₂w⟩ := hw'.split
    obtain rfl : y₂ = y' := Read.det hy₂ hy'
    obtain ⟨c₂, hc₂, hcw⟩ := Read.cons_iff.mp hy₂w
    obtain rfl : c₂ = c' := Option.some.inj (hc₂.symm.trans hyc')
    exact ⟨R₁', R₂, w', hR, hcw, Α, inside, hf'⟩
  rcases List.prefix_or_prefix_of_prefix (l₂ := Q₀ ++ [e]) (l₃ := Q₀ ++ e :: R)
      ⟨R₂, hfull.symm⟩
      ⟨R, by simp⟩ with hle | hle
  · rcases List.prefix_concat_iff.mp hle with heq | ⟨Dp, hQ⟩
    · exact hbelow [] (by simpa using heq)
    -- the cover lies at or above `y'`: its forgettability descends to the content of `y'`
    rw [← hQ] at hvis hy'
    have hvisw : w'.VisibleAlong Dp := Value.visibleAlong_append_read hvis hw'
    obtain ⟨y₂, hy₂, hwy⟩ := hy'.split
    obtain rfl : y₂ = w' := Read.det hy₂ hw'
    obtain ⟨Α₁, inside₁, hf₁⟩ := Value.toBC_forgettable_visibleAlong hD
      ⟨_, _, hwv'.read_at hw' hD⟩ hvisw hwy hf'
    have hancy : y'.AnchorsHidden := hanc.read_visible hvis hy'
    obtain ⟨Α₂, inside₂, hf₂⟩ :=
      hct'.forgettable_child hD (hwv'.read_at hy' hD) hancy hyc' hf₁
    exact ⟨[], R, c', by simp, .base rfl rfl, Α₂, inside₂, hf₂⟩
  · obtain ⟨R₁', hR₁'⟩ := hle
    exact hbelow R₁' (by rw [← hR₁']; simp)

/-- The checked view refinements keep `outer_revealed_covered` (`reports/bc3-assess-outer-bot.md`
    §3; they rewrite a binding, possibly of an outer frame). An initial-view refinement swaps a
    shared borrow for one with the same BC view (`Env.OuterRevealedCovered.swap_hctx`); a current-view
    refinement rewrites a shared borrow along a visible spine, off the typed containers
    (`Env.OuterRevealedCovered.write_offContainers`); a cyclic representation relates the binding
    node by node and lowers the covers (`Env.OuterRevealedCovered.cyclicRepr`). -/
theorem Env.OuterRevealedCovered.checkedView {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {i : Nat} {v v' : Value} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v) (hcheck : CheckBinding D Δ Γ Ω i v')
    (hW : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω)
    (hrel : (∃ (Pi : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ₀ τ'₀ τ : BC.Ty)
        (α : Option Lifetime), Read v Pi (.shrBorrow ℓ α₀ τ₀ α τ) ∧
        BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ'₀ τ₀ ∧
        Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ) v') ∨
      (∃ (Pi : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ₀ τ τ' : BC.Ty)
        (α : Option Lifetime), CurrentViewSpine Γ v Pi (.shrBorrow ℓ α₀ τ₀ α τ) ∧
        BC.SharedSubtype D Δ.toBC Γ τ' τ ∧ Write v Pi (.shrBorrow ℓ α₀ τ₀ α τ') v') ∨
      (LLBCA.CyclicRepr D Δ (Env.hctx Γ Ω) v v' ∧
        LLBCA.CyclicPairs D Δ (Env.hctx Γ Ω) v' ∧
        LLBCA.CyclicRepr.OrdinaryBases D Δ (Env.hctx Γ Ω) v v' ∧
        v'.initLfts ⊆ v.initLfts)) :
    Env.OuterRevealedCovered D Δ Γ (Ω.update i v') := by
  have horc : Env.OuterRevealedCovered D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered
  have hhid : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden := fun a => by
    rw [hcheck.hidden_eq hlook]
  rcases hrel with ⟨Pi, ℓ, α₀, τ₀, τ'₀, τ, α, hread, -, hwrite⟩ |
    ⟨Pi, ℓ, α₀, τ₀, τ, τ', α, hspine, -, hwrite⟩ | hcyc
  · exact horc.swap_hctx hlook hread hwrite
      (.inr ⟨by simp [Value.IsContentContainer], fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩)
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (fun e _ => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by simp [Value.hardInitLfts]) (by simp [Value.toBC]) hhid hW
  · exact horc.write_offContainers_hctx hlook hspine.read_target hwrite
      (fun Q y hQ hy => hspine.not_isContentContainer (by simp [Value.IsContentContainer]) hQ hy)
      ⟨by simp [Value.IsContentContainer], fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hhid hW
  · obtain ⟨hrel, -, hob, -⟩ := hcyc
    have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
    obtain ⟨⟨b, old⟩, hget, hold⟩ := Option.map_eq_some_iff.mp hlook
    simp only at hold
    subst old
    obtain ⟨b', old', hget', hwf', -, -, -, -, -, -, hanc, -⟩ := hcheck
    obtain rfl : old' = v := by
      rw [hget] at hget'
      cases hget'
      rfl
    exact horc.cyclicRepr_anyCtx hwf.declsWf hlook
      ⟨_, _, hwf.bindingsWf _ (List.mem_of_getElem? hget)⟩ ⟨_, _, hwf'⟩ hanc hrel hob hhid hW

/-- Every checked initial-view refinement preserves the complete simulation
    invariant and counted acyclicity, including opaque and outer-frame writes. -/
theorem DirectRefine.initial_preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value} {Pi : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Ty}
    {α : Option Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v)
    (hread : Read v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hsub : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ'₀ τ₀)
    (hwrite : Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ) v')
    (hcheck : CheckBinding D Δ Γ Ω i v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have henv := hroot.initialViews hlook (InitialViews.of_write hread hsub hwrite)
  have hΩ := hroot.root_eq hlook
  subst Ω'
  have hguards := hcheck.bindings hwf hinv.core.anonDroppable
  have hhid := hcheck.hidden_eq hlook
  obtain ⟨⟨b, old⟩, hget, hold⟩ := Option.map_eq_some_iff.mp hlook
  simp only at hold
  subst old
  have hancV : ∀ p, p ∈ v'.anchorList ↔ p ∈ v.anchorList := fun p =>
    (hwrite.anchorList_perm fun r hr => by rw [Read.det hr hread]; exact .refl _).mem_iff
  have hhctx := hcheck.hctx_eq hlook hancV
  have hctx := id hhctx
  have henvW := Env.InitialViews.update hget
    (InitialViews.of_write hread hsub hwrite)
  have hwf' := henvW.wellFormed hwf.toWellFormed hctx
    (fun p hp => (hguards p hp).1)
    (fun p hp => (hguards p hp).2.2.1)
    (fun p hp => (hguards p hp).2.2.2.1)
  have hrelI := InitialViews.of_write hread hsub hwrite
  have hO : Env.FksOuter D Δ Γ Ω → Env.FksOuter D Δ Γ (Ω.update i v') :=
    Env.FksOuter.update_of_back hget (LLBCA.InitialViews.hidden_eq hrelI) hctx
      (fun hv => hrelI.visibleAlong hv) (fun hr _ => by
        obtain ⟨r, hr₀, hrr⟩ := hrelI.read_back hr
        obtain ⟨c, rfl, hcc⟩ := hrr.mutBorrow_back
        refine ⟨c, hr₀, fun ht => ?_⟩
        unfold HasType at ht ⊢
        rw [hcc.toBC_eq]
        exact ht)
  have hP : Env.OuterProtForms D Δ Γ Ω → Env.OuterProtForms D Δ Γ (Ω.update i v') := fun h =>
    h.update_of_backF hget (LLBCA.InitialViews.hidden_eq hrelI) (Env.anchors_update_iff hlook hancV)
      fun P _ _ _ _ _ hr _ => by
        obtain ⟨r, hr₀, hrr⟩ := hrelI.read_back hr
        obtain ⟨c, rfl, hcc⟩ := hrr.mutBorrow_back
        refine .inr ⟨P, c, hr₀, fun _ _ hv => hrelI.visibleAlong hv, fun _ hin => ?_, fun ht => ?_⟩
        · obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hQ, hrf, hη⟩ := hin
          obtain ⟨s, hs, hss⟩ := hrelI.read hrf
          obtain ⟨ds, rfl, -⟩ := hss.adt_fwd
          exact ⟨Q_f, e, S, T, n, αs, τs, ds, ηs, ζ, φ, hQ, hs, hη⟩
        · unfold HasType at ht ⊢
          rw [hcc.toBC_eq]
          exact ht
  have hlf : ∀ e, (Value.shrBorrow ℓ α₀ τ'₀ α τ).childAt e = none := fun e => by cases e <;> rfl
  have hpre := CheckBinding.preFlip hinv hcheck hlook hhctx hwf' (henv.closedCycles hclosed)
    (henv.borrowDepAcyclic hinv.borrowDepAcyclic)
    (Env.selfrefInvariants_initialViews hget hrelI hctx
      (Env.anchors_update_iff hlook hancV)
      hinv.selfref_nil)
    (Env.OuterRevealedCovered.checkedView hinv hlook hcheck hctx (.inl ⟨Pi, ℓ, α₀, τ₀, τ'₀, τ, α,
      hread, hsub, hwrite⟩))
    (Env.AnchorsContained.update (show Env.AnchorsContained Γ Ω from hinv.anchorsContained) hlook (fun a => by rw [hhid])
      (fun p hp => (hwrite.anchorList_perm fun r hr => by
        rw [Read.det hr hread]; exact .refl _).mem_iff.mpr hp)
      (hwrite.anchorsContained hread trivial (fun _ _ => trivial)))
    (Env.anchors_update_iff hlook hancV)
    ((show Env.HiddenPinned2W Γ Ω by simpa only [Env.consAnonList_nil] using
      hinv.hiddenPinned2).update_of_back hlook hhid (Env.anchors_update_iff hlook hancV)
      (fun _ _ _ _ _ _ _ _ hr' hp => Write.pinnableMB_back hwrite hread (fun e => by cases e <;> rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ hb => hb) hr' hp)) hO
    (fun h => h.write hwrite (.of_leaf hlf fun _ _ _ _ _ _ _ _ h => by cases h))
    (fun h => h.write hwrite hread (.of_leafNode hlf fun _ _ _ _ _ _ _ h => by cases h)
      fun _ _ => by simp [Value.AnchorsDead])
    (fun _ _ hA _ => hA.shrBorrowWrite_m160A hread hwrite)
  obtain ⟨hks, hfva⟩ := Env.SimKitKS.update_of_backL_fva_m22 hinv hget (fun a => by rw [hhid])
      (Env.anchors_update_iff hlook hancV) fun P _ _ _ _ _ _ hr _ => by
        obtain ⟨r, hr₀, hrr⟩ := hrelI.read_back hr
        obtain ⟨c, rfl, hcc⟩ := hrr.mutBorrow_back
        refine .inr ⟨c, hr₀, fun _ _ hv => hrelI.visibleAlong hv, fun _ _ hin => ?_, fun _ ht => ?_⟩
        · obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hQ, hrf, hη⟩ := hin
          obtain ⟨s, hs, hss⟩ := hrelI.read hrf
          obtain ⟨ds, rfl, -⟩ := hss.adt_fwd
          exact ⟨Q_f, e, S, T, n, αs, τs, ds, ηs, ζ, φ, hQ, hs, hη⟩
        · unfold HasType at ht ⊢
          rw [hcc.toBC_eq]
          exact ht
  exact CheckBinding.simInvariant hinv hpre (hks := hks) (hfva := hfva)
    /- round m258B: `outer_unexposed` (a leaf write at a binding of any frame) -/
    (hou := hinv.outerUnexposed_nil_m258B.shrBorrowRetype_m258B hget hread hwrite
      (Env.anchors_update_iff hlook hancV))
    /- round m354A: `outer_nf_syn` (the same leaf write) -/
    (hnf := (hinv.outerNFSyn_nil_m354A.leaf_m354A hget hread hwrite
      (fun e Y hY => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at hY)
      (Value.noSubjA_of_m402A rfl)
      (Env.frz_sub_of_iff_m367B subset_rfl (Env.anchors_update_iff hlook hancV))
      (Env.chain_sub_of_iff_m354A (fun a => by rw [hhid]) (Env.anchors_update_iff hlook hancV))))
    /- round m367B: `outer_mb_syn` (the same leaf write: a shared borrow is no mutable borrow) -/
    /- round m418B: `rb_hidden_eq` (a shared-borrow leaf write) -/
    (hrb := (hinv.rbNil_m418B.envWrite (π := ⟨i, Pi⟩) (.base hlook hwrite rfl)
      (.of_leaf (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) hlf)
      fun a ha => by rwa [hhid] at ha))
    (hpin2V := (show Env.CurHiddenPinned2V Γ Ω by
        simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V).update_of_back hlook hhid
      (Env.anchors_update_iff hlook hancV)
      (fun _ _ _ _ _ _ _ _ hr' hp => Write.pinnableMB_back hwrite hread
        (fun e => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ hb => hb) hr' hp))
    (hmb := (hinv.outerMbSyn_nil_m367B.leaf_m367B hget hread hwrite
      (fun e Y hY => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at hY)
      (fun _ _ _ _ _ _ he => by cases he)
      (Env.frz_sub_of_iff_m367B subset_rfl (Env.anchors_update_iff hlook hancV))
      (Env.chain_sub_of_iff_m354A (fun a => by rw [hhid]) (Env.anchors_update_iff hlook hancV))))
    (hcheck.varFrozen (by simpa only [Env.consAnonList_nil] using hinv.varFrozen) hlook) hP
    (Env.SimInvariant.outerCut_m98I (π := ⟨i, Pi⟩) hinv (.base hlook hread) (.base hlook hwrite rfl)
      Value.shrBorrow_cut_m17.1 Value.shrBorrow_cut_m17.2.1 Value.shrBorrow_cut_m17.2.2
      (fun _ _ _ _ _ _ h => by cases h) (fun a => by rw [hhid])
      (Env.anchors_update_iff hlook hancV))

/-- Lift current-view transport through the actual root update. -/
theorem EnvWrite.currentViews {D : BC.DeclCtx} {Γ_s : LftCtx}
    {Ω Ω' : Env} {i : Nat} {v w : Value}
    (hwrite : EnvWrite Ω ⟨i, []⟩ w Ω') (hlook : Ω.lookup i = some v)
    (hrel : CurrentViews D Γ_s v w) : Env.CurrentViews D Γ_s Ω Ω' := by
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have heq := hwrite.root_eq hlook
  subst Ω'
  exact Env.CurrentViews.update hget hrel

/-- Every checked current-view generator preserves the full invariant and
    counted acyclicity. The current BC image may genuinely become more precise. -/
theorem DirectRefine.current_preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value} {Pi : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Ty}
    {α : Option Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v)
    (hspine : CurrentViewSpine Γ v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ' τ)
    (hwrite : Write v Pi (.shrBorrow ℓ α₀ τ₀ α τ') v')
    (hcheck : CheckBinding D Δ Γ Ω i v')
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have hwfNew : v'.WellFormed D Δ (Env.hctx Γ Ω) ∅ false := by
    obtain ⟨b, old, hget, hnew⟩ := hcheck
    exact hnew.1
  have hwritten := hwfNew.read_at hwrite.readback hwf.declsWf
  have hc := hsub.toCompatRec hwf.declsWf hwritten.2.2.2.toL
  have henv := hroot.currentViews hlook (CurrentViews.of_write hspine hc hwrite)
  have hΩ := hroot.root_eq hlook
  subst Ω'
  have hguards := hcheck.bindings hwf hinv.core.anonDroppable
  have hhid := hcheck.hidden_eq hlook
  obtain ⟨b, old, hget, -, -, -, -, hforget, -, hvh, -⟩ := id hcheck
  have hold : old = v := Option.some.inj
    ((by simp only [Env.lookup, hget, Option.map_some] : Ω.lookup i = some old).symm.trans hlook)
  subst old
  have hancV : ∀ p, p ∈ v'.anchorList ↔ p ∈ v.anchorList := fun p =>
    (hwrite.anchorList_perm fun r hr => by
      rw [Read.det hr hspine.read_target]; exact .refl _).mem_iff
  have hhctx := hcheck.hctx_eq hlook hancV
  have hctx := id hhctx
  have hwf' := henv.wellFormed hwf.toWellFormed hctx
    (fun p hp => (hguards p hp).1)
    (fun p hp => (hguards p hp).2.2.1)
    (fun p hp => (hguards p hp).2.2.2.1)
  have hO : Env.FksOuter D Δ Γ Ω → Env.FksOuter D Δ Γ (Ω.update i v') := by
    have hsb := hspine.read_target
    have hspine' := CurrentViewSpine.of_write hspine hwrite
    refine Env.FksOuter.update_of_back hget hvh hctx (fun {P} hv => ?_) (fun hr hnvis => ?_)
    · by_cases hext : ∃ e S, P = Pi ++ e :: S
      · obtain ⟨e, S, rfl⟩ := hext
        obtain ⟨-, hvS⟩ := (Read.visibleAlong_append hsb (e :: S)).mp hv
        obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvS
        simp [Value.visibleChildAt] at hc
      · exact (Write.visibleAlong_iff hwrite P (fun e S he => hext ⟨e, S, he⟩)).mpr hv
    · rcases Write.read_cases hwrite hr with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ |
        ⟨S, hPi, hne, old, hold, hw⟩
      · exact ⟨_, hr₀, fun ht => ht⟩
      · exact absurd (Read.shrBorrow_inv hS).2 (fun he => by cases he)
      · subst hPi
        cases S with
        | nil => exact absurd rfl hne
        | cons e S =>
            obtain ⟨c, rfl, -, -⟩ := Write.cons_inv_mutBorrow hw
            refine ⟨c, hold, fun _ => ?_⟩
            have hvis' := ((Read.visibleAlong_append hr (e :: S)).mp
              (CurrentViewSpine.visibleAlong hspine')).1
            cases b with
            | named x => exact absurd hvis' (hnvis x rfl)
            | anon =>
                exact Forgettable.spine_mutBorrow (hforget rfl)
                  (fun hQ => ⟨_, _, hwfNew.read_at hQ hwf.declsWf⟩) hspine' hr
  have hP : Env.OuterProtForms D Δ Γ Ω → Env.OuterProtForms D Δ Γ (Ω.update i v') := by
    intro h
    have hsb := hspine.read_target
    have hspine' := CurrentViewSpine.of_write hspine hwrite
    refine h.update_of_backF hget hvh (Env.anchors_update_iff hlook hancV)
      fun P _ _ _ _ _ hr hnvis => ?_
    rcases Write.read_cases hwrite hr with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ |
        ⟨S, hPi, hne, old, hold, hw⟩
    · refine .inr ⟨P, _, hr₀, fun _ _ hv => ?_, fun _ hin =>
        Write.insideFoldedHidingIn_fwd_leaf hwrite hsb (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ he => by cases he) hin, fun ht => ht⟩
      by_cases hext : ∃ e S, P = Pi ++ e :: S
      · obtain ⟨e, S, rfl⟩ := hext
        obtain ⟨-, hvS⟩ := (Read.visibleAlong_append hsb (e :: S)).mp hv
        obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvS
        simp [Value.visibleChildAt] at hc
      · exact (Write.visibleAlong_iff hwrite P (fun e S he => hext ⟨e, S, he⟩)).mpr hv
    · exact absurd (Read.shrBorrow_inv hS).2 (fun he => by cases he)
    · subst hPi
      cases S with
      | nil => exact absurd rfl hne
      | cons e S =>
          obtain ⟨c, rfl, -, -⟩ := Write.cons_inv_mutBorrow hw
          have hvis' := ((Read.visibleAlong_append hr (e :: S)).mp
            (CurrentViewSpine.visibleAlong hspine')).1
          cases b with
          | named x => exact absurd hvis' (hnvis x rfl)
          | anon =>
              exact .inl (Forgettable.spine_mutBorrow (hforget rfl)
                (fun hQ => ⟨_, _, hwfNew.read_at hQ hwf.declsWf⟩) hspine' hr)
  obtain ⟨hks, hfva⟩ : Env.SimKitKS D Δ Γ [] (Ω.update i v') ∧
      Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i v') := by
    have hsb := hspine.read_target
    have hspine' := CurrentViewSpine.of_write hspine hwrite
    refine Env.SimKitKS.update_of_backL_fva_m22 hinv hget (fun a => by rw [hhid])
      (Env.anchors_update_iff hlook hancV) fun P _ _ _ _ _ _ hr hnvis => ?_
    rcases Write.read_cases hwrite hr with ⟨-, hr₀⟩ | ⟨S, -, hS⟩ |
        ⟨S, hPi, hne, old, hold, hw⟩
    · refine .inr ⟨_, hr₀, fun _ _ hv => ?_, fun _ _ hin =>
        Write.insideFoldedHidingIn_fwd_leaf hwrite hsb
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ he => by cases he) hin, fun _ ht => ht⟩
      by_cases hext : ∃ e S, P = Pi ++ e :: S
      · obtain ⟨e, S, rfl⟩ := hext
        obtain ⟨-, hvS⟩ := (Read.visibleAlong_append hsb (e :: S)).mp hv
        obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvS
        simp [Value.visibleChildAt] at hc
      · exact (Write.visibleAlong_iff hwrite P (fun e S he => hext ⟨e, S, he⟩)).mpr hv
    · exact absurd (Read.shrBorrow_inv hS).2 (fun he => by cases he)
    · subst hPi
      cases S with
      | nil => exact absurd rfl hne
      | cons e S =>
          obtain ⟨c, rfl, -, -⟩ := Write.cons_inv_mutBorrow hw
          have hvis' := ((Read.visibleAlong_append hr (e :: S)).mp
            (CurrentViewSpine.visibleAlong hspine')).1
          cases b with
          | named x => exact absurd hvis' (hnvis x rfl)
          | anon =>
              exact .inl ⟨Forgettable.spine_mutBorrow (hforget rfl)
                (fun hQ => ⟨_, _, hwfNew.read_at hQ hwf.declsWf⟩) hspine' hr,
                hwf.toWellFormed.view_le_init (show EnvRead Ω ⟨i, P⟩ _ from .base hlook hold)⟩
  have hlf : ∀ e, (Value.shrBorrow ℓ α₀ τ₀ α τ').childAt e = none := fun e => by cases e <;> rfl
  have hpre := CheckBinding.preFlip hinv hcheck hlook hhctx hwf' (henv.closedCycles hclosed)
    (henv.borrowDepAcyclic hinv.borrowDepAcyclic)
    (Env.selfrefInvariants_currentViews hwf.declsWf hget hspine hwrite hvh hctx
      (Env.anchors_update_iff hlook hancV) hwfNew hforget
      hinv.selfref_nil)
    (Env.OuterRevealedCovered.checkedView hinv hlook hcheck hctx (.inr (.inl ⟨Pi, ℓ, α₀, τ₀, τ, τ', α,
      hspine, hsub, hwrite⟩)))
    (Env.AnchorsContained.update (show Env.AnchorsContained Γ Ω from hinv.anchorsContained) hlook (fun a => by rw [hhid])
      (fun p hp => (hwrite.anchorList_perm fun r hr => by
        rw [Read.det hr hspine.read_target]; exact .refl _).mem_iff.mpr hp)
      (hwrite.anchorsContained hspine.read_target trivial (fun _ _ => trivial)))
    (Env.anchors_update_iff hlook hancV)
    ((show Env.HiddenPinned2W Γ Ω by simpa only [Env.consAnonList_nil] using
      hinv.hiddenPinned2).update_of_back hlook hhid (Env.anchors_update_iff hlook hancV)
      (fun _ _ _ _ _ _ _ _ hr' hp => Write.pinnableMB_back hwrite hspine.read_target (fun e => by cases e <;> rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ hb => hb) hr' hp)) hO
    (fun h => h.write hwrite (.of_leaf hlf fun _ _ _ _ _ _ _ _ h => by cases h))
    (fun h => h.write hwrite hspine.read_target (.of_leafNode hlf fun _ _ _ _ _ _ _ h => by cases h)
      fun _ _ => by simp [Value.AnchorsDead])
    (fun _ _ hA _ => hA.shrBorrowWrite_m160A hspine.read_target hwrite)
  exact CheckBinding.simInvariant hinv hpre
    ((show Env.VarPayloadsFrozen Γ Ω by simpa only [Env.consAnonList_nil] using hinv.varFrozen).currentWrite
      hlook hspine hwrite) hP
    (Env.SimInvariant.outerCut_m98I (π := ⟨i, Pi⟩) hinv (.base hlook hspine.read_target)
      (.base hlook hwrite rfl)
      Value.shrBorrow_cut_m17.1 Value.shrBorrow_cut_m17.2.1 Value.shrBorrow_cut_m17.2.2
      (fun _ _ _ _ _ _ h => by cases h) (fun a => by rw [hhid])
      (Env.anchors_update_iff hlook hancV)) hks hfva
    /- round m258B: `outer_unexposed` (a leaf write at a binding of any frame) -/
    (hinv.outerUnexposed_nil_m258B.shrBorrowRetype_m258B hget hspine.read_target hwrite
      (Env.anchors_update_iff hlook hancV))
    /- round m354A: `outer_nf_syn` (the same leaf write) -/
    (hinv.outerNFSyn_nil_m354A.leaf_m354A hget hspine.read_target hwrite
      (fun e Y hY => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at hY)
      (Value.noSubjA_of_m402A rfl)
      (Env.frz_sub_of_iff_m367B subset_rfl (Env.anchors_update_iff hlook hancV))
      (Env.chain_sub_of_iff_m354A (fun a => by rw [hhid]) (Env.anchors_update_iff hlook hancV)))
    /- round m367B: `outer_mb_syn` (the same leaf write) -/
    (hinv.outerMbSyn_nil_m367B.leaf_m367B hget hspine.read_target hwrite
      (fun e Y hY => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
            simp [Value.FoldedSpineAlong] at hY)
      (fun _ _ _ _ _ _ he => by cases he)
      (Env.frz_sub_of_iff_m367B subset_rfl (Env.anchors_update_iff hlook hancV))
      (Env.chain_sub_of_iff_m354A (fun a => by rw [hhid]) (Env.anchors_update_iff hlook hancV)))
    /- round m418B: `rb_hidden_eq` (the same leaf write) -/
    (hinv.rbNil_m418B.envWrite (π := ⟨i, Pi⟩) (.base hlook hwrite rfl)
      (.of_leaf (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) hlf)
      fun a ha => by rwa [hhid] at ha)
    ((show Env.CurHiddenPinned2V Γ Ω by
        simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V).update_of_back hlook hhid
      (Env.anchors_update_iff hlook hancV)
      (fun _ _ _ _ _ _ _ _ hr' hp => Write.pinnableMB_back hwrite hspine.read_target
        (fun e => by cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ hb => hb) hr' hp))

/-- Lift structural cyclic representation through its actual root write. -/
theorem EnvWrite.cyclicRepr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {i : Nat} {v w : Value}
    (hwrite : EnvWrite Ω ⟨i, []⟩ w Ω') (hlook : Ω.lookup i = some v)
    (hrel : CyclicRepr D Δ Γ v w) : Env.CyclicRepr D Δ Γ Ω Ω' := by
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have heq := hwrite.root_eq hlook
  subst Ω'
  exact Env.CyclicRepr.update hget hrel

/-- Preserve the complete invariant for a checked cyclic replacement whose
    actual retained CRL currents are forgettable. -/
theorem DirectRefine.cyclic_preserves_of_currentForget
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v) (hrel : CyclicRepr D Δ (Env.hctx Γ Ω) v v')
    (hcheck : CheckBinding D Δ Γ Ω i v')
    (hpairs : CyclicPairs D Δ (Env.hctx Γ Ω) v')
    (hob : CyclicRepr.OrdinaryBases D Δ (Env.hctx Γ Ω) v v')
    (hinit : v'.initLfts ⊆ v.initLfts)
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') (hsf : Value.SpineFixed v v') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Env.ClosedCycles Ω := by
    have h : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at h
  have henv := hroot.cyclicRepr hlook hrel
  have hΩ := hroot.root_eq hlook
  subst Ω'
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have hguards := hcheck.bindings hwf hinv.core.anonDroppable
  have hhid := hcheck.hidden_eq hlook
  have hancV : ∀ p, p ∈ v'.anchorList ↔ p ∈ v.anchorList :=
    hrel.anchorList_iff hwf.declsWf (by
      obtain ⟨b', old, hget', hwfv, -⟩ := hcheck
      exact hwfv)
  have hhctx := hcheck.hctx_eq hlook hancV
  have hctx := id hhctx
  have hpairs' := CyclicPairs.update_bindings hwf.toWellFormed hclosed hget hpairs
  have hwf' := henv.wellFormed_of_currentForget (BC.Ctx.Le.refl _) hwf.toWellFormed hctx
    (fun p hp => (hguards p hp).1)
    (fun p hp => hpairs' p hp)
  have hvh' : v'.hidden = v.hidden := by
    obtain ⟨b', old, hget', -, -, -, -, -, -, hvh₀, -⟩ := hcheck
    rw [hget] at hget'
    cases hget'
    exact hvh₀
  have hsel := Env.selfrefInvariants_cyclicRepr hwf.declsWf hget (BC.Ctx.Le.refl _) hrel
    hob (hwf.bindingsWf _ (List.mem_of_getElem? hget)) hvh' hctx
    (Env.anchors_update_iff hlook hancV) hinit hinv.selfref_nil
  have hO : Env.FksOuter D Δ Γ Ω → Env.FksOuter D Δ Γ (Ω.update i v') := by
    have hwfv := hwf.bindingsWf _ (List.mem_of_getElem? hget)
    have hD : D.WellFormed := hwf.declsWf
    have hderef : ∀ {x c : Value}, x.childAt .deref = some c → Read x [.deref] c :=
      fun hc => Read.cons_iff.mpr ⟨_, hc, .base rfl rfl⟩
    refine Env.FksOuter.update_of_back hget hvh' hctx (fun hv => hrel.visibleAlong hv)
      (fun hr _ => ?_)
    obtain ⟨r, hr₀, hrr⟩ := hrel.read_back hr
    obtain ⟨c, rfl, hcc⟩ := hrr.invert_back
    have hsub : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ _ _ := hcc.toBC_subtype (hob.subread (hr₀.append (hderef rfl)) (hr.append (hderef rfl)))
      ((hwfv.read_at (hr₀.append (hderef rfl)) hD).weak hD)
    exact ⟨c, hr₀, fun ht => BC.Subtype.trans (BC.Subtype.mono (BC.Ctx.Le.kill_self _ _) hsub) ht⟩
  have hP : Env.OuterProtForms D Δ Γ Ω → Env.OuterProtForms D Δ Γ (Ω.update i v') := by
    intro h
    have hD : D.WellFormed := hwf.declsWf
    have hwv : v.WeakWellFormed D Δ :=
      (hwf.bindingsWf _ (List.mem_of_getElem? hget)).weak hD
    obtain ⟨b', old, hget', hwf'v, -⟩ := id hcheck
    rw [hget] at hget'
    cases hget'
    refine h.update_of_backF hget hvh' (Env.anchors_update_iff hlook hancV)
      fun P _ _ _ _ _ hr _ => ?_
    obtain ⟨w, hrw, -, hsubw⟩ := hrel.mb_back hD hob hwv hr
    refine .inr ⟨P, w, hrw, fun _ _ hv => hrel.visibleAlong hv, fun _ hin => ?_, fun ht => ?_⟩
    · obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hQ, hrf, hη⟩ := hin
      obtain ⟨s, hs, hss⟩ := hrel.read hrf
      obtain ⟨q', αs', ds, ζ', φ', rfl, hq, -, hfl⟩ := hss.invert
      cases q' with
      | false =>
          obtain ⟨rfl, rfl⟩ := hfl rfl
          rcases hq with ⟨-, rfl⟩ | ⟨-, h₁, -⟩
          · exact ⟨Q_f, e, S, T, n, _, τs, ds, ηs, _, _, hQ, hs, hη⟩
          · cases h₁
      | true =>
          obtain ⟨_, hw⟩ := hwf'v.read hs hD
          rw [(Value.WellFormed.adt_true_flags hw).1] at hη
          simp at hη
    · unfold HasType at ht ⊢
      exact BC.Subtype.trans (hsubw ∅) ht
  obtain ⟨hkpfe, hkpmb⟩ := CyclicRepr.kitForms hinv hlook hrel hcheck
  have hpre := CheckBinding.preFlip hinv hcheck hlook hhctx hwf' (henv.closedCycles hclosed)
    (henv.borrowDepAcyclic hinv.borrowDepAcyclic) hsel
    (Env.OuterRevealedCovered.checkedView hinv hlook hcheck hctx (.inr (.inr ⟨hrel, hpairs, hob,
      hinit⟩)))
    (Env.AnchorsContained.update (show Env.AnchorsContained Γ Ω from hinv.anchorsContained) hlook (fun a => by rw [hhid])
      (hrel.anchorList_sub (Value.WellFormed.cons_hidden hwf.declsWf (by
        obtain ⟨b', old, hget', hwfv, -⟩ := hcheck
        exact hwfv)))
      (hrel.anchorsContained (Value.WellFormed.cons_anchor hwf.declsWf (by
        obtain ⟨b', old, hget', hwfv, -⟩ := hcheck
        exact hwfv))))
    (Env.anchors_update_iff hlook hancV)
    ((show Env.HiddenPinned2W Γ Ω by simpa only [Env.consAnonList_nil] using
      hinv.hiddenPinned2).update_of_back hlook hhid (Env.anchors_update_iff hlook hancV)
      (fun _ _ _ _ _ _ _ _ hr' hp => hrel.pinnableMB_back hr' hp)) hO hkpfe hkpmb
    (fun _ _ hA _ => hA.cyclicRepr_m170A hrel hsf)
  have hD : D.WellFormed := hwf.declsWf
  have hwv : v.WeakWellFormed D Δ :=
    (hwf.bindingsWf _ (List.mem_of_getElem? hget)).weak hD
  obtain ⟨hks, hfva⟩ : Env.SimKitKS D Δ Γ [] (Ω.update i v') ∧
      Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i v') := by
    obtain ⟨b', old, hget', hwf'v, -⟩ := id hcheck
    rw [hget] at hget'
    cases hget'
    refine Env.SimKitKS.update_of_backL_fva_m22 hinv hget (fun a => by rw [hhid])
      (Env.anchors_update_iff hlook hancV) fun P _ _ _ _ _ _ hr _ => ?_
    obtain ⟨w, hrw, -, hsubw⟩ := hrel.mb_back hD hob hwv hr
    refine .inr ⟨w, hrw, fun _ _ hv => hrel.visibleAlong hv, fun _ _ hin => ?_, fun _ ht => ?_⟩
    · obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hQ, hrf, hη⟩ := hin
      obtain ⟨s, hs, hss⟩ := hrel.read hrf
      obtain ⟨q', αs', ds, ζ', φ', rfl, hq, -, hfl⟩ := hss.invert
      cases q' with
      | false =>
          obtain ⟨rfl, rfl⟩ := hfl rfl
          rcases hq with ⟨-, rfl⟩ | ⟨-, h₁, -⟩
          · exact ⟨Q_f, e, S, T, n, _, τs, ds, ηs, _, _, hQ, hs, hη⟩
          · cases h₁
      | true =>
          obtain ⟨_, hw⟩ := hwf'v.read hs hD
          rw [(Value.WellFormed.adt_true_flags hw).1] at hη
          simp at hη
    · unfold HasType at ht ⊢
      exact BC.Subtype.trans (BC.Subtype.mono (BC.Ctx.Le.kill_self _ _) (hsubw ∅)) ht
  -- the landing and promise kits along the spine-fixed rewrite (round m21, `SpineFixedLanding`)
  have hkits : Env.LoansLandedOuter D Γ (Env.consAnonList [] (Ω.update i v')) ∧
      Env.PromiseLandedOuter D Γ (Env.consAnonList [] (Ω.update i v')) := by
    have hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
    have hA := Env.anchors_update_iff hlook hancV
    have hll : Env.LoansLandedOuter D Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter
    have hpl : Env.PromiseLandedOuter D Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.promiseLandedOuter
    exact ⟨by simpa only [Env.consAnonList_nil] using hll.spineFixed_m98I hget hsf hH hA,
      by simpa only [Env.consAnonList_nil] using hpl.spineFixed_m98I hget hsf hH hA⟩
  exact CheckBinding.simInvariant hinv hpre
    (hcheck.varFrozen (by simpa only [Env.consAnonList_nil] using hinv.varFrozen) hlook) hP hkits
    hks hfva
    /- round m258B: `outer_unexposed` (the spine-fixed rewrite) -/
    (hinv.outerUnexposed_nil_m258B.spineFixed_m258B hget hsf (Env.anchors_update_iff hlook hancV))
    /- round m354A: `outer_nf_syn` (the spine-fixed rewrite) -/
    (hinv.outerNFSyn_nil_m354A.spineFixed_m354A hget hsf (fun a => by rw [hhid])
      (Env.anchors_update_iff hlook hancV))
    /- round m367B: `outer_mb_syn` (the spine-fixed rewrite) -/
    (hinv.outerMbSyn_nil_m367B.spineFixed_m367B hget hsf (fun a => by rw [hhid])
      (Env.anchors_update_iff hlook hancV))
    /- round m418B: `rb_hidden_eq` (a cyclic representation keeps every reserved borrow's initial
       lifetimes, `CyclicRepr.rbEqOn_m418B`) -/
    (hinv.rbNil_m418B.update ((hinv.rbNil_m418B.lookup hlook).cyclicRepr_m418B hrel)
      fun a ha => by rwa [hhid] at ha)
    ((show Env.CurHiddenPinned2V Γ Ω by
        simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V).update_of_back hlook hhid
      (Env.anchors_update_iff hlook hancV)
      (fun _ _ _ _ _ _ _ _ hr' hp => hrel.pinnableMB_back hr' hp))

/-- Every checked cyclic generator preserves the full invariant and counted
    acyclicity. The unrestricted shared-base case uses its general WF theorem. -/
theorem DirectRefine.cyclic_preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {i : Nat} {v v' : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v) (hrel : CyclicRepr D Δ (Env.hctx Γ Ω) v v')
    (hcheck : CheckBinding D Δ Γ Ω i v')
    (hpairs : CyclicPairs D Δ (Env.hctx Γ Ω) v')
    (hob : CyclicRepr.OrdinaryBases D Δ (Env.hctx Γ Ω) v v')
    (hinit : v'.initLfts ⊆ v.initLfts)
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') (hsf : Value.SpineFixed v v') :
    Env.SimInvariant D Δ Γ [] Ω' := by
  exact DirectRefine.cyclic_preserves_of_currentForget hinv hlook hrel hcheck hpairs hob hinit
    hroot hsf

/-- Universal preservation for all four checked generators. -/
theorem DirectRefine.preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : DirectRefine D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  cases h with
  | physical hlook hs hk hac hc hw hcur hff =>
      exact DirectRefine.physical_preserves hinv hlook hs hk hac hc hw hcur hff.1 hff.2
  | initial hlook hr hs hcurrent hw hc hroot =>
      exact DirectRefine.initial_preserves hinv hlook hr hs hw hc hroot
  | current hlook hspine hnonempty hinitial hs hw hc hroot =>
      exact DirectRefine.current_preserves hinv hlook hspine hs hw hc hroot
  | cyclic hlook hr hc hp hob hinit hw hsf =>
      exact DirectRefine.cyclic_preserves hinv hlook hr hc hp hob hinit hw hsf

/-- Every finite checked refinement chain preserves the unchanged simulation
    invariant and the counted borrow-dependency acyclicity condition. -/
theorem Refine.preserves
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : Refine D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [] Ω' := by
  revert hinv
  induction h with
  | refl heq =>
      intro hinv
      subst_vars
      exact hinv
  | step hstep htail ih =>
      intro hinv
      exact ih (hstep.preserves hinv)

/-- A selected physical retarget below a named current-frame binding is an
    actual checked refinement step. The existing binding retarget proof
    supplies the root subtype and all source-environment checks. -/
theorem EnvWrite.physicalRefine {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value} {x : String}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hfind : Ω.findVarPos x = some π.pos)
    (hread : ∀ root, Ω.lookup π.pos = some root → WriteRead root π.projs old)
    (hsub : Subtype D Δ (Env.hctx Γ Ω) (Ω.alphaAt (Env.hctx Γ Ω) π)
      Ω.loanSet old new)
    (hkept : old.ForgetKept D Δ (Env.hctx Γ Ω) (Ω.alphaAt (Env.hctx Γ Ω) π) new)
    (hres : old.ResKept new)
    (hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' new.toBC old.toBC)
    (hwfNew : new.WellFormed D Δ (Env.hctx Γ Ω) (Ω.alphaAt (Env.hctx Γ Ω) π))
    (halNew : new.AllValidLifetimes (Env.hctx Γ Ω))
    (hmbNew : new.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hsbNew : new.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hhidOut : ∀ root out, Ω.lookup π.pos = some root → Write root π.projs new out →
      out.hidden = root.hidden ∧ out.AnchorsHidden ∧
      Ω.hidden.toFinset ∩ out.toBC.lifetimes = ∅)
    (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hbotFree : PathElem.bot ∉ π.projs) (hac : old.ACKept new)
    (hff : old.FoldFieldsKept new) (hlft : new.toBC.lifetimes ⊆ old.toBC.lifetimes)
    (hvk : old.ViewKept (Env.hctx Γ Ω) new)
    (hvis : ∀ root, Ω.lookup π.pos = some root → root.VisibleAlong π.projs) :
    Refine D Δ Γ Ω Ω' := by
  have hbindings :=
    hwrite.retargetNamed hwf hfind hread hsub hkept hback hwfNew halNew hmbNew hsbNew hbotFree hac
  cases hwrite with
  | @base root out hlook hw hΩ =>
      subst Ω'
      obtain ⟨⟨b, v⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hlook
      simp only at hv
      subst v
      obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
      have hget' : (Ω.update π.pos out).bindings[π.pos]? = some (b, out) := by
        rw [Env.bindings_update Ω π.pos out hget]
        simp [hi]
      obtain ⟨hi', hvalue'⟩ := List.getElem?_eq_some_iff.mp hget'
      have hroot := hbindings.forall₂.get hi hi'
      change BindingRetargets D Δ Γ Ω Ω.bindings[π.pos]
        (Ω.update π.pos out).bindings[π.pos] at hroot
      rw [hvalue, hvalue'] at hroot
      obtain ⟨hb, hdrop, hs, hal, hwfOut, hml, hmb, hsb, -⟩ := hroot
      have hnamed := Env.binder_of_findVarPos hfind hget
      have hlt : π.pos < Ω.curFrame.bindings.length := by
        rw [Env.findVarPos, List.findIdx?_eq_some_iff_getElem] at hfind
        exact hfind.1
      refine .step (.physical hlook hs (Write.resKept_of_kept hw (hread root hlook).toRead hres)
        (hw.acKept (hread root hlook).toRead hbotFree hac) ?_
        (.base hlook (.base rfl rfl) rfl) hlt
        ⟨Write.foldFieldsKept_of_kept hw (hread root hlook).toRead hff
          fun _ => InvisibleBorrowsAt.not_hiding_of_visible (hvis _ hlook),
         Write.viewKept_of_visible hw (hread root hlook).toRead (hvis root hlook) hvk⟩) (.refl rfl)
      obtain ⟨hh, hanc, hbc⟩ := hhidOut root out hlook hw
      refine ⟨b, root, hget, hwfOut, hal, hmb, hsb, ?_, ?_, hh, hanc, fun _ _ => hbc, ?_,
        fun a ha => Write.toBC_lifetimes_mono hw (hread root hlook).toRead hlft ha⟩
      · intro hAnon
        rw [hnamed] at hAnon
        cases hAnon
      · intro houter
        exact (Nat.not_le_of_gt hlt houter).elim
      · intro P name w hr
        have hm := Call.read_var_mem_payloads hr
        rw [Call.subtype_varPayloads hs] at hm
        exact hvf.read (π := ⟨π.pos, []⟩) (.base hlook (.base rfl rfl)) w hm

end BorrowCheck.LLBCA

end
