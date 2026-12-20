module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.InitLfts
public import BorrowCheck.LLBCA.Proofs.PinsPendingHctx
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitHTransports

/-!
# `sim_inv` with pins pending

After Reorg-EndLifetimes, a give-back may lower to `∅` the current lifetime of a mutable borrow
whose initial lifetime `α₀` is hidden, and write it at a visible position of a named binding
(CE-A2-MB, `reports/bc3-cea2mb.md`): `hidden_pinned` then fails, and policy P's pins after the
phase restore it. Between the phase and its pins the simulation carries `sim_inv` with
`hidden_pinned` weakened to `Env.HiddenPinnedPending`: a visible node may contribute a hidden
initial lifetime only as a dead mutable borrow of the current frame, which is exactly what a pin
removes (`Env.HiddenPinnedPending.hiddenPinned`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `hidden_pinned` with pins pending: a node at a visible position of a named binding whose own
    initial lifetimes contain a hidden, unprotected (`Env.prot`) one is a dead mutable borrow of
    the current frame with that initial lifetime. -/
def Env.HiddenPinnedPending (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (N : Value), EnvRead Ω π N → Ω.VisiblePath π → ∀ a ∈ N.ownInitLfts,
    a ∈ Ω.hidden → a ∉ Env.prot Γ Ω →
      ¬ Ω.OutsideCurFrame π ∧
        ∃ (ℓ : LoanId) (τ_p_0 τ_p : BC.Ty) (v_c : Value), N = .mutBorrow ℓ a none τ_p_0 τ_p v_c

/-- Policy P's pins before a retargeting are done: no dead mutable borrow with a hidden,
    unprotected initial lifetime remains at a path of a named binding that `pins` admits (the pin
    paths, `Value.PinAlong`). A protected `α₀` (`Env.prot`) has no kill-step clause, so policy P
    does not pin it. -/
def Env.HiddenDeadPinned (Γ : BC.LftCtx) (pins : Value → PathElems → Prop) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (v_c : Value), Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → pins root π.projs →
    α₀ ∉ Env.prot Γ Ω → α₀ ∉ Ω.hidden

/-- `sim_inv` (no held values) with `hidden_pinned` replaced by `Env.HiddenPinnedPending`. -/
structure Env.SimInvariantPending (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop where
  core : Env.CoreSimInvariant D Δ Γ [] Ω
  closedCycles : Env.ClosedCycles Ω
  borrowDepAcyclic : Ω.BorrowDepAcyclic
  hiddenWf : Env.HiddenWf Γ Ω
  hiddenPinnedPending : Ω.HiddenPinnedPending Γ
  pinnedLinks : Env.PinnedLinks D Δ Γ Ω
  frozenKillSteps : Env.FrozenKillStepsV1 D Δ Γ Ω
  outerRevealedCovered : Env.OuterRevealedCovered D Δ Γ Ω
  anchorsContained : Env.AnchorsContained Γ Ω
  varFrozen : Env.VarPayloadsFrozen Γ Ω
  /-- `anchors_acyclic(Ω)` (L10), behind the stage-7 alias until S7d. -/
  anchorsAcyclic : Env.AnchorsAcyclicW Ω
  /-- `frozen_kill_steps`, v2, behind the FKS v2 alias until the flip. -/
  frozenKillSteps2 : Env.FrozenKillSteps2W D Δ Γ 0 Ω
  /-- `up_wf(Γ, Ω)`. -/
  upWf : Env.UpWf Γ Ω

/-- `hidden_pinned` leaves no pin pending. -/
theorem Env.HiddenPinned.pending {Ω : Env} (hp : Ω.HiddenPinned Γ) :
    Ω.HiddenPinnedPending Γ := by
  intro π N hr hvis a ha hah hap
  exfalso
  obtain ⟨x, root, hget, hva⟩ := hvis
  cases hr with
  | @base root' hl hread =>
      have hroot : root' = root := by
        unfold Env.lookup at hl
        rw [hget] at hl
        exact (Option.some.inj hl).symm
      subst hroot
      have hin : a ∈ Ω.hidden.toFinset ∩ root'.initLfts :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah,
          hread.initLfts_subset hva (N.ownInitLfts_subset_initLfts ha)⟩
      exact hap (hp x root' (List.mem_of_getElem? hget) hin)

/-- **Once every pending pin is done, `hidden_pinned` holds.** -/
theorem Env.HiddenPinnedPending.hiddenPinned {Ω : Env} (hp : Ω.HiddenPinnedPending Γ)
    (hdone : Env.DeadVisiblePinned Ω.hidden Ω) : Ω.HiddenPinned Γ := by
  intro x v hmem a ha
  by_contra hap
  exfalso
  obtain ⟨hah, hai⟩ := Finset.mem_inter.mp ha
  have hah : a ∈ Ω.hidden := List.mem_toFinset.mp hah
  obtain ⟨P, N, hread, hva, hN⟩ := Value.mem_initLfts_visible v hai
  obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp hmem
  have hr : EnvRead Ω ⟨i, P⟩ N := .base (by simp [Env.lookup, hget]) hread
  have hvis : Ω.VisiblePath ⟨i, P⟩ := ⟨x, v, hget, hva⟩
  obtain ⟨hcur, ℓ, τ_p_0, τ_p, v_c, rfl⟩ := hp _ N hr hvis a hN hah hap
  exact hdone _ ℓ a τ_p_0 τ_p v_c hr hvis hcur hah

/-- `Env.HiddenPinnedPending.hiddenPinned` in L7.1 form: the visible current-frame dead mutable
    borrows have a protected initial lifetime if it is hidden. -/
theorem Env.HiddenPinnedPending.hiddenPinnedW {Ω : Env} (hp : Ω.HiddenPinnedPending Γ)
    (hdone : ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (v_c : Value),
      EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → Ω.VisiblePath π →
      ¬ Ω.OutsideCurFrame π → α₀ ∈ Ω.hidden → α₀ ∈ Env.prot Γ Ω) : Ω.HiddenPinned Γ := by
  intro x v hmem a ha
  by_contra hap
  obtain ⟨hah, hai⟩ := Finset.mem_inter.mp ha
  have hah : a ∈ Ω.hidden := List.mem_toFinset.mp hah
  obtain ⟨P, N, hread, hva, hN⟩ := Value.mem_initLfts_visible v hai
  obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp hmem
  have hr : EnvRead Ω ⟨i, P⟩ N := .base (by simp [Env.lookup, hget]) hread
  have hvis : Ω.VisiblePath ⟨i, P⟩ := ⟨x, v, hget, hva⟩
  obtain ⟨hcur, ℓ, τ_p_0, τ_p, v_c, rfl⟩ := hp _ N hr hvis a hN hah hap
  exact hap (hdone _ ℓ a τ_p_0 τ_p v_c hr hvis hcur hah)

/-- `sim_inv` leaves no pin pending. -/
theorem Env.SimInvariant.toPending {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) : Env.SimInvariantPending D Δ Γ Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, Env.HiddenPinned.pending h.hiddenPinned,
    h.pinnedLinks, h.frozenKillSteps.1, h.outerRevealedCovered, h.anchorsContained, h.varFrozen,
    h.anchorsAcyclic, h.frozenKillSteps2, h.upWf⟩

/-- `sim_inv` once `hidden_pinned` holds again, with L7.2 supplied on its real body, the kit
    conjuncts `pmb_anchors_hidden`, `phi_fold_exists` (`Env.SimKitB`, `hk`)
    and the E2 family (`hkh`; its one producer, Reorg-PinDeadMutableBorrow
    `Env.SimInvariant.pinDeadMutBorrow`, supplies it explicitly). R27.26 §4, route (K). The stored
    landing clauses `hlo`, `hplo` default to the bridge (round m127I: formerly the old kits). -/
theorem Env.SimInvariantPending.toSimInvariantB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.SimInvariantPending D Δ Γ Ω) (hp : Ω.HiddenPinned Γ)
    (hp2 : Env.HiddenPinned2 Γ Ω) (hk : Env.SimKitB D Δ Γ Ω)
    (hkh : Env.SimKitH D Δ Γ [] Ω)
    (hlo : Env.LoansLandedOuter D Γ (Env.consAnonList [] Ω))
    (hplo : Env.PromiseLandedOuter D Γ (Env.consAnonList [] Ω))
    (hks : Env.SimKitKS D Δ Γ [] Ω)
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [] Ω))
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] Ω))
    (hnf : Env.OuterNFSyn_m349I Γ (Env.consAnonList [] Ω))
    (hmb : Env.OuterMbSyn_m353I Γ (Env.consAnonList [] Ω))
    (hrb : Env.RbHiddenEq (Env.consAnonList [] Ω))
    (hpin2V : Env.CurHiddenPinned2V Γ (Env.consAnonList [] Ω)) :
    Env.SimInvariant D Δ Γ [] Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, hp, h.pinnedLinks,
    Env.frozenKillStepsHeld_zero.mpr h.frozenKillSteps, h.outerRevealedCovered, h.anchorsContained,
    h.varFrozen, Env.HiddenPinned2W.ofReal hp2, h.anchorsAcyclic, h.frozenKillSteps2,
    hk.pmbAnchorsHidden, hk.phiFoldExists, hkh.outerProtForms, h.frozenKillSteps2.toH,
    Env.HeldHiddenWf.nil _, hplo, hlo, hks.outerProtKillForms,
    hks.fksViewKillProt, hks.outerProtKillFormsH, ⟨⟩, ⟨⟩,
    hfva, hou, hnf, hmb, hrb, h.upWf, hpin2V, Env.HeldHiddenPinned2V.nil _ _⟩

/-- `Env.SimInvariantPending.toSimInvariantB` with the stored landing clauses supplied (round
    m98I): the clauses of the frames below the current one (`hlo`, `hplo`) instead of the old kits. -/
theorem Env.SimInvariantPending.toSimInvariantBO_m98I {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (h : Env.SimInvariantPending D Δ Γ Ω) (hp : Ω.HiddenPinned Γ)
    (hp2 : Env.HiddenPinned2 Γ Ω) (hk : Env.SimKitB D Δ Γ Ω)
    (hkh : Env.SimKitH D Δ Γ [] Ω)
    (hlo : Env.LoansLandedOuter D Γ (Env.consAnonList [] Ω))
    (hplo : Env.PromiseLandedOuter D Γ (Env.consAnonList [] Ω))
    (hks : Env.SimKitKS D Δ Γ [] Ω)
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [] Ω))
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] Ω))
    (hnf : Env.OuterNFSyn_m349I Γ (Env.consAnonList [] Ω))
    (hmb : Env.OuterMbSyn_m353I Γ (Env.consAnonList [] Ω))
    (hrb : Env.RbHiddenEq (Env.consAnonList [] Ω))
    (hpin2V : Env.CurHiddenPinned2V Γ (Env.consAnonList [] Ω)) :
    Env.SimInvariant D Δ Γ [] Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, hp, h.pinnedLinks,
    Env.frozenKillStepsHeld_zero.mpr h.frozenKillSteps, h.outerRevealedCovered, h.anchorsContained,
    h.varFrozen, Env.HiddenPinned2W.ofReal hp2, h.anchorsAcyclic, h.frozenKillSteps2,
    hk.pmbAnchorsHidden, hk.phiFoldExists, hkh.outerProtForms, h.frozenKillSteps2.toH,
    Env.HeldHiddenWf.nil _, hplo, hlo, hks.outerProtKillForms, hks.fksViewKillProt,
    hks.outerProtKillFormsH, ⟨⟩, ⟨⟩, hfva, hou, hnf, hmb, hrb, h.upWf, hpin2V,
    Env.HeldHiddenPinned2V.nil _ _⟩

/-- `hidden_pinned` at the named bindings of the outer frames: a hidden initial lifetime of an outer
    named binding is protected (`Env.prot`). -/
def Env.OuterPinned (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ x v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings →
    Ω.hidden.toFinset ∩ v.initLfts ⊆ Env.prot Γ Ω

/-- In the stored form, the outer named bindings carry no hidden initial lifetime: they are
    frozen in `Γ`, which no hidden lifetime is a lifetime of. -/
theorem Env.OuterFramesFrozen.outerPinned {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterFramesFrozen Γ Ω) (hhw : Env.HiddenWf Γ Ω) : Env.OuterPinned Γ Ω := by
  intro x v hm a ha
  obtain ⟨hah, hai⟩ := Finset.mem_inter.mp ha
  have hfr := h x v hm (Finset.mem_union_right _ hai)
  have h' : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
    Finset.mem_inter.mpr ⟨hah, by simp [BC.LftCtx.lifetimes, hfr]⟩
  rw [hhw.2.1] at h'
  simp at h'

/-- **`outer_frozen` and `hidden_pinned` at the outer frames across a step** whose outer named
    bindings come from the source's with fewer lifetimes, keeping the anchor pairs and not adding
    hidden lifetimes, from `outer_frozen`, `hidden_wf` and `Env.OuterPinned` at the source: `frz`
    grows along the kept anchor pairs (`Env.frz_mono_of_anchors`), and so do the protected
    lifetimes (`Env.prot_mono_of_anchors`); a hidden lifetime of an outer binding is not in its BC
    view (`hidden_wf`). -/
theorem Env.OuterPinned.outerFacts {Γ : BC.LftCtx} {Ω Ω' : Env} (hpin : Env.OuterPinned Γ Ω)
    (hfz : Env.OuterFrozen Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hout : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.outFrames.bindings →
      ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
        v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts) :
    Env.OuterFrozen Γ Ω' ∧ Env.OuterPinned Γ Ω' := by
  refine ⟨fun x v' hm => ?_, fun x v' hm a hai => ?_⟩
  · obtain ⟨v, hv, hsub⟩ := hout x v' hm
    exact hsub.trans ((hfz x v hv).trans (Env.hctx_frozen_mono_of_anchors subset_rfl ha))
  · obtain ⟨hah, hai⟩ := Finset.mem_inter.mp hai
    obtain ⟨v, hv, hsub⟩ := hout x v' hm
    have hah₀ := hhid a (List.mem_toFinset.mp hah)
    have hvb := Env.mem_bindings_of_mem_outFrames hv
    rcases Finset.mem_union.mp (hsub (Finset.mem_union_right _ hai)) with hb | hb
    · have h' : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah₀, hb⟩
      rw [hhw.2.2.1 x v hvb] at h'
      simp at h'
    · exact Env.prot_mono_of_anchors subset_rfl ha
        (hpin x v hv (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah₀, hb⟩))

/-- `hidden_pinned` gives it at the outer frames. -/
theorem Env.HiddenPinned.outerPinned {Ω : Env} (hp : Ω.HiddenPinned Γ) : Env.OuterPinned Γ Ω :=
  fun x v hm => hp x v (Env.mem_bindings_of_mem_outFrames hm)

/-- **`hidden_pinned` with pins pending gives it at the outer frames**: the pending pins are all in
    the current frame. -/
theorem Env.HiddenPinnedPending.outerPinned {Ω : Env} (hp : Ω.HiddenPinnedPending Γ) :
    Env.OuterPinned Γ Ω := by
  intro x v hm a ha
  by_contra hap
  obtain ⟨hah, hai⟩ := Finset.mem_inter.mp ha
  obtain ⟨P, N, hread, hva, hN⟩ := Value.mem_initLfts_visible v hai
  rw [Env.outFrames_bindings] at hm
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  have hget : Ω.bindings[Ω.curFrame.bindings.length + j]? = some (.named x, v) := by
    rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right (Nat.le_add_right _ _)]
    simpa using hj
  have hr : EnvRead Ω ⟨Ω.curFrame.bindings.length + j, P⟩ N :=
    .base (by simp [Env.lookup, hget]) hread
  exact (hp _ N hr ⟨x, v, hget, hva⟩ a hN (List.mem_toFinset.mp hah) hap).1
    (Nat.le_add_right _ _)

/-- **`outer_frozen` and `hidden_pinned` at the outer frames across a step from a `sim_inv`
    source** (`Env.OuterPinned.outerFacts`). -/
theorem Env.SimInvariantNoP3.outerFacts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantNoP3 D Δ Γ [] Ω)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hout : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.outFrames.bindings →
      ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
        v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts) :
    Env.OuterFrozen Γ Ω' ∧ Env.OuterPinned Γ Ω' := by
  have hfz : Env.OuterFrozen Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen
  have hhw : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hpin : Ω.HiddenPinned Γ := by simpa only [Env.consAnonList_nil] using hinv.hiddenPinned
  exact hpin.outerPinned.outerFacts hfz hhw hhid ha hout

/-- `Env.SimInvariantNoP3.outerFacts` from a `sim_inv` state. -/
theorem Env.SimInvariant.outerFacts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hout : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.outFrames.bindings →
      ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
        v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts) :
    Env.OuterFrozen Γ Ω' ∧ Env.OuterPinned Γ Ω' :=
  hinv.toNoP3.outerFacts hhid ha hout

/-- **`hidden_pinned` up to the pending pins holds statelessly** (`reports/bc3-assess-fks-phase.md`
    §2.3): in a well-formed, valid environment satisfying `hidden_wf` and `hidden_pinned` at the
    outer frames (`Env.OuterPinned`), a visible node's hidden, unprotected own initial lifetime is
    that of a dead mutable borrow of the current frame. Outer frames: by `Env.OuterPinned`.
    Current frame: a hidden lifetime is live and unconstrained in
    `Γ ∪ {hidden(Ω), ∅}`, so every other head with it as initial lifetime shows it in its BC view
    (`Value.ownInitLfts_avoid`), which `hidden_wf` forbids. -/
theorem Env.HiddenPinnedPending.of_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω) (houter : Env.OuterPinned Γ Ω) : Ω.HiddenPinnedPending Γ := by
  intro π N hr hvis a ha hah hap
  refine Env.hiddenPinnedPending_of_wf_hctx (D := D) (Δ := Δ)
    (fun hr => ?_) (fun hr => ?_) hhw hup
    (fun x v hm => houter x v hm) π N hr hvis a ha hah hap
  · obtain ⟨Α, h⟩ := hwf.toWellFormed.wellFormed_read_hctx hr
    exact ⟨Α, true, h⟩
  · exact Value.AllValidLifetimes.hctx_iff.mpr (hwf.allLive_read hr)

/-- **The FKS-free part of `sim_inv`** (`reports/bc3-hcs-design-v17.md` R10.4): `sim_inv` with pins
    pending without `frozen_kill_steps` (v1 and v2). The retargeting steps WRAP and NORM keep it
    from itself (`Env.RetargetFacts.simInvariantCore`), so it serves both `sim_inv` and `sim_inv⁻`
    (`Env.SimInvariantPreWrap`). Proof-side. -/
structure Env.SimInvariantCore (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop where
  core : Env.CoreSimInvariant D Δ Γ [] Ω
  closedCycles : Env.ClosedCycles Ω
  borrowDepAcyclic : Ω.BorrowDepAcyclic
  hiddenWf : Env.HiddenWf Γ Ω
  hiddenPinnedPending : Ω.HiddenPinnedPending Γ
  pinnedLinks : Env.PinnedLinks D Δ Γ Ω
  outerRevealedCovered : Env.OuterRevealedCovered D Δ Γ Ω
  anchorsContained : Env.AnchorsContained Γ Ω
  varFrozen : Env.VarPayloadsFrozen Γ Ω
  anchorsAcyclic : Env.AnchorsAcyclicW Ω
  upWf : Env.UpWf Γ Ω

/-- The FKS-free part of `sim_inv` with pins pending. -/
theorem Env.SimInvariantPending.toCore {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariantPending D Δ Γ Ω) : Env.SimInvariantCore D Δ Γ Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, h.hiddenPinnedPending, h.pinnedLinks,
    h.outerRevealedCovered, h.anchorsContained, h.varFrozen, h.anchorsAcyclic, h.upWf⟩

/-- The FKS-free part of `sim_inv`. -/
theorem Env.SimInvariant.toCore {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) : Env.SimInvariantCore D Δ Γ Ω :=
  h.toPending.toCore

/-- `sim_inv` with pins pending from its FKS-free part and `frozen_kill_steps` (v1, v2). -/
theorem Env.SimInvariantCore.toPending {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariantCore D Δ Γ Ω) (h1 : Env.FrozenKillStepsV1 D Δ Γ Ω)
    (h2 : Env.FrozenKillSteps2W D Δ Γ 0 Ω) : Env.SimInvariantPending D Δ Γ Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, h.hiddenPinnedPending, h.pinnedLinks,
    h1, h.outerRevealedCovered, h.anchorsContained, h.varFrozen, h.anchorsAcyclic, h2, h.upWf⟩

end BorrowCheck.LLBCA

end
