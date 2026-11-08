module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.InitLfts

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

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
    initial lifetimes contain a hidden, unprotected (`Env.protW`) one is a dead mutable borrow of
    the current frame with that initial lifetime. -/
def Env.HiddenPinnedPending (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (N : Value), EnvRead Ω π N → Ω.VisiblePath π → ∀ a ∈ N.ownInitLfts,
    a ∈ Ω.hidden → a ∉ Env.protW Γ Ω →
      ¬ Ω.OutsideCurFrame π ∧
        ∃ (ℓ : LoanId) (τ_p_0 τ_p : BC.Value) (v_c : Value), N = .mutBorrow ℓ a none τ_p_0 τ_p v_c

/-- Policy P's pins before a retargeting are done: no dead mutable borrow with a hidden initial
    lifetime remains at a path of a named binding that `pins` admits (the pin paths,
    `Value.PinAlong`). -/
def Env.HiddenDeadPinned (pins : Value → PathElems → Prop) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value)
    (v_c : Value), Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → pins root π.projs →
    α₀ ∉ Ω.hidden

/-- `sim_inv` (no held values) with `hidden_pinned` replaced by `Env.HiddenPinnedPending`. -/
structure Env.SimInvariantPending (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop where
  core : Env.CoreSimInvariant D Δ Γ [] Ω
  closedCycles : Env.ClosedCycles Ω
  borrowDepAcyclic : Ω.BorrowDepAcyclic
  hiddenWf : Env.HiddenWf Γ Ω
  hiddenPinnedPending : Ω.HiddenPinnedPending Γ
  pinnedLinks : Env.PinnedLinks D Δ Γ Ω
  frozenKillSteps : Env.FrozenKillSteps D Δ Γ Ω
  outerRevealedCovered : Env.OuterRevealedCovered D Δ Γ Ω
  anchorsContained : Env.AnchorsContained Γ Ω

/-- A node contributes its own initial lifetimes to `init_lfts`. -/
theorem Value.ownInitLfts_subset_initLfts (N : Value) : N.ownInitLfts ⊆ N.initLfts := by
  intro a ha
  cases N with
  | mutBorrow => simpa [Value.ownInitLfts, Value.initLfts] using Or.inl ha
  | resBorrow => simpa [Value.ownInitLfts, Value.initLfts] using ha
  | resLoan =>
      simp only [Value.ownInitLfts] at ha
      simp only [Value.initLfts]
      exact Finset.mem_union_left _ ha
  | mutLoan | virtualMutLoan | shrBorrow | cyclicResBorrow | cyclicResLoan =>
      simpa [Value.ownInitLfts, Value.initLfts] using ha
  | _ => simp [Value.ownInitLfts] at ha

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

/-- `sim_inv` leaves no pin pending. -/
theorem Env.SimInvariant.toPending {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) : Env.SimInvariantPending D Δ Γ Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, Env.HiddenPinned.pending h.hiddenPinned,
    h.pinnedLinks, h.frozenKillSteps.1, h.outerRevealedCovered, h.anchorsContained⟩

/-- `sim_inv` once `hidden_pinned` holds again. -/
theorem Env.SimInvariantPending.toSimInvariant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.SimInvariantPending D Δ Γ Ω) (hp : Ω.HiddenPinned Γ) :
    Env.SimInvariant D Δ Γ [] Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, hp, h.pinnedLinks,
    Env.frozenKillStepsHeld_zero.mpr h.frozenKillSteps, h.outerRevealedCovered, h.anchorsContained⟩

/-- `outer_frozen` in `Γ^Ω` gives it in the stored `Γ` with the pins pending too: a lifetime of
    `frz(Γ, Ω)` is hidden, `hidden_wf` keeps the hidden lifetimes out of the BC views of the named
    bindings, and a visible hidden own initial lifetime lies in the current frame. -/
theorem Env.OuterFrozen.toStored_pending {Γ : BC.LftCtx} {Ω : Env} (h : Env.OuterFrozen Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) (hp : Ω.HiddenPinnedPending Γ) : Env.OuterFramesFrozen Γ Ω := by
  intro x v hm a ha
  rcases Finset.mem_union.mp (h x v hm ha) with hf | hf
  · exact hf
  · have hah : a ∈ Ω.hidden := List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω hf)
    exfalso
    rcases Finset.mem_union.mp ha with ha | ha
    · have hm' := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, ha⟩
      rw [hhw.2.2.1 x v (Env.mem_bindings_of_mem_outFrames hm)] at hm'
      exact Finset.notMem_empty a hm'
    · obtain ⟨P, N, hread, hva, hN⟩ := Value.mem_initLfts_visible v ha
      rw [Env.outFrames_bindings] at hm
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
      have hget : Ω.bindings[Ω.curFrame.bindings.length + j]? = some (.named x, v) := by
        rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right (Nat.le_add_right _ _)]
        simpa using hj
      have hr : EnvRead Ω ⟨Ω.curFrame.bindings.length + j, P⟩ N :=
        .base (by simp [Env.lookup, hget]) hread
      have hnp : a ∉ Env.protW Γ Ω := by
        rw [Env.protW_eq_empty]
        exact Finset.notMem_empty a
      exact (hp _ N hr ⟨x, v, hget, hva⟩ a hN hah hnp).1 (Nat.le_add_right _ _)

/-- The *outer frames are frozen* invariant in the stored `Γ`, pins pending
    (`Env.OuterFrozen.toStored_pending`). -/
theorem Env.SimInvariantPending.outerFrozenStored {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) :
    Env.OuterFramesFrozen Γ Ω := by
  have h := hinv.core.outerFrozen
  rw [Env.consAnonList_nil] at h
  exact h.toStored_pending hinv.hiddenWf hinv.hiddenPinnedPending

/-- `hidden_pinned` at the named bindings of the outer frames: a hidden initial lifetime of an outer
    named binding is protected (`Env.protW`). -/
def Env.OuterPinned (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ x v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings →
    Ω.hidden.toFinset ∩ v.initLfts ⊆ Env.protW Γ Ω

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

/-- **`outer_frozen` and `hidden_pinned` at the outer frames across a step from a `sim_inv`
    source** whose outer named bindings come from the source's with fewer lifetimes, keeping the
    anchor pairs and not adding hidden lifetimes: `frz` grows along the kept anchor pairs
    (`Env.frz_mono_of_anchors`), and so do the protected lifetimes (`Env.protW_mono_of_anchors`);
    a hidden lifetime of an outer binding is not in its BC view (`hidden_wf`). -/
theorem Env.SimInvariant.outerFacts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hout : ∀ x v', (BC.Binder.named x, v') ∈ Ω'.outFrames.bindings →
      ∃ v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings ∧
        v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts) :
    Env.OuterFrozen Γ Ω' ∧ Env.OuterPinned Γ Ω' := by
  have hfz : Env.OuterFrozen Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen
  have hhw : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hpin : Ω.HiddenPinned Γ := by simpa only [Env.consAnonList_nil] using hinv.hiddenPinned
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
    · exact Env.protW_mono_of_anchors subset_rfl ha
        (hpin x v hvb (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah₀, hb⟩))

/-- **`hidden_pinned` up to the pending pins holds statelessly** (`reports/bc3-assess-fks-phase.md`
    §2.3): in a well-formed, valid environment satisfying `hidden_wf` and `hidden_pinned` at the
    outer frames (`Env.OuterPinned`), a visible node's hidden, unprotected own initial lifetime is
    that of a dead mutable borrow of the current frame. Outer frames: by `Env.OuterPinned`.
    Current frame: a hidden lifetime is live and unconstrained in
    `Γ ∪ {hidden(Ω), ∅}`, so every other head with it as initial lifetime shows it in its BC view
    (`Value.ownInitLfts_avoid`), which `hidden_wf` forbids. -/
theorem Env.HiddenPinnedPending.of_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (houter : Env.OuterPinned Γ Ω) : Ω.HiddenPinnedPending Γ := by
  intro π N hr hvis a ha hah hap
  obtain ⟨x, root, hget, hva⟩ := hvis
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrr : Read root π.projs N := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hnotΓ : ∀ b ∈ Ω.hidden, b ∉ Γ.lifetimes := fun b hb h => by
    have h' : b ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hb, h⟩
    rw [hhw.2.1] at h'
    simp at h'
  have hcur : ¬ Ω.OutsideCurFrame π := by
    intro hout
    unfold Env.OutsideCurFrame at hout
    have hroot : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings := by
      have hget' := hget
      rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hget'
      rw [Env.outFrames_bindings]
      exact List.mem_of_getElem? hget'
    exact hap (houter x root hroot (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah,
      hrr.initLfts_subset hva (N.ownInitLfts_subset_initLfts ha)⟩))
  refine ⟨hcur, ?_⟩
  by_contra hne
  have hγl : ∀ γ ∈ Ω.hidden, γ ∈ (Γ.extend Ω.hidden []).live := fun γ hγ =>
    (BC.LftCtx.extend_nil_live Γ Ω.hidden γ).mpr (.inr hγ)
  have hc : ∀ γ ∈ Ω.hidden, ∀ c ∈ (Γ.extend Ω.hidden []).constraints,
      c.shorter ≠ c.longer → c.shorter ≠ γ ∧ c.longer ≠ γ := by
    intro γ hγ c hc₀ _
    have hcΓ := BC.LftCtx.mem_extend_nil_constraints.mp hc₀
    refine ⟨fun h => hnotΓ γ hγ ?_, fun h => hnotΓ γ hγ ?_⟩
    · subst h
      simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
        Finset.mem_image]
      exact .inr (.inl ⟨c, hcΓ, rfl⟩)
    · subst h
      simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
        Finset.mem_image]
      exact .inr (.inr ⟨c, hcΓ, rfl⟩)
  have hD := hwf.declsWf
  obtain ⟨Α', hNwf⟩ := (hwf.bindingsWf _ hmem).read hrr
  obtain ⟨hle, hge⟩ := BC.LftCtx.isolated_of_unconstrained hγl hc
  refine Value.ownInitLfts_avoid (H := []) hγl (by simp) hle (fun γ hγ b h => .inl (hge γ hγ b h))
    (by simp) hNwf (hwf.allLive_read hr) (fun b hb => ⟨fun hbh => ?_, by simp⟩)
    (fun ℓ α₀ τ_p_0 τ_p v he hα₀ => ?_) ha hah
  · have h : b ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hbh, Read.toBC_lifetimes_subset hrr hva hb⟩
    rw [hhw.2.2.1 x root hmem] at h
    simp at h
  · subst he
    have haα : a = α₀ := by simpa [Value.ownInitLfts] using ha
    subst haα
    exact hne ⟨ℓ, τ_p_0, τ_p, v, rfl⟩

end BorrowCheck.LLBCA

end
