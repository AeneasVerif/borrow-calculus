module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.InitLfts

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
    initial lifetimes contain a hidden one is a dead mutable borrow of the current frame with that
    initial lifetime. -/
def Env.HiddenPinnedPending (Ω : Env) : Prop :=
  ∀ (π : Path) (N : Value), EnvRead Ω π N → Ω.VisiblePath π → ∀ a ∈ N.ownInitLfts,
    a ∈ Ω.hidden →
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
  hiddenPinnedPending : Ω.HiddenPinnedPending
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
theorem Env.HiddenPinned.pending {Ω : Env} (hp : Ω.HiddenPinned) : Ω.HiddenPinnedPending := by
  intro π N hr hvis a ha hah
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
      rw [hp x root' (List.mem_of_getElem? hget)] at hin
      simp at hin

/-- **Once every pending pin is done, `hidden_pinned` holds.** -/
theorem Env.HiddenPinnedPending.hiddenPinned {Ω : Env} (hp : Ω.HiddenPinnedPending)
    (hdone : Env.DeadVisiblePinned Ω.hidden Ω) : Ω.HiddenPinned := by
  intro x v hmem
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨hah, hai⟩ := Finset.mem_inter.mp ha
  have hah : a ∈ Ω.hidden := List.mem_toFinset.mp hah
  obtain ⟨P, N, hread, hva, hN⟩ := Value.mem_initLfts_visible v hai
  obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp hmem
  have hr : EnvRead Ω ⟨i, P⟩ N := .base (by simp [Env.lookup, hget]) hread
  have hvis : Ω.VisiblePath ⟨i, P⟩ := ⟨x, v, hget, hva⟩
  obtain ⟨hcur, ℓ, τ_p_0, τ_p, v_c, rfl⟩ := hp _ N hr hvis a hN hah
  exact hdone _ ℓ a τ_p_0 τ_p v_c hr hvis hcur hah

/-- `sim_inv` leaves no pin pending. -/
theorem Env.SimInvariant.toPending {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) : Env.SimInvariantPending D Δ Γ Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, Env.HiddenPinned.pending h.hiddenPinned,
    h.pinnedLinks, h.frozenKillSteps.1, h.outerRevealedCovered, h.anchorsContained⟩

/-- `sim_inv` once `hidden_pinned` holds again. -/
theorem Env.SimInvariantPending.toSimInvariant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.SimInvariantPending D Δ Γ Ω) (hp : Ω.HiddenPinned) :
    Env.SimInvariant D Δ Γ [] Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, hp, h.pinnedLinks,
    Env.frozenKillStepsHeld_zero.mpr h.frozenKillSteps, h.outerRevealedCovered, h.anchorsContained⟩

/-- **`hidden_pinned` up to the pending pins holds statelessly** (`reports/bc3-assess-fks-phase.md`
    §2.3): in a well-formed, valid environment satisfying `hidden_wf` and `outer_frozen`, a
    visible node's hidden own initial lifetime is that of a dead mutable borrow of the current
    frame. Outer frames: their initial lifetimes are frozen, hence lifetimes of `Γ`, which no
    hidden lifetime is. Current frame: a hidden lifetime is live and unconstrained in
    `Γ ∪ {hidden(Ω), ∅}`, so every other head with it as initial lifetime shows it in its BC view
    (`Value.ownInitLfts_avoid`), which `hidden_wf` forbids. -/
theorem Env.HiddenPinnedPending.of_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hfrozen : Env.OuterFramesFrozen Γ Ω) : Ω.HiddenPinnedPending := by
  intro π N hr hvis a ha hah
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
    have hfr := hfrozen x root hroot
      (Finset.mem_union_right _ (hrr.initLfts_subset hva (N.ownInitLfts_subset_initLfts ha)))
    exact hnotΓ a hah (by simp [BC.LftCtx.lifetimes, hfr])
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
  refine Value.ownInitLfts_avoid hγl hc hNwf (hwf.allLive_read hr) (fun b hb hbh => ?_)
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
