module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PinsPending
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden

/-!
# `sim_inv` before the post-phase eager ⊥-wrap, over a pending set

Design v17, Revision 10, R10.4 (`sim_inv⁻`). After Reorg-EndLifetimes only the live form of
`frozen_kill_steps` fails, at the live tracked borrows inside a folded value not hiding their
initial lifetime whose region is `⊥` (TC-L). The wrap walk (`Env.postPhaseWrap`) carries `sim_inv`
with pins pending (`Env.SimInvariantPending`) whose `frozen_kill_steps` holds in full outside a
pending set `S` of borrow positions and in its pre-wrap form (`Env.FrozenKillStepsPreWrap`) at
`S`; each wrap removes the wrapped borrow from `S`, and at `S = ∅` the carried invariant is
`Env.SimInvariantPending` (`Env.SimInvariantPreWrap.toPending`). FKS v2 (R10.4's
`FrozenKillSteps2PreWrap`) is not carried in pre-wrap form: its body is FKS v1 and two deltas
(`Env.FrozenKillStepsV2.of_v1`), the live form of a hidden-class borrow at a revealable path and the
outer-view conjunct (`Env.FksV2Deltas`), which are supplied at the end of the walk.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **`frozen_kill_steps` before the wrap, over a pending set `S`** (R10.4): `Env.FrozenKillStepsV1`
    with the live form of a borrow inside a folded value not hiding its initial lifetime required
    only at positions outside `S`. -/
def Env.FrozenKillStepsPreWrapAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (S : Set Path)
    (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
    (¬ Ω.InsideFoldedHidingChain π_b α₀) →
    (α = none ∨ (Ω.InsideFoldedNotHiding π_b α₀ ∧ π_b ∉ S) →
      HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p)

/-- **The pending set of the wrap**: the positions of the tracked borrows inside a folded value not
    hiding their initial lifetime whose live form fails. -/
def Env.wrapPending (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Set Path :=
  {π_b | ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ Ω.InsideFoldedNotHiding π_b α₀ ∧
      ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p}

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}

/-- With no pending position, the pre-wrap form is `frozen_kill_steps` (v1). -/
theorem Env.FrozenKillStepsPreWrapAt.toV1 (h : Env.FrozenKillStepsPreWrapAt D Δ Γ ∅ Ω) :
    Env.FrozenKillStepsV1 D Δ Γ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hp
  obtain ⟨hl, hk⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hp
  refine ⟨fun hc => hl ?_, hk⟩
  rcases hc with hc | hc
  · exact .inl hc
  · exact .inr ⟨hc, Set.notMem_empty π_b⟩

/-- A larger pending set weakens the pre-wrap form. -/
theorem Env.FrozenKillStepsPreWrapAt.mono {S S' : Set Path} (hS : S ⊆ S')
    (h : Env.FrozenKillStepsPreWrapAt D Δ Γ S Ω) : Env.FrozenKillStepsPreWrapAt D Δ Γ S' Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hp
  obtain ⟨hl, hk⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hp
  refine ⟨fun hc => hl ?_, hk⟩
  rcases hc with hc | hc
  · exact .inl hc
  · exact .inr ⟨hc.1, fun hm => hc.2 (hS hm)⟩

/-- The pre-wrap form over any pending set gives `Env.FrozenKillStepsPreWrap`. -/
theorem Env.FrozenKillStepsPreWrapAt.preWrap {S : Set Path}
    (h : Env.FrozenKillStepsPreWrapAt D Δ Γ S Ω) : Env.FrozenKillStepsPreWrap D Δ Γ Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hp =>
    (h π_b ℓ α₀ α τ_p_0 τ_p w hp).imp (fun h₁ ha => h₁ (.inl ha)) id

/-- **The start of the wrap**: `Env.FrozenKillStepsPreWrap` (the exit of the phase,
    `Env.FrozenKillStepsPreWrap.reorgEnd_exit`) is the pre-wrap form over `Env.wrapPending`. -/
theorem Env.FrozenKillStepsPreWrap.pendingAt (h : Env.FrozenKillStepsPreWrap D Δ Γ Ω) :
    Env.FrozenKillStepsPreWrapAt D Δ Γ (Env.wrapPending D Δ Γ Ω) Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hp
  obtain ⟨hl, hk⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hp
  refine ⟨fun hc => ?_, hk⟩
  rcases hc with hc | ⟨hin, hS⟩
  · exact hl hc
  · by_contra hn
    exact hS ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hp.1, hin, hn⟩

end

/-- **`sim_inv⁻`** (R10.4): `Env.SimInvariantPending` with `frozen_kill_steps` (v1) in its pre-wrap
    form over the pending set `S`, and without FKS v2 (its deltas over v1, `Env.FksV2Deltas`, are
    supplied at the end of the walk, `Env.SimInvariantPreWrap.toPending`). -/
structure Env.SimInvariantPreWrap (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (S : Set Path)
    (Ω : Env) : Prop where
  core : Env.CoreSimInvariant D Δ Γ [] Ω
  closedCycles : Env.ClosedCycles Ω
  borrowDepAcyclic : Ω.BorrowDepAcyclic
  hiddenWf : Env.HiddenWf Γ Ω
  hiddenPinnedPending : Ω.HiddenPinnedPending Γ
  pinnedLinks : Env.PinnedLinks D Δ Γ Ω
  frozenKillStepsPre : Env.FrozenKillStepsPreWrapAt D Δ Γ S Ω
  outerRevealedCovered : Env.OuterRevealedCovered D Δ Γ Ω
  anchorsContained : Env.AnchorsContained Γ Ω
  varFrozen : Env.VarPayloadsFrozen Γ Ω
  anchorsAcyclic : Env.AnchorsAcyclicW Ω
  upWf : Env.UpWf Γ Ω

/-- **The FKS v2 deltas** over FKS v1 (`Env.FrozenKillStepsV2.of_v1`): (R) the live form of a
    live hidden-class borrow at a revealable path, and (O) the outer-view conjunct. -/
def Env.FksV2Deltas (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  (∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    Ω.RevealablePath π_b → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
  (∀ (π_b : Path) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    Ω.OutsideCurFrame π_b ∧ α₀ ∉ Ω.hidden.toFinset ∧ α ∉ Ω.hidden.toFinset ∧
    (α ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p)

/-- FKS v2 with no held value (`Env.FrozenKillStepsHeld2` at `0`) from FKS v1 and the v2
    deltas. -/
theorem Env.FksV2Deltas.held2 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h2 : Env.FksV2Deltas D Δ Γ Ω) (h1 : Env.FrozenKillStepsV1 D Δ Γ Ω) :
    Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := by
  refine ⟨Env.FrozenKillStepsV2.of_v1 h1 h2.1 h2.2, fun π_b _ _ _ _ _ _ _ _ _ hi => ?_⟩
  rcases hi with hi | ⟨-, ⟨_, hlt, -⟩⟩
  · exact absurd hi Env.not_insideFoldedNotHidingHeld_zero
  · exact absurd hlt (Nat.not_lt_zero _)

/-- **The end of the wrap walk**: with no pending position, `sim_inv⁻` and the FKS v2 deltas are
    `sim_inv` with pins pending. -/
theorem Env.SimInvariantPreWrap.toPending {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.SimInvariantPreWrap D Δ Γ ∅ Ω) (h2 : Env.FksV2Deltas D Δ Γ Ω) :
    Env.SimInvariantPending D Δ Γ Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, h.hiddenPinnedPending, h.pinnedLinks,
    h.frozenKillStepsPre.toV1, h.outerRevealedCovered, h.anchorsContained, h.varFrozen,
    h.anchorsAcyclic, Env.FrozenKillSteps2W.ofReal (h2.held2 h.frozenKillStepsPre.toV1), h.upWf⟩

/-- `sim_inv` with pins pending is `sim_inv⁻` over any pending set. -/
theorem Env.SimInvariantPending.preWrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.SimInvariantPending D Δ Γ Ω) (S : Set Path) :
    Env.SimInvariantPreWrap D Δ Γ S Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, h.hiddenPinnedPending, h.pinnedLinks,
    (show Env.FrozenKillStepsPreWrapAt D Δ Γ ∅ Ω from fun π_b ℓ α₀ α τ_p_0 τ_p w hp =>
      (h.frozenKillSteps π_b ℓ α₀ α τ_p_0 τ_p w hp).imp
        (fun h₁ hc => h₁ (hc.imp id fun hc' => hc'.1)) id).mono (Set.empty_subset S),
    h.outerRevealedCovered, h.anchorsContained, h.varFrozen, h.anchorsAcyclic, h.upWf⟩

/-- `RetargetedBindings.simInvariantPending_of_permissiveV` before the wrap: a retargeting from a
    permissive source re-establishes `sim_inv⁻` over `S` from the pre-wrap form of
    `frozen_kill_steps` over `S` in the target. The strict well-formedness of `core` comes from
    the retargeting (`RetargetedBindings.coreFacts_of_shrink`), not from the source's mode. -/
theorem RetargetedBindings.simInvariantPreWrap_of_permissive {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {S : Set Path}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hdrop : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hhidden' : Env.HiddenWf Γ Ω')
    (hfrozen : Env.OuterFrozen Γ Ω') (hanch : Env.OuterAnchStoredP_m155I Γ Ω')
    (hpinned : Env.OuterPinned Γ Ω')
    (hpl : Env.PinnedLinks D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrapAt D Δ Γ S Ω')
    (horc : Env.OuterRevealedCovered D Δ Γ Ω')
    (hah : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsHidden)
    (hac : Env.AnchorsContained Γ Ω)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hval : Env.AllValidLifetimes Γ Ω')
    (hvf : Env.VarPayloadsFrozen Γ Ω) (haa : Env.AnchorsAcyclic Ω)
    (hup' : Env.UpWf Γ Ω') (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimInvariantPreWrap D Δ Γ S Ω' := by
  obtain ⟨hcore, hclosed', hacyc', hhidden''⟩ :=
    hbindings.coreFacts_of_shrink hD hwf hdrop hclosed hacyc hval hhidden' hfrozen hanch hu
  exact ⟨hcore, hclosed', hacyc', hhidden'',
    Env.HiddenPinnedPending.of_wf hcore.wellFormedAndLive hhidden'' hup' hpinned,
    hbindings.pinnedLinks hD hwf hpl hu, hfks, horc,
    hbindings.anchorsContained (fun a ha => (hhid a).mp ha) hah hac (by rw [hu]),
    by simpa [Env.consAnonList] using hbindings.varFrozen hvf,
    Env.AnchorsAcyclicW.ofReal (haa.of_anchors_eq hbindings.anchors_eq), hup'⟩

/-- The lifetimes of the other variants of a set of variants are lifetimes of its BC view (a
    local copy of `Value.lifetimes_variants_set_none_subset_toBC`, `Environment/VariantsValid.lean`,
    which this module does not import). -/
private theorem Value.lifetimes_variants_set_none_subset_toBC_wp {T : String} {n : Nat}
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
private theorem Env.VariantsValid.of_hidden_wp {Γ : BC.LftCtx} {Ω : Env}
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
    (Value.lifetimes_variants_set_none_subset_toBC_wp ha)
  rcases Finset.mem_union.mp hlive with h | h
  · exact h
  · have hmem : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes := Finset.mem_inter.mpr ⟨h, hbc⟩
    rw [h3 x v hv] at hmem
    simp at hmem

/-- **The start of the wrap walk** (R10.4, Round 68 task 1). The lifetime-ending phase exits at the
    *permissive* mode, but the wrap starts after the closing drop of the hidden shared loans at
    `∅`, and that drop lands at the *strict* mode (`Env.dropDeadHidden_retargets`,
    `RetargetedBindings.coreFacts_of_shrink`). So the walk's start state is `sim_inv⁻` over the
    pending set `Env.wrapPending`, `core` (strict well-formedness) included, from the phase exit's
    pre-wrap `frozen_kill_steps` (`Env.FrozenKillStepsPreWrap.reorgEnd_exit`). -/
theorem Env.dropDeadHidden_simPreWrap {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hdrop : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hhidden : Env.HiddenWf Γ Ω)
    (hfrozen : Env.OuterFrozen Γ Ω) (hanch : Env.OuterAnchStoredP_m155I Γ Ω)
    (hpinned : Env.OuterPinned Γ Ω)
    (hpl : Env.PinnedLinks D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω.dropDeadHidden)
    (horc : Env.OuterRevealedCovered D Δ Γ Ω.dropDeadHidden)
    (hac : Env.AnchorsContained Γ Ω) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (haa : Env.AnchorsAcyclic Ω) (hup : Env.UpWf Γ Ω) :
    Reorg D Δ Γ Ω Γ Ω.dropDeadHidden ∧
      Env.SimInvariantPreWrap D Δ Γ (Env.wrapPending D Δ Γ Ω.dropDeadHidden) Ω.dropDeadHidden ∧
      Ω.dropDeadHidden.toBC = Ω.toBC := by
  have hbindings := Env.dropDeadHidden_retargets hwf
  have hh := Env.hidden_dropDeadHidden Ω
  exact ⟨Reorg.single (DirectReorg.subtype rfl
      (hbindings.envSubtype (Env.frames_dropDeadHidden Ω).symm)
      (Env.AllValidLifetimes.dropDeadHidden hwf.allLive)
      (Env.VariantsValid.of_hidden_wp (Env.AllValidLifetimes.dropDeadHidden hwf.allLive)
        hhidden.dropDeadHidden.2.2.1)),
    RetargetedBindings.simInvariantPreWrap_of_permissive hD hwf hdrop hclosed hacyc
      (fun a => by rw [hh]) hhidden.dropDeadHidden hfrozen.dropDeadHidden
      hanch.dropDeadHidden_m151D
      hpinned.dropDeadHidden hpl hfks.pendingAt horc hhidden.2.2.2 hac hbindings
      (Env.AllValidLifetimes.dropDeadHidden hwf.allLive) hvf haa hup.dropDeadHidden,
    Env.toBC_dropDeadHidden Ω⟩

end BorrowCheck.LLBCA

end
