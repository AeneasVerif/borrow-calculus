module

public import BorrowCheck.LLBCA.Proofs.Anchors
public import BorrowCheck.LLBCA.Proofs.ProtW

/-!
# Monotonicity of the frozen hidden lifetimes `frz(Γ, Ω)`

Proof-only (`reports/bc3-assess-stage7-risks.md` R1.4). `outer_frozen` (`Env.OuterFrozen`) reads
the outer named bindings in the frozen set of `Γ^Ω`, `Γ.frozen ∪ frz(Γ, Ω)`. A step that keeps
the outer frames keeps `outer_frozen` once that set does not shrink: `frz` grows with `Γ.frozen`
and along every step that keeps the hidden lifetimes and the anchor pairs it reaches
(`Env.frz_mono`). `Env.OuterFrozen.of_outFrames_le` packages the transport.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **`frz` is monotone** in the frozen lifetimes of `Γ` and along every change of the
    environment that keeps each lifetime of `frz(Γ, Ω)` hidden and each anchor pair into it. -/
theorem Env.frz_mono {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} (hfr : Γ.frozen ⊆ Γ'.frozen)
    (hh : ∀ η ∈ Env.frz Γ Ω, η ∈ Ω'.hidden)
    (ha : ∀ ζ η, (ζ, η) ∈ Ω.anchors → η ∈ Env.frz Γ Ω → (ζ, η) ∈ Ω'.anchors) :
    Env.frz Γ Ω ⊆ Env.frz Γ' Ω' := by
  intro η hη
  obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hη
  have hin : ∀ {b}, Relation.TransGen (Env.AnchorStep Ω) ζ b → b ∈ Env.frz Γ Ω :=
    fun h => Env.mem_reach.mpr ⟨ζ, hζ, h⟩
  have key : ∀ {b}, Relation.TransGen (Env.AnchorStep Ω) ζ b →
      Relation.TransGen (Env.AnchorStep Ω') ζ b := by
    intro b h
    induction h with
    | single hs =>
        exact .single ⟨ha _ _ hs.1 (hin (.single hs)), hh _ (hin (.single hs))⟩
    | tail hab hs ih =>
        exact .tail ih ⟨ha _ _ hs.1 (hin (.tail hab hs)), hh _ (hin (.tail hab hs))⟩
  exact Env.mem_reach.mpr ⟨ζ, hfr hζ, key hr⟩

/-- `frz` grows along a change of the environment keeping every hidden lifetime and every anchor
    pair. -/
theorem Env.frz_mono_of_sub {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} (hfr : Γ.frozen ⊆ Γ'.frozen)
    (hh : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden) (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.frz Γ Ω ⊆ Env.frz Γ' Ω' :=
  Env.frz_mono hfr (fun η hη => hh η (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω hη)))
    fun _ _ hp _ => ha _ hp

/-- `reach` grows with its origin and along a change of the environment keeping every anchor
    pair: every reached lifetime is the end of an anchor pair, hence hidden in the new environment
    too. -/
theorem Env.reach_mono_of_anchors {Ω Ω' : Env} {Z Z' : Finset Lifetime} (hZ : Z ⊆ Z')
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Ω.reach Z ⊆ Ω'.reach Z' := by
  intro η hη
  obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hη
  have step : ∀ {a b}, Env.AnchorStep Ω a b → Env.AnchorStep Ω' a b :=
    fun h => ⟨ha _ h.1, Env.mem_hidden_of_mem_anchors (ha _ h.1)⟩
  refine Env.mem_reach.mpr ⟨ζ, hZ hζ, ?_⟩
  clear hη
  induction hr with
  | single h => exact .single (step h)
  | tail _ h ih => exact .tail ih (step h)

/-- `frz` grows along a change of the environment keeping every anchor pair. -/
theorem Env.frz_mono_of_anchors {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} (hfr : Γ.frozen ⊆ Γ'.frozen)
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.frz Γ Ω ⊆ Env.frz Γ' Ω' :=
  Env.reach_mono_of_anchors hfr ha

/-- The protected lifetimes grow with the live lifetimes and along a change of the environment
    keeping every anchor pair (twin: `Env.reach_mono_of_anchors`; proved through `Env.prot`). -/
theorem Env.protW_mono_of_anchors {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} (hl : Γ.live ⊆ Γ'.live)
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.protW Γ Ω ⊆ Env.protW Γ' Ω' := by
  unfold Env.protW Env.prot
  exact Finset.inter_subset_inter (Env.reach_mono_of_anchors hl ha) subset_rfl

/-- The frozen lifetimes of `Γ^Ω` grow with those of `Γ` and with `frz`. -/
theorem Env.hctx_frozen_mono {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} (hfr : Γ.frozen ⊆ Γ'.frozen)
    (hfrz : Env.frz Γ Ω ⊆ Env.frz Γ' Ω') :
    (Env.hctx Γ Ω).frozen ⊆ (Env.hctx Γ' Ω').frozen :=
  Finset.union_subset_union hfr hfrz

/-- The frozen lifetimes of `Γ^Ω` along a change of the environment keeping every hidden lifetime
    and every anchor pair. -/
theorem Env.hctx_frozen_mono_of_sub {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (hfr : Γ.frozen ⊆ Γ'.frozen) (hh : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden)
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    (Env.hctx Γ Ω).frozen ⊆ (Env.hctx Γ' Ω').frozen :=
  Env.hctx_frozen_mono hfr (Env.frz_mono_of_sub hfr hh ha)

/-- The frozen lifetimes of `Γ^Ω` along a change of the environment keeping every anchor pair. -/
theorem Env.hctx_frozen_mono_of_anchors {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (hfr : Γ.frozen ⊆ Γ'.frozen) (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    (Env.hctx Γ Ω).frozen ⊆ (Env.hctx Γ' Ω').frozen :=
  Env.hctx_frozen_mono hfr (Env.frz_mono_of_anchors hfr ha)

/-- The frozen lifetimes of `Γ^Ω` along a change of the environment keeping `Γ^Ω`. -/
theorem Env.hctx_frozen_le_of_eq {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.hctx Γ Ω' = Env.hctx Γ Ω) : (Env.hctx Γ Ω).frozen ⊆ (Env.hctx Γ Ω').frozen := by
  rw [h]

/-- `outer_frozen` (in `Γ^Ω`) is the stored form in the context `Γ^Ω`. -/
theorem Env.OuterFrozen.stored {Γ : BC.LftCtx} {Ω : Env} (h : Env.OuterFrozen Γ Ω) :
    Env.OuterFramesFrozen (Env.hctx Γ Ω) Ω := h

/-- The stored form in a context whose frozen lifetimes are among those of `Γ'^Ω'` gives
    `outer_frozen` in `Γ'^Ω'`. -/
theorem Env.OuterFramesFrozen.toOuterFrozen {K Γ' : BC.LftCtx} {Ω' : Env}
    (h : Env.OuterFramesFrozen K Ω') (hle : K.frozen ⊆ (Env.hctx Γ' Ω').frozen) :
    Env.OuterFrozen Γ' Ω' :=
  fun x v hp => (h x v hp).trans hle

/-- **`outer_frozen` across a step keeping the outer frames**, once the frozen lifetimes of `Γ^Ω`
    do not shrink. -/
theorem Env.OuterFrozen.of_outFrames_le {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterFrozen Γ Ω) (hout : ∀ p ∈ Ω'.outFrames.bindings, p ∈ Ω.outFrames.bindings)
    (hle : (Env.hctx Γ Ω).frozen ⊆ (Env.hctx Γ' Ω').frozen) : Env.OuterFrozen Γ' Ω' :=
  (h.stored.of_outFrames hout).toOuterFrozen hle

end BorrowCheck.LLBCA

end
