module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.FnPtrEnd
public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Move.Moveable

/-!
# The visible-anchor collapse of Eval-CallPtr (`reports/bc3-hcs-design-v16.md` §5.6, P26)

Eval-CallPtr instantiates the type arguments `τ⃗_j` of the held function pointer through a
visible-anchor collapse `ρ` (LLBCα change L6): `replace_dead(Γ_0, γ, ρ(τ_j))`. This file defines
the equivalences `η ≡ ρ(η)` that make `ρ` a collapse of equivalent lifetimes (`LftSubstCompat`)
and shows that a collapse exists; lemma FPB itself, in `Γ^Ω`, is
`Value.WellFormed.fnPtr_collapse_hctx` (`FnPtrCollapseHctx`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

/-- `Ξ` extended by the equivalences `η ≡ ρ(η)` for the moved lifetimes `η ∈ X`. -/
noncomputable def BC.LftCtx.withCollapse (Ξ : BC.LftCtx) (X : List Lifetime)
    (ρ : Lifetime → Lifetime) (hX : ∀ η ∈ X, ρ η ≠ η → η ∈ Ξ.live)
    (hρ : ∀ η ∈ X, ρ η ≠ η → ρ η ∈ Ξ.live) : BC.LftCtx where
  live := Ξ.live
  frozen := Ξ.frozen
  constraints := Ξ.constraints ∪ (X.toFinset.filter (fun η => ρ η ≠ η)).biUnion
    (fun η => {⟨η, ρ η⟩, ⟨ρ η, η⟩})
  frozenLive := Ξ.frozenLive
  liveValid := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact Ξ.liveValid c hc
    · obtain ⟨η, hη, hc⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨hηX, hne⟩ := Finset.mem_filter.mp hη
      have hηX := List.mem_toFinset.mp hηX
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ⟨hX η hηX hne, hρ η hηX hne⟩
      · rw [Finset.mem_singleton.mp hc]
        exact ⟨hρ η hηX hne, hX η hηX hne⟩

theorem BC.LftCtx.withCollapse_le {Ξ : BC.LftCtx} {X : List Lifetime}
    {ρ : Lifetime → Lifetime} {hX hρ} {η : Lifetime} (hηX : η ∈ X) (hne : ρ η ≠ η) :
    BC.LftLe (BC.LftCtx.withCollapse Ξ X ρ hX hρ) (some η) (some (ρ η)) ∧
      BC.LftLe (BC.LftCtx.withCollapse Ξ X ρ hX hρ) (some (ρ η)) (some η) := by
  have hmem : η ∈ (X.toFinset.filter (fun η => ρ η ≠ η)) :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hηX, hne⟩
  refine ⟨.assum (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨η, hmem, ?_⟩)),
    .assum (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨η, hmem, ?_⟩))⟩
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- `ρ` identifies only equivalent lifetimes of `Ξ` extended by the equivalences. -/
theorem BC.LftCtx.withCollapse_compat {Ξ : BC.LftCtx} {X : List Lifetime}
    {ρ : Lifetime → Lifetime} {hX hρ} (hmv : ∀ η, ρ η ≠ η → η ∈ X) :
    LftSubstCompat ρ (BC.LftCtx.withCollapse Ξ X ρ hX hρ) where
  live := by
    intro a b hab hb
    change b ∈ Ξ.live at hb
    change a ∈ Ξ.live
    by_cases ha : ρ a = a
    · by_cases hbm : ρ b = b
      · rw [← ha, hab, hbm]
        exact hb
      · rw [← ha, hab]
        exact hρ b (hmv b hbm) hbm
    · exact hX a (hmv a ha) ha
  lftLe := by
    intro a b hab
    have up : ∀ x, BC.LftLe (BC.LftCtx.withCollapse Ξ X ρ hX hρ) (some x) (some (ρ x)) := by
      intro x
      by_cases hx : ρ x = x
      · exact .reflOld (by rw [hx])
      · exact (BC.LftCtx.withCollapse_le (hmv x hx) hx).1
    have down : ∀ x, BC.LftLe (BC.LftCtx.withCollapse Ξ X ρ hX hρ) (some (ρ x)) (some x) := by
      intro x
      by_cases hx : ρ x = x
      · exact .reflOld (by rw [hx])
      · exact (BC.LftCtx.withCollapse_le (hmv x hx) hx).2
    exact .trans (up a) (hab ▸ down b)

/-- The lifetime a fold anchor relates its anchor to is hidden. -/
theorem Env.AnchorPair.mem_hidden {Ω : Env} {ζ η : Lifetime} (h : Env.AnchorPair Ω ζ η) :
    η ∈ Ω.hidden := by
  obtain ⟨π, T, n, αs, τs, vs, ηs, φ, hr, hη⟩ := h
  exact EnvRead.hidden_subset hr η (by simp [Value.hidden, hη])

theorem Env.anchorReach_mem_hidden {Ω : Env} {ζ η : Lifetime}
    (h : Relation.TransGen (Env.AnchorPair Ω) ζ η) : η ∈ Ω.hidden := by
  cases h with
  | single h => exact h.mem_hidden
  | tail _ h => exact h.mem_hidden

/-- **A visible-anchor collapse exists** when no live lifetime is hidden: a lifetime reached from
    a live lifetime is sent to one of them, every other lifetime to itself. It moves only hidden
    lifetimes, onto live ones. -/
theorem Env.visibleAnchorCollapse_exists {Γ : BC.LftCtx} {Ω : Env}
    (hΓ : ∀ x ∈ Γ.live, x ∉ Ω.hidden) :
    ∃ ρ, Env.VisibleAnchorCollapse ρ Γ Ω ∧ (∀ η, ρ η ≠ η → η ∈ Ω.hidden) ∧
      ∀ η, ρ η ≠ η → ρ η ∈ Γ.live := by
  refine ⟨fun η => if h : ∃ ζ ∈ Γ.live, Relation.TransGen (Env.AnchorPair Ω) ζ η then
    h.choose else η, fun η => ⟨fun h => ?_, fun h => ?_⟩, fun η hne => ?_, fun η hne => ?_⟩
  · simp only [dif_pos h]
    obtain ⟨hl, hr⟩ := h.choose_spec
    exact ⟨hl, hΓ _ hl, hr⟩
  · simp only [dif_neg h]
  · by_cases h : ∃ ζ ∈ Γ.live, Relation.TransGen (Env.AnchorPair Ω) ζ η
    · exact Env.anchorReach_mem_hidden h.choose_spec.2
    · simp only [dif_neg h, ne_eq, not_true_eq_false] at hne
  · by_cases h : ∃ ζ ∈ Γ.live, Relation.TransGen (Env.AnchorPair Ω) ζ η
    · simp only [dif_pos h]
      exact h.choose_spec.1
    · simp only [dif_neg h, ne_eq, not_true_eq_false] at hne

end BorrowCheck.LLBCA

end
