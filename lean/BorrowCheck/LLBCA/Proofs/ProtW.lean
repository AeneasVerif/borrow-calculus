module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Anchors

/-!
# The protected lifetimes `Env.prot Γ Ω` and anchor chains `Env.chain Ω α₀`

Proof-only. `hidden_pinned` and `frozen_kill_steps` read the protected hidden lifetimes and the
anchor chains through `Env.prot` and `Env.chain`; the lemmas below are their basic facts.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- The protected lifetimes are hidden (twin: `Env.reach` filters `hidden(Ω)`). -/
theorem Env.prot_subset_hidden (Γ : LftCtx) (Ω : Env) : Env.prot Γ Ω ⊆ Ω.hidden.toFinset := by
  exact Env.reach_subset_hidden Ω Γ.live

/-- The anchor chain of `α₀` is hidden (twin: `Env.chain` filters `hidden(Ω)`). -/
theorem Env.chain_subset_hidden (Ω : Env) (α₀ : Lifetime) :
    Env.chain Ω α₀ ⊆ Ω.hidden.toFinset := by
  classical
  unfold Env.chain
  exact Finset.filter_subset _ _

/-- The protected lifetimes are among `prot(Γ, Ω)` (`subset_rfl`). -/
theorem Env.prot_subset_prot (Γ : LftCtx) (Ω : Env) : Env.prot Γ Ω ⊆ Env.prot Γ Ω := by
  rfl

/-- The protected lifetimes grow with the live lifetimes (twin: `Env.reach_mono`; proved through `Env.prot`). -/
theorem Env.prot_mono {Γ Γ' : LftCtx} (Ω : Env) (h : Γ.live ⊆ Γ'.live) :
    Env.prot Γ Ω ⊆ Env.prot Γ' Ω := by
  exact Env.reach_mono h

/-- The protected lifetimes only depend on the live lifetimes, the hidden lifetimes and the
    anchor pairs (twin: `Env.prot` is `Env.reach` of `Γ.live`, read off `hidden(Ω)` and
    `anchors(Ω)`). -/
theorem Env.prot_congr {Γ Γ' : LftCtx} {Ω Ω' : Env} (hl : Γ.live = Γ'.live)
    (hh : Ω.hidden = Ω'.hidden) (ha : Ω.anchors = Ω'.anchors) :
    Env.prot Γ Ω = Env.prot Γ' Ω' := by
  unfold Env.prot Env.reach Env.Reaches Env.AnchorStep
  rw [hl, hh, ha]

/-- The anchor chains only depend on the hidden lifetimes and the anchor pairs (twin: `Env.chain`
    is read off `hidden(Ω)` and `anchors(Ω)`). -/
theorem Env.chain_congr {Ω Ω' : Env} (hh : Ω.hidden = Ω'.hidden) (ha : Ω.anchors = Ω'.anchors)
    (α₀ : Lifetime) : Env.chain Ω α₀ = Env.chain Ω' α₀ := by
  unfold Env.chain Env.ChainStep
  rw [hh, ha]

/-- `hidden_pinned` survives a growth of the live lifetimes (body-independent, through
    `Env.prot_mono`). -/
theorem Env.HiddenPinned.mono_live {Γ Γ' : LftCtx} {Ω : Env} (h : Env.HiddenPinned Γ Ω)
    (hl : Γ.live ⊆ Γ'.live) : Env.HiddenPinned Γ' Ω :=
  fun x v hm => (h x v hm).trans (Env.prot_mono Ω hl)

/-- A path inside a folded value hiding `α₀` is inside a folded value hiding `α₀` or a lifetime of
    its anchor chain (body-independent). -/
theorem Env.InsideFoldedHiding.chain {Ω : Env} {π : Path} {α₀ : Lifetime}
    (h : Ω.InsideFoldedHiding π α₀) : Ω.InsideFoldedHidingChain π α₀ := by
  obtain ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hm⟩ := h
  exact ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, .inl hm⟩

open Classical in
/-- The anchor chain of a lifetime that is not hidden is empty (body-independent: `Env.chain`
    reaches `α₀` along an anchor pair, whose target is hidden). -/
theorem Env.chain_eq_empty_of_not_hidden {Ω : Env} {α₀ : Lifetime} (h : α₀ ∉ Ω.hidden) :
    Env.chain Ω α₀ = ∅ := by
  have htgt : ∀ {a b}, Relation.TransGen (Env.ChainStep Ω) a b → b ∈ Ω.hidden := by
    intro a b hab
    cases hab with
    | single h => exact Env.mem_hidden_of_mem_anchors h.1
    | tail _ h => exact Env.mem_hidden_of_mem_anchors h.1
  exact Finset.eq_empty_of_forall_notMem fun ζ hζ => h (htgt (Finset.mem_filter.mp hζ).2)

/-- For a lifetime that is not hidden, the chain exemption is the exemption of
    `Env.InsideFoldedHiding` (body-independent). -/
theorem Env.InsideFoldedHidingChain.of_not_hidden {Ω : Env} {π : Path} {α₀ : Lifetime}
    (h : α₀ ∉ Ω.hidden) (hc : Ω.InsideFoldedHidingChain π α₀) : Ω.InsideFoldedHiding π α₀ := by
  obtain ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hm⟩ := hc
  refine ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, ?_⟩
  rcases hm with hm | ⟨η, -, hη⟩
  · exact hm
  · rw [Env.chain_eq_empty_of_not_hidden h] at hη
    exact absurd hη (Finset.notMem_empty η)

end BorrowCheck.LLBCA

end
