module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Anchors

/-!
# The protected lifetimes `Env.protW Γ Ω` and anchor chains `Env.chainW Ω α₀`

Proof-only. `hidden_pinned` and `frozen_kill_steps` read the protected hidden lifetimes and the
anchor chains through `Env.protW` and `Env.chainW`, which are irreducible: the proofs read them
through the lemmas below. Each lemma also holds of `Env.prot` / `Env.chain`; its docstring names
that twin. `Env.protW_eq_empty`, `Env.chainW_eq_empty` and the `…iff_pre` bridges expose the empty
bodies; a proof that uses them depends on the bodies.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- The body of `Env.protW`. -/
theorem Env.protW_eq_empty (Γ : LftCtx) (Ω : Env) : Env.protW Γ Ω = ∅ := by
  unfold Env.protW
  exact Finset.inter_empty _

/-- The body of `Env.chainW`. -/
theorem Env.chainW_eq_empty (Ω : Env) (α₀ : Lifetime) : Env.chainW Ω α₀ = ∅ := by
  unfold Env.chainW
  exact Finset.inter_empty _

/-- The protected lifetimes are hidden (twin: `Env.reach` filters `hidden(Ω)`). -/
theorem Env.protW_subset_hidden (Γ : LftCtx) (Ω : Env) : Env.protW Γ Ω ⊆ Ω.hidden.toFinset := by
  rw [Env.protW_eq_empty]
  exact Finset.empty_subset _

/-- No lifetime is protected. Read off the body of `Env.protW`. -/
theorem Env.notMem_protW (Γ : LftCtx) (Ω : Env) (a : Lifetime) : a ∉ Env.protW Γ Ω := by
  rw [Env.protW_eq_empty]
  exact Finset.notMem_empty a

/-- The anchor chain of `α₀` is hidden (twin: `Env.chain` filters `hidden(Ω)`). -/
theorem Env.chainW_subset_hidden (Ω : Env) (α₀ : Lifetime) :
    Env.chainW Ω α₀ ⊆ Ω.hidden.toFinset := by
  rw [Env.chainW_eq_empty]
  exact Finset.empty_subset _

/-- The protected lifetimes grow with the live lifetimes (twin: `Env.reach_mono`; proved through `Env.prot`). -/
theorem Env.protW_mono {Γ Γ' : LftCtx} (Ω : Env) (h : Γ.live ⊆ Γ'.live) :
    Env.protW Γ Ω ⊆ Env.protW Γ' Ω := by
  unfold Env.protW Env.prot
  exact Finset.inter_subset_inter (Env.reach_mono h) subset_rfl

/-- The protected lifetimes only depend on the live lifetimes, the hidden lifetimes and the
    anchor pairs (twin: `Env.prot` is `Env.reach` of `Γ.live`, read off `hidden(Ω)` and
    `anchors(Ω)`). -/
theorem Env.protW_congr {Γ Γ' : LftCtx} {Ω Ω' : Env} (hl : Γ.live = Γ'.live)
    (hh : Ω.hidden = Ω'.hidden) (ha : Ω.anchors = Ω'.anchors) :
    Env.protW Γ Ω = Env.protW Γ' Ω' := by
  unfold Env.protW Env.prot Env.reach Env.Reaches Env.AnchorStep
  rw [hl, hh, ha]

/-- The anchor chains only depend on the hidden lifetimes and the anchor pairs (twin: `Env.chain`
    is read off `hidden(Ω)` and `anchors(Ω)`). -/
theorem Env.chainW_congr {Ω Ω' : Env} (hh : Ω.hidden = Ω'.hidden) (ha : Ω.anchors = Ω'.anchors)
    (α₀ : Lifetime) : Env.chainW Ω α₀ = Env.chainW Ω' α₀ := by
  unfold Env.chainW Env.chain Env.ChainStep
  rw [hh, ha]

/-- `hidden_pinned` survives a growth of the live lifetimes (body-independent, through
    `Env.protW_mono`). -/
theorem Env.HiddenPinned.mono_live {Γ Γ' : LftCtx} {Ω : Env} (h : Env.HiddenPinned Γ Ω)
    (hl : Γ.live ⊆ Γ'.live) : Env.HiddenPinned Γ' Ω :=
  fun x v hm => (h x v hm).trans (Env.protW_mono Ω hl)

/-- A path inside a folded value hiding `α₀` is inside a folded value hiding `α₀` or a lifetime of
    its anchor chain (body-independent). -/
theorem Env.InsideFoldedHiding.chain {Ω : Env} {π : Path} {α₀ : Lifetime}
    (h : Ω.InsideFoldedHiding π α₀) : Ω.InsideFoldedHidingChain π α₀ := by
  obtain ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hm⟩ := h
  exact ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, .inl hm⟩

/-- With empty anchor chains, the chain exemption is the exemption of `Env.InsideFoldedHiding`.
    Read off the body of `Env.chainW` (`Env.chainW_eq_empty`). -/
theorem Env.InsideFoldedHidingChain.iff_pre {Ω : Env} {π : Path} {α₀ : Lifetime} :
    Ω.InsideFoldedHidingChain π α₀ ↔ Ω.InsideFoldedHiding π α₀ := by
  refine ⟨fun h => ?_, Env.InsideFoldedHiding.chain⟩
  obtain ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hm⟩ := h
  refine ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, ?_⟩
  rcases hm with hm | ⟨η, -, hη⟩
  · exact hm
  · rw [Env.chainW_eq_empty] at hη
    exact absurd hη (Finset.notMem_empty η)

/-- `hidden_pinned` with no protected lifetime: no initial lifetime that BC sees in a named binding
    is hidden. Read off the body of `Env.protW` (`Env.protW_eq_empty`). -/
theorem Env.HiddenPinned.iff_pre {Γ : LftCtx} {Ω : Env} :
    Env.HiddenPinned Γ Ω ↔
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → Ω.hidden.toFinset ∩ v.initLfts = ∅ := by
  unfold Env.HiddenPinned
  rw [Env.protW_eq_empty]
  simp only [Finset.subset_empty]

/-- The premise of `frozen_kill_steps` with no protected lifetime and empty anchor chains. -/
def Env.FrozenKillStepsPre (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    (α₀ ∈ Ω.hidden ∨ (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen)) ∧
    (α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀) →
    (α = none ∨ Ω.InsideFoldedNotHiding π_b α₀ → HasType D Δ (Env.wfCtx Γ Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.wfCtx Γ Ω).kill (some α₀)) ∅ w τ_p)

/-- The kill-step condition of `frozen_kill_steps` with no protected lifetime. Read off the body
    of `Env.protW` (`Env.protW_eq_empty`). -/
theorem Env.frozenKillCond_iff_pre {Γ : LftCtx} {Ω : Env} {π_b : Path} {α₀ : Lifetime} :
    (α₀ ∈ Ω.hidden.toFinset \ Env.protW Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ↔
    (α₀ ∈ Ω.hidden ∨ (Ω.OutsideCurFrame π_b ∧ α₀ ∉ Γ.frozen)) := by
  rw [Env.protW_eq_empty]
  simp only [Finset.sdiff_empty, List.mem_toFinset, Finset.mem_union, not_or]
  constructor
  · rintro (h | ⟨ho, hf, -⟩)
    · exact .inl h
    · exact .inr ⟨ho, hf⟩
  · rintro (h | ⟨ho, hf⟩)
    · exact .inl h
    · by_cases hh : α₀ ∈ Ω.hidden
      · exact .inl hh
      · exact .inr ⟨ho, hf, hh⟩

/-- The kill-step condition read against a list `X` of hidden lifetimes and a frame condition `O`,
    with no protected lifetime. Read off the body of `Env.protW` (`Env.protW_eq_empty`). -/
theorem Env.frozenKillCondX_iff_pre {Γ : LftCtx} {Ω : Env} {X : List Lifetime} {O : Prop}
    {α₀ : Lifetime} :
    (α₀ ∈ X.toFinset \ Env.protW Γ Ω ∨ (O ∧ α₀ ∉ Γ.frozen ∪ X.toFinset)) ↔
    (α₀ ∈ X ∨ (O ∧ α₀ ∉ Γ.frozen)) := by
  rw [Env.protW_eq_empty]
  simp only [Finset.sdiff_empty, List.mem_toFinset, Finset.mem_union, not_or]
  constructor
  · rintro (h | ⟨ho, hf, -⟩)
    · exact .inl h
    · exact .inr ⟨ho, hf⟩
  · rintro (h | ⟨ho, hf⟩)
    · exact .inl h
    · by_cases hh : α₀ ∈ X
      · exact .inl hh
      · exact .inr ⟨ho, hf, hh⟩

/-- `frozen_kill_steps` with no protected lifetime and empty anchor chains. Read off the bodies of
    `Env.protW` and `Env.chainW`. -/
theorem Env.FrozenKillSteps.iff_pre {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} :
    Env.FrozenKillSteps D Δ Γ Ω ↔ Env.FrozenKillStepsPre D Δ Γ Ω := by
  unfold Env.FrozenKillSteps Env.FrozenKillStepsPre
  simp only [Env.frozenKillCond_iff_pre, Env.InsideFoldedHidingChain.iff_pre]

end BorrowCheck.LLBCA

end
