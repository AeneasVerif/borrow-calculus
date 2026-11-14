module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadForms
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitValue
public import BorrowCheck.LLBCA.Proofs.FrzMono
public import BorrowCheck.LLBCA.Proofs.ProtWP2

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The stored E2 conjuncts across a step changing one binding without subject (R27.27 §2)

`reports/bc3-hcs-design-v17.md` R27.27 §2 (kit elimination). A step that changes only the binding at
position `i`, which holds no dead plain mutable borrow afterwards, and keeps the hidden lifetimes, the
anchor pairs, the hidden extension of `Γ` and the length of the current frame, keeps
`dead_forms_outer` and `pinned_dead_forms`: every subject of the target is read at another position,
in the same binding as in the source (`Env.DeadFormsOuter.of_otherBinding`,
`Env.PinnedDeadForms.of_otherBinding`). Instance: the retagging of a leading named literal by a fresh
symbol (`Env.SimInvariant.freshSymbolic_head`). -/

/-- The common premises: the step changes only the binding at `i`, keeps the hidden lifetimes, the
    anchor pairs, the hidden extension and the current frame's length. -/
structure Env.OtherBindingStep (Γ : LftCtx) (Ω Ω' : Env) (i : Nat) : Prop where
  bindings : ∀ j, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?
  hidden : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden
  anchors : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors
  hctx : Env.hctx Γ Ω' = Env.hctx Γ Ω
  curFrame : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length

/-- Reads at another position than the changed one agree. -/
theorem Env.OtherBindingStep.read_iff {Γ : LftCtx} {Ω Ω' : Env} {i : Nat}
    (h : Env.OtherBindingStep Γ Ω Ω' i) {π : Path} (hπ : π.pos ≠ i) {v : Value} :
    EnvRead Ω' π v ↔ EnvRead Ω π v := by
  rw [EnvRead.iff_bindings, EnvRead.iff_bindings, h.bindings _ hπ]

/-- `Env.frz` is kept. -/
theorem Env.OtherBindingStep.frz_eq {Γ Γ' : LftCtx} {Ω Ω' : Env} {i : Nat}
    (h : Env.OtherBindingStep Γ' Ω Ω' i) : Env.frz Γ Ω' = Env.frz Γ Ω := by
  unfold Env.frz
  exact Finset.Subset.antisymm
    (Env.reach_mono_of_anchors subset_rfl fun p hp => (h.anchors p).mp hp)
    (Env.reach_mono_of_anchors subset_rfl fun p hp => (h.anchors p).mpr hp)

/-- A position inside a folded value hiding `α₀` or its chain, at another position than the
    changed one, stays so. -/
theorem Env.OtherBindingStep.insideFoldedHidingChain {Γ : LftCtx} {Ω Ω' : Env} {i : Nat}
    (h : Env.OtherBindingStep Γ Ω Ω' i) {π : Path} (hπ : π.pos ≠ i) {α₀ : Lifetime}
    (hi : Ω.InsideFoldedHidingChain π α₀) : Ω'.InsideFoldedHidingChain π α₀ := by
  obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrQ, hm⟩ := hi
  refine ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs,
    (h.read_iff (hpos ▸ hπ)).mpr hrQ, ?_⟩
  rwa [Env.chain_congr_perm h.hidden h.anchors α₀]

/-- **`dead_forms_outer` across a step changing one binding without subject.** -/
theorem Env.DeadFormsOuter.of_otherBinding {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {i : Nat} (hd : Env.DeadFormsOuter D Δ Γ Ω)
    (h : Env.OtherBindingStep Γ Ω Ω' i)
    (hi : ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      ¬ EnvRead Ω' ⟨i, P⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    Env.DeadFormsOuter D Δ Γ Ω' := by
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hfold ho
  have hπ : π_b.pos ≠ i := fun he => hi π_b.projs ℓ α₀ τ_p_0 τ_p w (he ▸ hr)
  have ho₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at ho ⊢
    rwa [← h.curFrame]
  rcases hd π_b ℓ α₀ τ_p_0 τ_p w ((h.read_iff hπ).mp hr)
      (fun hi' => hfold (h.insideFoldedHidingChain hπ hi')) ho₀ with hf | hf
  · rw [h.hctx]
    exact .inl hf
  · exact .inr (by rwa [h.frz_eq])

/-- **`pinned_dead_forms` across a step changing one binding without subject.** -/
theorem Env.PinnedDeadForms.of_otherBinding {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {i : Nat} (hd : Env.PinnedDeadForms D Δ Γ Ω)
    (h : Env.OtherBindingStep Γ Ω Ω' i)
    (hi : ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      ¬ EnvRead Ω' ⟨i, P⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    Env.PinnedDeadForms D Δ Γ Ω' := by
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hent hα hfold
  have hπ : π_b.pos ≠ i := fun he => hi π_b.projs ℓ α₀ τ_p_0 τ_p w (he ▸ hr)
  have hent₀ : Ω.EntersPinnedContent π_b := by
    obtain ⟨b, root, P₁, e, P₂, u, hb, hP, hrd, hu⟩ := hent
    exact ⟨b, root, P₁, e, P₂, u, (h.bindings _ hπ) ▸ hb, hP, hrd, hu⟩
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl h.anchors
  have hα₀ : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω := by
    rw [hP] at hα
    obtain ⟨hh, hnp⟩ := Finset.mem_sdiff.mp hα
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr ((h.hidden α₀).mp
      (List.mem_toFinset.mp hh)), hnp⟩
  rw [h.hctx]
  exact hd π_b ℓ α₀ τ_p_0 τ_p w ((h.read_iff hπ).mp hr) hent₀ hα₀
    (fun hi' => hfold (h.insideFoldedHidingChain hπ hi'))

end BorrowCheck.LLBCA

end
