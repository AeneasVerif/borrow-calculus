/-
  Equivariance of the frame certificate `FrameTransport` under lifetime permutations
  (`reports/callee-o9-design.md` §6.1): a permutation fixing the lifetimes of the saved caller
  frames keeps every frame transport from them, whatever it does to the other lifetimes.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RenamingFrame

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Renaming the lifetimes of an LLBCα value composes. -/
theorem Value.substLifetimes_comp (f g : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes g).substLifetimes f = v.substLifetimes (f ∘ g) := by
  induction v using Value.substLifetimes.induct with
  | case1 =>
      simp_all [Value.substLifetimes, Function.comp_def]
  | case2 =>
      simp_all [Value.substLifetimes, Function.comp_def]
  | case3 =>
      simp_all [Value.substLifetimes, List.map_map, Function.comp_def, List.map_inj_left]
  | case4 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, List.map_map, Function.comp_def]
  | case5 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, Option.map_map,
        Function.comp_def]
  | case6 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, Option.map_map,
        Function.comp_def]
  | case7 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, List.map_map, Option.map_map,
        Function.comp_def, Finset.image_image]
  | case8 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, Option.map_map,
        Function.comp_def, Finset.image_image]
  | case9 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, List.map_map, Function.comp_def]
  | case10 =>
      simp_all [Value.substLifetimes, Option.map_map, Function.comp_def]
  | case11 =>
      simp_all [Value.substLifetimes, Option.map_map, Function.comp_def]
  | case12 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, Option.map_map,
        Function.comp_def]
  | case13 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, Option.map_map,
        Function.comp_def]
  | case14 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, List.map_map, Option.map_map,
        Function.comp_def]
  | case15 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, Option.map_map,
        Function.comp_def]
  | case16 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, List.map_map, Option.map_map,
        Function.comp_def, Finset.image_image]
  | case17 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, List.map_map, Option.map_map,
        Function.comp_def]
  | case18 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, Option.map_map,
        Function.comp_def]
  | case19 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, List.map_map, Option.map_map,
        Function.comp_def, Finset.image_image]
  | case20 =>
      simp_all [Value.substLifetimes, Function.comp_def]
  | case21 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, List.map_map, Option.map_map,
        Function.comp_def, List.map_inj_left]
  | case22 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, Function.comp_def]
  | case23 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, Function.comp_def]
  | case24 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, List.map_map, Function.comp_def]
  | case25 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_comp, Function.comp_def]

private theorem list_map_eq_self {α : Type} {f : α → α} {l : List α}
    (h : ∀ x ∈ l, f x = x) : l.map f = l :=
  (List.map_congr_left h).trans (List.map_id l)

/-- Renaming the lifetimes of an LLBCα value by the identity is the identity. -/
theorem Value.substLifetimes_id (v : Value) : v.substLifetimes id = v := by
  have hB : BC.Value.substLifetimes id = id := funext BC.Value.substLifetimes_id
  induction v using Value.substLifetimes.induct with
  | case1 =>
      simp_all [Value.substLifetimes]
  | case2 =>
      simp_all [Value.substLifetimes]
  | case3 =>
      simp_all [Value.substLifetimes, list_map_eq_self]
  | case4 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id, list_map_eq_self]
  | case5 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id, Option.map_id]
  | case6 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id, Option.map_id]
  | case7 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id, Option.map_id, Finset.image_id,
        list_map_eq_self]
  | case8 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id, Option.map_id, Finset.image_id]
  | case9 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id, list_map_eq_self]
  | case10 =>
      simp_all [Value.substLifetimes, Option.map_id]
  | case11 =>
      simp_all [Value.substLifetimes, Option.map_id]
  | case12 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id, Option.map_id]
  | case13 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id, Option.map_id]
  | case14 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id, Option.map_id, list_map_eq_self]
  | case15 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id, Option.map_id]
  | case16 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id, Option.map_id, Finset.image_id,
        list_map_eq_self]
  | case17 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id, Option.map_id, list_map_eq_self]
  | case18 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id, Option.map_id]
  | case19 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id, Option.map_id, Finset.image_id,
        list_map_eq_self]
  | case20 =>
      simp_all [Value.substLifetimes]
  | case21 =>
      simp_all [Value.substLifetimes, Option.map_id', Option.map_id, list_map_eq_self]
  | case22 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id]
  | case23 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id]
  | case24 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id, list_map_eq_self]
  | case25 =>
      simp_all [Value.substLifetimes, BC.Value.substLifetimes_id]

/-- A permutation of the lifetimes is undone by its inverse. -/
theorem Value.substLifetimes_symm_self (ρ : Equiv.Perm Lifetime) (v : Value) :
    (v.substLifetimes ρ).substLifetimes ρ.symm = v := by
  rw [Value.substLifetimes_comp, Equiv.symm_comp_self, Value.substLifetimes_id]

namespace Call

/-- The head lifetimes along the kept paths are renamed with the value. -/
theorem Value.KeptHeadsIn.image {σ : Lifetime → Lifetime} {S : Set Lifetime} :
    ∀ {v : Value}, v.KeptHeadsIn S → (v.substLifetimes σ).KeptHeadsIn (σ '' S) := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      intro h
      apply Value.KeptHeadsIn.of_children
      · intro x hx
        rw [Value.headLifetimes_substLifetimes] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact ⟨y, h [] v (.base rfl rfl) y hy, rfl⟩
      · exact Value.unkeptEdge_substLifetimes σ v
      · intro e c' hc' _
        rw [Value.childAt_substLifetimes] at hc'
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hc'
        refine ⟨c, hc, fun hk => ?_⟩
        exact ih (sizeOf c) (hsize ▸ Value.sizeOf_childAt hc) rfl
          (fun _ w hw => h _ w (hk.append hw))

/-- `InitsTransport` is equivariant under lifetime permutations. -/
theorem InitsTransport.substLifetimes {u u' : Value} (ρ : Equiv.Perm Lifetime)
    (h : InitsTransport u u') :
    InitsTransport (u.substLifetimes ρ) (u'.substLifetimes ρ) := by
  have hX (X : Finset Lifetime) : (X.image ρ.symm).image ρ = X := by
    rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
  have hS (S : Set Lifetime) : ρ '' (ρ.symm '' S) = S := by
    rw [Set.image_image]
    simp only [Equiv.apply_symm_apply, Set.image_id']
  have hdown (F : BC.LftCtx) :
      ∀ α ∈ F.frozen, ρ.symm α ∈ (F.substLifetimes ρ.symm).frozen :=
    fun α hα => Finset.mem_image_of_mem _ hα
  have hup (F : BC.LftCtx) : ∀ α ∈ (F.substLifetimes ρ.symm).frozen, ρ α ∈ F.frozen := by
    intro α hα
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
    simpa only [Equiv.apply_symm_apply] using hβ
  refine ⟨fun F X => ⟨fun hu => ?_, fun hu => ?_⟩, fun S hu => ?_⟩
  · have h₁ := hu.substLifetimes (hdown F)
    rw [Value.substLifetimes_symm_self] at h₁
    have h₂ := ((h.inits _ _).1 h₁).substLifetimes (hup F)
    rwa [hX] at h₂
  · have h₁ := hu.substLifetimes (hdown F)
    rw [Value.substLifetimes_symm_self] at h₁
    have h₂ := ((h.inits _ _).2 h₁).substLifetimes (hup F)
    rwa [hX] at h₂
  · have h₁ := Value.KeptHeadsIn.image (σ := ρ.symm) hu
    rw [Value.substLifetimes_symm_self] at h₁
    have h₂ := Value.KeptHeadsIn.image (σ := ρ) (h.heads _ h₁)
    rwa [hS] at h₂

/-- `BindingTransport` is equivariant under lifetime permutations. -/
theorem BindingTransport.substLifetimes {p q : Binder × Value} (ρ : Equiv.Perm Lifetime)
    (h : BindingTransport p q) :
    BindingTransport (p.1, p.2.substLifetimes ρ) (q.1, q.2.substLifetimes ρ) := by
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨hv, hi⟩ := h.2 x hx
  refine ⟨?_, InitsTransport.substLifetimes ρ hi⟩
  simp only [Value.toBC_renameLifetimes, hv]

/-- **`FrameTransport` is equivariant under lifetime permutations.** -/
theorem FrameTransport.substLifetimes {Ω Ω' : Env} (ρ : Equiv.Perm Lifetime)
    (h : FrameTransport Ω Ω') :
    FrameTransport (Ω.substLifetimes ρ) (Ω'.substLifetimes ρ) := by
  refine ⟨by rw [rename_frames, rename_frames, h.frames], ?_⟩
  rw [rename_bindings, rename_bindings, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff]
  exact h.bindings.imp fun _ _ hpq => BindingTransport.substLifetimes ρ hpq

/-- **A permutation fixing the saved caller frames keeps a frame transport from them**, whatever
    it does to the other lifetimes (`reports/callee-o9-design.md` §6.1). -/
theorem rename_saved_frameTransport {saved Ω : Env} (ρ : Equiv.Perm Lifetime)
    (h : FrameTransport saved Ω.outFrames) (hfix : saved.substLifetimes ρ = saved) :
    FrameTransport saved (Ω.substLifetimes ρ).outFrames := by
  have h' := FrameTransport.substLifetimes ρ h
  rwa [hfix, ← rename_outFrames] at h'

end Call

end BorrowCheck.LLBCA


