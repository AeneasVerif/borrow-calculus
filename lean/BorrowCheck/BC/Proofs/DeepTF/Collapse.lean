/-
  BorrowCheck.BC.Proofs.DeepTF.Collapse — the collapse morphisms `LftMorph`
  (moved to `BorrowCheck.BC.Proofs.LftMorph`) and their interaction with the
  retargeting of the enclosing shared-loan sets. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Defs
public import BorrowCheck.BC.Proofs.LftMorph

@[expose] public section

open scoped Classical

namespace BorrowCheck.BC

namespace LftMorph

variable {c : Option Lifetime → Option Lifetime} {Ξ Ξ' : LftCtx}

/-- The image of a filtered index retargets to the filter of a retargeted index. -/
theorem alphaRetarget_filterLe (h : LftMorph c Ξ Ξ') {Α Α' : LftSet}
    (hΑ : AlphaRetarget Ξ' (Α.image c) Α') (α : Option Lifetime) :
    AlphaRetarget Ξ' ((LftSet.filterLe Ξ α Α).image c) (LftSet.filterLe Ξ' (c α) Α') := by
  intro β' hβ'
  obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hβ'
  rcases α with _ | a
  · simp [LftSet.filterLe] at hβ
  · simp only [LftSet.filterLe, Finset.mem_image, Finset.mem_filter] at hβ
    obtain ⟨g, ⟨_, hga, b, hb, hgb⟩, rfl⟩ := hβ
    have hga' := h.lftLe hga
    have hgb' := h.lftLe hgb
    by_cases hd : LftDead Ξ' (c (some g))
    · exact Or.inl hd
    · right
      rcases hΑ (c (some b)) (Finset.mem_image_of_mem c hb) with hdb | ⟨δ, hδ, hbδ⟩
      · exact absurd (LftDead.leDead hdb hgb') hd
      · rcases hcg : c (some g) with _ | y
        · exact absurd (by rw [hcg]; exact .empty) hd
        · rw [hcg] at hd hga' hgb'
          have hy : y ∈ Ξ'.live := by by_contra hn; exact hd (.mem hn)
          rcases hca : c (some a) with _ | a'
          · rw [hca] at hga'; exact absurd (LftDead.leDead .empty hga') hd
          · rcases δ with _ | d
            · exact absurd (LftDead.leDead .empty (hgb'.trans hbδ)) hd
            · refine ⟨some y, ?_, .refl rfl⟩
              rw [hca] at hga'
              simp only [LftSet.filterLe, Finset.mem_image, Finset.mem_filter]
              exact ⟨y, ⟨hy, hga', d, hδ, hgb'.trans hbδ⟩, rfl⟩

/-- **The function-pointer step of a height-preserving collapse.** For an opening
    `(γ, β⃗)` fresh for the support `S` of `σ` and for the live lifetimes of both contexts,
    the nested map `σ₁` sends the opened premise contexts, components and constraints at `Γ`
    to those at `Ξ'`, opened at the same `(γ, β⃗)`. (The deep function-pointer rules are
    cofinite in `(γ, β⃗)`, so no renaming is needed, unlike `LftMorph.fnPtr_step`.) -/
theorem fnPtr_stepD {σ : Lifetime → Lifetime} (h : LftMorph (Option.map σ) Ξ Ξ')
    {S : Finset Lifetime} (hS : ∀ x, x ∉ S → FreshFor (Option.map σ) x) {γ : Lifetime}
    {βs : List Lifetime} (hγS : γ ∉ S) (hγΞ : γ ∉ Ξ.live) (hγΞ' : γ ∉ Ξ'.live)
    (hβS : ∀ β ∈ βs, β ∉ S) (hβΞ : ∀ β ∈ βs, β ∉ Ξ.live) (hγβ : γ ∉ βs) :
    ∃ σ₁ : Lifetime → Lifetime,
      (∀ C' : List LftVarConstraint, LftMorph (Option.map σ₁)
        ((Ξ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Ξ.substDead γ) C')))
        ((Ξ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Ξ'.substDead γ)
            (LftVarConstraint.mapFree (Option.map σ) C'))))) ∧
      (∀ x : Value,
        ((x.mapOptLifetimes (Ξ.substDead γ)).openBody (βs.map some)).substLifetimes σ₁ =
          ((x.substLifetimes σ).mapOptLifetimes (Ξ'.substDead γ)).openBody (βs.map some)) ∧
      (∀ C : List LftVarConstraint, (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Ξ.substDead γ) C)).map (optMap (Option.map σ₁)) =
        LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree (Ξ'.substDead γ)
          (LftVarConstraint.mapFree (Option.map σ) C))) ∧
      (∀ C : List LftVarConstraint, LftVarConstraint.Closed (LftVarConstraint.openBody
          (βs.map some) (LftVarConstraint.mapFree (Ξ.substDead γ) C)) →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Ξ'.substDead γ)
            (LftVarConstraint.mapFree (Option.map σ) C)))) := by
  have hγF := hS γ hγS
  have hβF : ∀ β ∈ βs, FreshFor (Option.map σ) β := fun β hβ => hS β (hβS β hβ)
  set N := nestMap (Option.map σ) Ξ Ξ' γ with hN
  have hfun : N = Option.map (toFun N) :=
    eq_map_toFun (by rw [hN, nestMap_dead (Ξ := Ξ) (Ξ' := Ξ') LftDead.empty, Option.map_none])
      (fun x => nestMap_some_ne_none (map_some_ne_none σ) x)
  refine ⟨toFun N, fun C' => ?_, fun x => ?_, fun C => ?_, fun C hcl => ?_⟩
  · have hm := h.nest hγF hγΞ hγΞ' hβF hβΞ hγβ
      (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree (Ξ.substDead γ) C'))
    rw [h.nestMap_openFree hγF hγΞ hγΞ' hβF hβΞ hγβ] at hm
    rw [← hfun]
    exact hm
  · rw [Value.substLifetimes_eq_mapOpt (toFun N), ← hfun, Value.substLifetimes_eq_mapOpt σ]
    exact h.nestMap_openBody hγF hγΞ hβF hβΞ hγβ x
  · rw [← hfun]
    exact h.nestMap_openFree hγF hγΞ hγΞ' hβF hβΞ hγβ C
  · have heq : LftVarConstraint.mapFree (Ξ'.substDead γ)
        (LftVarConstraint.mapFree (Option.map σ) C) =
        LftVarConstraint.mapFree N (LftVarConstraint.mapFree (Ξ.substDead γ) C) := by
      rw [LftVarConstraint.mapFree_comp, LftVarConstraint.mapFree_comp]
      congr 1
      funext a
      exact (h.nestMap_substDead hγF hγΞ a).symm
    rw [heq, ← LftVarConstraint.mapFree_openBody N (nestMap_map_some (Ξ' := Ξ') hβF hβΞ hγβ),
      LftVarConstraint.closed_mapFree_iff]
    exact hcl

end LftMorph

end BorrowCheck.BC

end

