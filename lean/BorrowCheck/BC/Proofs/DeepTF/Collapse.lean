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
    ∃ σ₁ : Lifetime → Lifetime, σ₁ = toFun (nestMap (Option.map σ) Ξ Ξ' γ) ∧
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
  refine ⟨toFun N, rfl, fun C' => ?_, fun x => ?_, fun C => ?_, fun C hcl => ?_⟩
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


/-- **A fresh `δ` below the live lifetimes, on both sides.** A morphism sending live
    lifetimes to live lifetimes, for which `δ` is fresh, extends to the contexts with `δ`
    opened below their live lifetimes. -/
theorem freshBelow_same {σ₁ : Lifetime → Lifetime} (h : LftMorph (Option.map σ₁) Ξ Ξ')
    (hlive : ∀ x ∈ Ξ.live, σ₁ x ∈ Ξ'.live) {δ : Lifetime} (hF : FreshFor (Option.map σ₁) δ)
    (hδ : δ ∉ Ξ.live) (hδ' : δ ∉ Ξ'.live) :
    LftMorph (Option.map σ₁) (Ξ.freshBelow δ) (Ξ'.freshBelow δ) := by
  have hm := h.freshBelow hF hδ hδ'
  have heq : nestMap (Option.map σ₁) Ξ Ξ' δ = Option.map σ₁ := by
    funext a
    by_cases hd : LftDead Ξ a
    · exact nestMap_dead hd
    · rw [nestMap, if_neg hd]
      rcases a with _ | x
      · exact absurd .empty hd
      · have hx : x ∈ Ξ.live := by
          by_contra hn
          exact hd (.mem hn)
        rw [Option.map_some, LftCtx.substDead, if_neg]
        exact fun hd' => LftDead.some_iff.mp hd' (hlive x hx)
  rwa [heq] at hm

/-- **The function-pointer step of a height-preserving collapse, with `δ`.** The nested
    map of `fnPtr_stepD` at `γ` extends to the premise contexts with the same fresh `δ`
    opened below their live lifetimes, and sends their live lifetimes to live ones. -/
theorem fnPtr_instD {σ : Lifetime → Lifetime} (h : LftMorph (Option.map σ) Ξ Ξ')
    {S : Finset Lifetime} (hS : ∀ x, x ∉ S → FreshFor (Option.map σ) x) {γ δ : Lifetime}
    {βs : List Lifetime} (hγS : γ ∉ S) (hγΞ : γ ∉ Ξ.live) (hγΞ' : γ ∉ Ξ'.live)
    (hβS : ∀ β ∈ βs, β ∉ S) (hβΞ : ∀ β ∈ βs, β ∉ Ξ.live) (hγβ : γ ∉ βs)
    (hδS : δ ∉ S) (hδΞ : δ ∉ Ξ.live) (hδΞ' : δ ∉ Ξ'.live) (hδγ : δ ≠ γ) (hδβ : δ ∉ βs)
    {C' : List LftVarConstraint}
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
      (LftVarConstraint.mapFree (Ξ.substDead γ) C'))) :
    LftMorph (Option.map (toFun (nestMap (Option.map σ) Ξ Ξ' γ)))
        (((Ξ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Ξ.substDead γ) C'))).freshBelow δ)
        (((Ξ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Ξ'.substDead γ)
            (LftVarConstraint.mapFree (Option.map σ) C')))).freshBelow δ) ∧
      (∀ x ∈ (((Ξ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Ξ.substDead γ) C'))).freshBelow δ).live,
        toFun (nestMap (Option.map σ) Ξ Ξ' γ) x ∈
          (((Ξ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
            (LftVarConstraint.mapFree (Ξ'.substDead γ)
              (LftVarConstraint.mapFree (Option.map σ) C')))).freshBelow δ).live) := by
  obtain ⟨σ₁, hσ₁, hm, -, -, hclo⟩ := h.fnPtr_stepD hS hγS hγΞ hγΞ' hβS hβΞ hγβ
  subst hσ₁
  have hcl' := hclo C' hcl
  set N := nestMap (Option.map σ) Ξ Ξ' γ with hN
  have hfun : N = Option.map (toFun N) :=
    eq_map_toFun (by rw [hN, nestMap_dead (Ξ := Ξ) (Ξ' := Ξ') LftDead.empty, Option.map_none])
      (fun x => nestMap_some_ne_none (map_some_ne_none σ) x)
  have happ : ∀ x y, N (some x) = some y → toFun N x = y := fun x y hxy => by
    have := congrFun hfun (some x)
    rw [hxy, Option.map_some] at this
    exact (Option.some.inj this).symm
  have hlive : ∀ x ∈ ((Ξ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree (Ξ.substDead γ) C'))).live,
      toFun N x ∈ ((Ξ'.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Ξ'.substDead γ)
          (LftVarConstraint.mapFree (Option.map σ) C')))).live := by
    intro x hx
    refine LftCtx.mem_extend_replaced_live hcl' ?_
    rcases LftCtx.mem_extend_live hx with hx | hx
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [happ x x (by rw [hN, nestMap_dead (.mem hγΞ), (hS x hγS).1])]
        exact Or.inl (Finset.mem_insert_self _ _)
      · obtain ⟨y, hy⟩ : ∃ y, N (some x) = some y := by
          rcases hNx : N (some x) with _ | y
          · exact absurd hNx (nestMap_some_ne_none (map_some_ne_none σ) x)
          · exact ⟨y, rfl⟩
        rw [happ x y hy]
        exact Or.inl (nestMap_live (fun hd => LftDead.some_iff.mp hd hx) hy)
    · rw [happ x x (nestMap_freshFor (hS x (hβS x hx)) (hβΞ x hx)
        (fun he => hγβ (by rw [← he]; exact hx))).1]
      exact Or.inr hx
  have hF : FreshFor (Option.map (toFun N)) δ := by
    rw [← hfun]
    exact nestMap_freshFor (hS δ hδS) hδΞ hδγ
  have hδl : ∀ (Θ : LftCtx) (E : List LftOptConstraint), δ ∉ Θ.live → δ ≠ γ →
      δ ∉ ((Θ.freshBelow γ).extend βs E).live := fun Θ E hΘ hγ' hm => by
    rcases LftCtx.mem_extend_live hm with hm | hm
    · rcases Finset.mem_insert.mp hm with hm | hm
      · exact hγ' hm
      · exact hΘ hm
    · exact hδβ hm
  refine ⟨freshBelow_same (hm C') hlive hF (hδl _ _ hδΞ hδγ) (hδl _ _ hδΞ' hδγ), fun x hx => ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hx
  · have h1 := hF.1
    simp only [Option.map_some, Option.some.injEq] at h1
    rw [h1]
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (hlive x hx)

/-- The nested map on replaced (unopened) components. -/
theorem nestMap_substLifetimes (h : LftMorph (Option.map σ) Ξ Ξ') {γ : Lifetime}
    (hγ : FreshFor (Option.map σ) γ) (hγΞ : γ ∉ Ξ.live) :
    (∀ x : Value, (x.mapOptLifetimes (Ξ.substDead γ)).substLifetimes
        (toFun (nestMap (Option.map σ) Ξ Ξ' γ)) =
      (x.substLifetimes σ).mapOptLifetimes (Ξ'.substDead γ)) ∧
    (∀ C : List LftVarConstraint, LftVarConstraint.substLifetimes
        (toFun (nestMap (Option.map σ) Ξ Ξ' γ)) (LftVarConstraint.mapFree (Ξ.substDead γ) C) =
      LftVarConstraint.mapFree (Ξ'.substDead γ) (LftVarConstraint.mapFree (Option.map σ) C)) := by
  set N := nestMap (Option.map σ) Ξ Ξ' γ with hN
  have hfun : N = Option.map (toFun N) :=
    eq_map_toFun (by rw [hN, nestMap_dead (Ξ := Ξ) (Ξ' := Ξ') LftDead.empty, Option.map_none])
      (fun x => nestMap_some_ne_none (map_some_ne_none σ) x)
  refine ⟨fun x => ?_, fun C => ?_⟩
  · rw [Value.substLifetimes_eq_mapOpt, ← hfun, Value.substLifetimes_eq_mapOpt,
      Value.mapOptLifetimes_comp, Value.mapOptLifetimes_comp]
    congr 1
    funext a
    exact h.nestMap_substDead hγ hγΞ a
  · rw [LftVarConstraint.substLifetimes_eq_mapFree, ← hfun, LftVarConstraint.mapFree_comp,
      LftVarConstraint.mapFree_comp]
    congr 1
    funext a
    exact h.nestMap_substDead hγ hγΞ a

/-- **The side conditions of an instantiation along a morphism.** The instantiation
    `σ₁(ι⃗)` of the image constraints is live and satisfied in the target. -/
theorem fnInst_cond {σ₁ : Lifetime → Lifetime} {Θ Θ' : LftCtx}
    (hm : LftMorph (Option.map σ₁) Θ Θ') (hlive : ∀ x ∈ Θ.live, σ₁ x ∈ Θ'.live)
    {ιs : List Lifetime} {E E' : List LftVarConstraint}
    (hE : LftVarConstraint.substLifetimes σ₁ E = E') (hι : ∀ ι ∈ ιs, LftLive Θ ι)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) E))
    (hsat : Θ.SatisfiesList (LftVarConstraint.openFree (ιs.map some) E)) :
    (∀ ι ∈ ιs.map σ₁, LftLive Θ' ι) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody ((ιs.map σ₁).map some) E') ∧
      Θ'.SatisfiesList (LftVarConstraint.openFree ((ιs.map σ₁).map some) E') := by
  subst hE
  refine ⟨fun ι hι' => ?_, ?_, fun c hc => ?_⟩
  · obtain ⟨ι₀, hι₀, rfl⟩ := List.mem_map.mp hι'
    exact hlive ι₀ (hι ι₀ hι₀)
  · rw [← LftVarConstraint.substLifetimes_openBody, LftVarConstraint.closed_substLifetimes_iff]
    exact hcl
  · rw [← LftVarConstraint.substLifetimes_openFree] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc
    exact hm.lftLe (hsat c₀ hc₀)

end LftMorph

end BorrowCheck.BC

end

