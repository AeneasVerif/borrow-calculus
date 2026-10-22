/-
  BorrowCheck.BC.Proofs.SubtypingCollapse — subtyping is preserved by the collapse
  morphisms `LftMorph` (R2): a derivation at `Γ` maps along `σ` to a derivation at `Ξ'`
  whenever `LftMorph (Option.map σ) Γ Ξ'`. With `σ = id` this is context weakening
  (`Ctx.Le`); in general `σ` may identify lifetimes (it collapses lifetimes killed by the
  weakening). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.FnPtrInst
public import BorrowCheck.BC.Proofs.WellFormedCS

@[expose] public section

open scoped Classical

namespace BorrowCheck.BC

namespace LftMorph

/-- **The function-pointer step of a collapse.** A fresh choice `(γ, β⃗)` for a
    function-pointer rule at `Γ` gives a fresh choice `(γ', β⃗')` at `Ξ'` for the mapped
    pointers, and a morphism `σ₁` between the opened premise contexts sending the opened
    components and constraints at `Γ` to those at `Ξ'`. -/
theorem fnPtr_step {σ : Lifetime → Lifetime} {Γ Ξ' : LftCtx}
    (h : LftMorph (Option.map σ) Γ Ξ') {v₀ v₁ : Value} {γ : Lifetime} {n n' : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value} {βs : List Lifetime}
    (hγ : γ ∉ Γ.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes)
    (hv₀ : v₀.mapOptLifetimes (Γ.substDead γ) = .fnPtr n C τs τ)
    (hv₁ : v₁.mapOptLifetimes (Γ.substDead γ) = .fnPtr n' C' τs' τ')
    (hfr : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes)) :
    ∃ (γ' : Lifetime) (βs' : List Lifetime) (σ₁ : Lifetime → Lifetime)
      (C₂ C₂' : List LftVarConstraint) (τs₂ τs₂' : List Value) (τ₂ τ₂' : Value),
      γ' ∉ Ξ'.lifetimes ∪ (v₀.substLifetimes σ).allLifetimes ∪
        (v₁.substLifetimes σ).allLifetimes ∧
      (v₀.substLifetimes σ).mapOptLifetimes (Ξ'.substDead γ') = .fnPtr n C₂ τs₂ τ₂ ∧
      (v₁.substLifetimes σ).mapOptLifetimes (Ξ'.substDead γ') = .fnPtr n' C₂' τs₂' τ₂' ∧
      Fresh n' βs' ((Ξ'.freshBelow γ').lifetimes ∪ (v₀.substLifetimes σ).allLifetimes ∪
        (v₁.substLifetimes σ).allLifetimes) ∧
      LftMorph (Option.map σ₁)
        ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C'))
        ((Ξ'.freshBelow γ').extend βs' (LftVarConstraint.openFree (βs'.map some) C₂')) ∧
      τs.map (fun x => (x.openBody (βs.map some)).substLifetimes σ₁) =
        τs₂.map (fun x => x.openBody (βs'.map some)) ∧
      τs'.map (fun x => (x.openBody (βs.map some)).substLifetimes σ₁) =
        τs₂'.map (fun x => x.openBody (βs'.map some)) ∧
      (τ.openBody (βs.map some)).substLifetimes σ₁ = τ₂.openBody (βs'.map some) ∧
      (τ'.openBody (βs.map some)).substLifetimes σ₁ = τ₂'.openBody (βs'.map some) ∧
      (LftVarConstraint.openFree (βs.map some) C).map (optMap (Option.map σ₁)) =
        LftVarConstraint.openFree (βs'.map some) C₂ ∧
      (LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs'.map some) C₂)) ∧
      (LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C') →
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs'.map some) C₂')) ∧
      τs.map (Value.substLifetimes σ₁) = τs₂ ∧ τ.substLifetimes σ₁ = τ₂ ∧
      LftVarConstraint.substLifetimes σ₁ C = C₂ ∧
      (LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C') →
        ∀ x ∈ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).live,
          σ₁ x ∈ ((Ξ'.freshBelow γ').extend βs'
            (LftVarConstraint.openFree (βs'.map some) C₂')).live) := by
  obtain ⟨C₀, τs₀, τ₀, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
  obtain ⟨C₁, τs₁, τ₁, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
  simp only [Value.mapOptLifetimes, Value.fnPtr.injEq] at hv₀ hv₁
  obtain ⟨-, rfl, rfl, rfl⟩ := hv₀
  obtain ⟨-, rfl, rfl, rfl⟩ := hv₁
  have hlive : ∀ (Ξ : LftCtx) x, x ∈ Ξ.live → x ∈ Ξ.lifetimes := fun Ξ x hx => by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx)
  set X := (Value.fnPtr n C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr n' C₁ τs₁ τ₁).allLifetimes
    with hX
  obtain ⟨S, hS⟩ := h.cofin
  set B := Γ.lifetimes ∪ X ∪ Ξ'.lifetimes ∪
    ((Value.fnPtr n C₀ τs₀ τ₀).substLifetimes σ).allLifetimes ∪
    ((Value.fnPtr n' C₁ τs₁ τ₁).substLifetimes σ).allLifetimes ∪ S with hB
  obtain ⟨γ', hγ'⟩ := Infinite.exists_notMem_finset B
  obtain ⟨βs', hlen', hnd', hβs'⟩ := Lifetime.exists_fresh_list
    (insert γ' B ∪ (Ξ'.freshBelow γ').lifetimes ∪ (Γ.freshBelow γ').lifetimes) n'
  simp only [hB, Finset.mem_union, not_or] at hγ'
  obtain ⟨⟨⟨⟨⟨hγ'Γ, hγ'X⟩, hγ'Ξ⟩, hγ'w₀⟩, hγ'w₁⟩, hγ'S⟩ := hγ'
  have hβ' : ∀ β ∈ βs', β ≠ γ' ∧ β ∉ Γ.lifetimes ∧ β ∉ X ∧ β ∉ S ∧
      β ∉ (Ξ'.freshBelow γ').lifetimes ∧ β ∉ (Γ.freshBelow γ').lifetimes ∧
      β ∉ ((Value.fnPtr n C₀ τs₀ τ₀).substLifetimes σ).allLifetimes ∧
      β ∉ ((Value.fnPtr n' C₁ τs₁ τ₁).substLifetimes σ).allLifetimes := by
    intro β hβ
    have := hβs' β hβ
    simp only [hB, Finset.mem_union, Finset.mem_insert, not_or] at this
    tauto
  -- exchange `(γ, β⃗)` with `(γ', β⃗')` at the source
  obtain ⟨hC₁X, -, -⟩ := Value.allLifetimes_fnPtr_components (n := n') (C := C₁)
    (τs := τs₁) (τ := τ₁)
  obtain ⟨ρ, hctx, hopen, hmap, hCs, hunopen, Sρ, hSρ⟩ := fnPtr_rechoose_γ (Γ := Γ) (C' := C₁) (X := X)
    (γ₀ := γ) (γ := γ') (β₀ := βs) (βs := βs')
    (fun x hx => Finset.mem_union_right _ (hC₁X x hx))
    (fun hm => hγ (by simp only [hX, Finset.mem_union] at hm ⊢; tauto))
    (fun hm => by simp only [Finset.mem_union] at hm; tauto)
    (hfr.mono fun x hx => by simp only [hX, Finset.mem_union] at hx ⊢; tauto)
    (Fresh.of_forall hlen' hnd' fun β hβ hm => by
      have := hβ' β hβ
      simp only [Finset.mem_union] at hm; tauto)
  -- the nested map at `γ'`
  have hγF : FreshFor (Option.map σ) γ' := hS γ' hγ'S
  have hγΓl : γ' ∉ Γ.live := fun hm => hγ'Γ (hlive Γ γ' hm)
  have hγΞl : γ' ∉ Ξ'.live := fun hm => hγ'Ξ (hlive Ξ' γ' hm)
  have hβF : ∀ β ∈ βs', FreshFor (Option.map σ) β := fun β hβ => hS β (hβ' β hβ).2.2.2.1
  have hβΓ : ∀ β ∈ βs', β ∉ Γ.live := fun β hβ hm => (hβ' β hβ).2.1 (hlive Γ β hm)
  have hγβ : γ' ∉ βs' := fun hm => (hβ' γ' hm).1 rfl
  set N := nestMap (Option.map σ) Γ Ξ' γ' with hN
  have hfun : (N ∘ Option.map ρ) = Option.map (toFun (N ∘ Option.map ρ)) :=
    eq_map_toFun (by simp only [Function.comp_apply, Option.map_none, hN,
        nestMap_dead (Ξ := Γ) (Ξ' := Ξ') LftDead.empty, Option.map_none])
      (fun x => nestMap_some_ne_none (map_some_ne_none σ) (ρ x))
  set σ₁ := toFun (N ∘ Option.map ρ) with hσ₁
  have hm₁ := ofPerm ρ hSρ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
    (LftVarConstraint.mapFree (Γ.substDead γ) C₁)))
  rw [hctx] at hm₁
  have hm₂ := h.nest hγF hγΓl hγΞl hβF hβΓ hγβ
    (LftVarConstraint.openFree (βs'.map some) (LftVarConstraint.mapFree (Γ.substDead γ') C₁))
  rw [h.nestMap_openFree hγF hγΓl hγΞl hβF hβΓ hγβ] at hm₂
  have hm := hm₁.comp hm₂
  rw [hfun] at hm
  -- the opened components
  have hcomp : ∀ x : Value, (∀ y ∈ x.allLifetimes, y ∈ X) →
      ((x.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some)).substLifetimes σ₁ =
        ((x.mapOptLifetimes (Option.map σ)).mapOptLifetimes (Ξ'.substDead γ')).openBody
          (βs'.map some) := by
    intro x hx
    rw [Value.substLifetimes_eq_mapOpt σ₁, ← hfun, Function.comp_def,
      ← Value.mapOptLifetimes_comp (Option.map ρ) N, ← Value.substLifetimes_eq_mapOpt ρ,
      hopen x hx]
    exact h.nestMap_openBody hγF hγΓl hβF hβΓ hγβ x
  -- the opened constraints
  have hcons : ∀ C₃ : List LftVarConstraint, (∀ x ∈ LftVarConstraint.lifetimes C₃, x ∈ X) →
      (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₃)).map (optMap (Option.map σ₁)) =
        LftVarConstraint.openFree (βs'.map some) (LftVarConstraint.mapFree (Ξ'.substDead γ')
          (LftVarConstraint.mapFree (Option.map σ) C₃)) := by
    intro C₃ hC₃
    rw [← hfun, ← h.nestMap_openFree hγF hγΓl hγΞl hβF hβΓ hγβ, ← hCs C₃ hC₃,
      ← hmap, ← LftVarConstraint.substLifetimes_openFree, LftOptConstraint.substLifetimes,
      List.map_map]
    rfl
  have hclosed : ∀ C₃ : List LftVarConstraint, (∀ x ∈ LftVarConstraint.lifetimes C₃, x ∈ X) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₃)) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs'.map some)
        (LftVarConstraint.mapFree (Ξ'.substDead γ') (LftVarConstraint.mapFree (Option.map σ) C₃))) := by
    intro C₃ hC₃ hcl
    rw [← LftVarConstraint.closed_substLifetimes_iff (f := ρ),
      LftVarConstraint.substLifetimes_openBody, hmap, hCs C₃ hC₃] at hcl
    have heq : LftVarConstraint.mapFree (Ξ'.substDead γ') (LftVarConstraint.mapFree (Option.map σ) C₃) =
        LftVarConstraint.mapFree N (LftVarConstraint.mapFree (Γ.substDead γ') C₃) := by
      rw [LftVarConstraint.mapFree_comp, LftVarConstraint.mapFree_comp]
      congr 1
      funext a
      exact (h.nestMap_substDead hγF hγΓl a).symm
    rw [heq, ← LftVarConstraint.mapFree_openBody N (nestMap_map_some (Ξ' := Ξ') hβF hβΓ hγβ),
      LftVarConstraint.closed_mapFree_iff]
    exact hcl
  -- the unopened components and constraints
  have hcomp₀ : ∀ x : Value, (∀ y ∈ x.allLifetimes, y ∈ X) →
      (x.mapOptLifetimes (Γ.substDead γ)).substLifetimes σ₁ =
        (x.mapOptLifetimes (Option.map σ)).mapOptLifetimes (Ξ'.substDead γ') := by
    intro x hx
    rw [Value.substLifetimes_eq_mapOpt σ₁, ← hfun, Function.comp_def,
      ← Value.mapOptLifetimes_comp (Option.map ρ) N, ← Value.substLifetimes_eq_mapOpt ρ,
      hunopen x hx, Value.mapOptLifetimes_comp, Value.mapOptLifetimes_comp]
    congr 1
    funext a
    exact h.nestMap_substDead hγF hγΓl a
  have hcons₀ : ∀ C₃ : List LftVarConstraint, (∀ x ∈ LftVarConstraint.lifetimes C₃, x ∈ X) →
      LftVarConstraint.substLifetimes σ₁ (LftVarConstraint.mapFree (Γ.substDead γ) C₃) =
        LftVarConstraint.mapFree (Ξ'.substDead γ')
          (LftVarConstraint.mapFree (Option.map σ) C₃) := by
    intro C₃ hC₃
    rw [LftVarConstraint.substLifetimes_eq_mapFree, ← hfun,
      show N ∘ Option.map ρ = fun α => N (Option.map ρ α) from rfl,
      ← LftVarConstraint.mapFree_comp (Option.map ρ) N,
      ← LftVarConstraint.substLifetimes_eq_mapFree ρ, hCs C₃ hC₃,
      LftVarConstraint.mapFree_comp, LftVarConstraint.mapFree_comp]
    congr 1
    funext a
    exact h.nestMap_substDead hγF hγΓl a
  obtain ⟨hC₀X, hτs₀X, hτ₀X⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C₀)
    (τs := τs₀) (τ := τ₀)
  obtain ⟨-, hτs₁X, hτ₁X⟩ := Value.allLifetimes_fnPtr_components (n := n') (C := C₁)
    (τs := τs₁) (τ := τ₁)
  have hX₀ : ∀ y ∈ (Value.fnPtr n C₀ τs₀ τ₀).allLifetimes, y ∈ X := fun y hy =>
    Finset.mem_union_left _ hy
  have hX₁ : ∀ y ∈ (Value.fnPtr n' C₁ τs₁ τ₁).allLifetimes, y ∈ X := fun y hy =>
    Finset.mem_union_right _ hy
  refine ⟨γ', βs', σ₁,
    LftVarConstraint.mapFree (Ξ'.substDead γ') (LftVarConstraint.mapFree (Option.map σ) C₀),
    LftVarConstraint.mapFree (Ξ'.substDead γ') (LftVarConstraint.mapFree (Option.map σ) C₁),
    τs₀.map (fun x => (x.mapOptLifetimes (Option.map σ)).mapOptLifetimes (Ξ'.substDead γ')),
    τs₁.map (fun x => (x.mapOptLifetimes (Option.map σ)).mapOptLifetimes (Ξ'.substDead γ')),
    (τ₀.mapOptLifetimes (Option.map σ)).mapOptLifetimes (Ξ'.substDead γ'),
    (τ₁.mapOptLifetimes (Option.map σ)).mapOptLifetimes (Ξ'.substDead γ'),
    ?_, ?_, ?_, ?_, hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_union, not_or]
    exact ⟨⟨hγ'Ξ, hγ'w₀⟩, hγ'w₁⟩
  · rw [Value.substLifetimes_eq_mapOpt]
    simp only [Value.mapOptLifetimes, List.map_map, Function.comp_def]
  · rw [Value.substLifetimes_eq_mapOpt]
    simp only [Value.mapOptLifetimes, List.map_map, Function.comp_def]
  · refine Fresh.of_forall hlen' hnd' fun β hβ hm => ?_
    have := hβ' β hβ
    simp only [Finset.mem_union] at hm
    tauto
  · simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun x hx => hcomp x fun y hy => hX₀ y (hτs₀X x hx y hy)
  · simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun x hx => hcomp x fun y hy => hX₁ y (hτs₁X x hx y hy)
  · exact hcomp τ₀ fun y hy => hX₀ y (hτ₀X y hy)
  · exact hcomp τ₁ fun y hy => hX₁ y (hτ₁X y hy)
  · exact hcons C₀ fun y hy => hX₀ y (hC₀X y hy)
  · exact hclosed C₀ fun y hy => hX₀ y (hC₀X y hy)
  · exact hclosed C₁ fun y hy => hX₁ y (hC₁X y hy)
  · simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun x hx => hcomp₀ x fun y hy => hX₀ y (hτs₀X x hx y hy)
  · exact hcomp₀ τ₀ fun y hy => hX₀ y (hτ₀X y hy)
  · exact hcons₀ C₀ fun y hy => hX₀ y (hC₀X y hy)
  · intro hcl₁ x hx
    have hx' : LftLive (LftCtx.substLifetimes ρ ((Γ.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁)))) (ρ x) :=
      (LftLive.substLifetimes_iff ρ).mpr hx
    rw [hctx] at hx'
    have hσ₁x : nestMap (Option.map σ) Γ Ξ' γ' (some (ρ x)) = some (σ₁ x) := by
      have := congrFun hfun (some x)
      simpa only [Function.comp_apply, Option.map_some, hN] using this
    refine LftCtx.mem_extend_replaced_live (hclosed C₁ (fun y hy => hX₁ y (hC₁X y hy)) hcl₁) ?_
    rcases LftCtx.mem_extend_live hx' with hx' | hx'
    · rcases Finset.mem_insert.mp hx' with hx' | hx'
      · rw [hx', nestMap_dead (.mem hγΓl), hγF.1] at hσ₁x
        rw [← Option.some.inj hσ₁x]
        exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inl (nestMap_live (fun hd => by cases hd with | mem hn => exact hn hx') hσ₁x)
    · rw [(nestMap_freshFor (Ξ' := Ξ') (hβF _ hx') (hβΓ _ hx')
          (fun he => hγβ (by rw [← he]; exact hx'))).1] at hσ₁x
      rw [← Option.some.inj hσ₁x]
      exact Or.inr hx'

end LftMorph

variable {D : DeclCtx}

/-- `LftMorph (Option.map σ) Γ Ξ'` as a class, so that the induction hypotheses of
    `subtypeBlock_collapse` are instantiated by unification. Proof-only. -/
class LftMorphI (σ : Lifetime → Lifetime) (Γ Ξ' : LftCtx) : Prop where
  out : LftMorph (Option.map σ) Γ Ξ'

theorem LftMorph.map_eq_getElem {α β γ : Type} {f : α → γ} {g : β → γ} {l₁ : List α}
    {l₂ : List β} (h : l₁.map f = l₂.map g) {k : Nat} (h₁ : k < l₁.length)
    (h₂ : k < l₂.length) : f l₁[k] = g l₂[k] := by
  have := congrArg (fun l => l[k]?) h
  simpa only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
    Option.map_some, Option.some.injEq] using this

/-- **The function-pointer step of a collapse, with instantiated source binders.** A
    fresh choice `(γ, β⃗, δ)` for a function-pointer rule at `Γ`, with instantiations `ι⃗`
    live in `Γ'''`, gives a fresh choice `(γ', β⃗', δ')` at `Ξ'` for the mapped pointers,
    with instantiations `σ₂(ι⃗)`, and a morphism `σ₂` between the premise contexts
    `Γ'''` sending the compared components at `Γ` to those at `Ξ'`. -/
theorem LftMorph.fnPtr_inst_step {σ : Lifetime → Lifetime} {Γ Ξ' : LftCtx}
    (h : LftMorph (Option.map σ) Γ Ξ') {v₀ v₁ : Value} {γ δ : Lifetime} {n n' : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    {βs ιs : List Lifetime}
    (hγ : γ ∉ Γ.lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes)
    (hv₀ : v₀.mapOptLifetimes (Γ.substDead γ) = .fnPtr n C τs τ)
    (hv₁ : v₁.mapOptLifetimes (Γ.substDead γ) = .fnPtr n' C' τs' τ')
    (hfr : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hδ : δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
      v₀.allLifetimes ∪ v₁.allLifetimes)
    (hιlive : ∀ ι ∈ ιs, LftLive (((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ι)
    (hsat : (((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).SatisfiesList
      (LftVarConstraint.openFree (ιs.map some) C)) :
    ∃ (γ' δ' : Lifetime) (βs' : List Lifetime) (σ₂ : Lifetime → Lifetime)
      (C₂ C₂' : List LftVarConstraint) (τs₂ τs₂' : List Value) (τ₂ τ₂' : Value),
      γ' ∉ Ξ'.lifetimes ∪ (v₀.substLifetimes σ).allLifetimes ∪
        (v₁.substLifetimes σ).allLifetimes ∧
      (v₀.substLifetimes σ).mapOptLifetimes (Ξ'.substDead γ') = .fnPtr n C₂ τs₂ τ₂ ∧
      (v₁.substLifetimes σ).mapOptLifetimes (Ξ'.substDead γ') = .fnPtr n' C₂' τs₂' τ₂' ∧
      Fresh n' βs' ((Ξ'.freshBelow γ').lifetimes ∪ (v₀.substLifetimes σ).allLifetimes ∪
        (v₁.substLifetimes σ).allLifetimes) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs'.map some) C₂') ∧
      δ' ∉ ((Ξ'.freshBelow γ').extend βs' (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪
        (v₀.substLifetimes σ).allLifetimes ∪ (v₁.substLifetimes σ).allLifetimes ∧
      LftMorph (Option.map σ₂)
        (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
        (((Ξ'.freshBelow γ').extend βs'
          (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') ∧
      (∀ ι ∈ ιs.map σ₂, LftLive (((Ξ'.freshBelow γ').extend βs'
          (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') ι) ∧
      (LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) C) →
        LftVarConstraint.Closed (LftVarConstraint.openBody ((ιs.map σ₂).map some) C₂)) ∧
      (((Ξ'.freshBelow γ').extend βs'
          (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ').SatisfiesList
        (LftVarConstraint.openFree ((ιs.map σ₂).map some) C₂) ∧
      τs₂.length = τs.length ∧ τs₂'.length = τs'.length ∧
      (∀ k (hk : k < τs'.length) (hk₂ : k < τs₂'.length),
        (τs'[k].openBody (βs.map some)).substLifetimes σ₂ = τs₂'[k].openBody (βs'.map some)) ∧
      (∀ k (hk : k < τs.length) (hk₂ : k < τs₂.length),
        (τs[k].openBody (ιs.map some)).substLifetimes σ₂ =
          τs₂[k].openBody ((ιs.map σ₂).map some)) ∧
      (τ'.openBody (βs.map some)).substLifetimes σ₂ = τ₂'.openBody (βs'.map some) ∧
      (τ.openBody (ιs.map some)).substLifetimes σ₂ = τ₂.openBody ((ιs.map σ₂).map some) := by
  obtain ⟨γ', βs', σ₁, C₂, C₂', τs₂, τs₂', τ₂, τ₂', hγ', hw₀, hw₁, hfr', hm, -, hτs', -, hτ', -,
    -, hcl', hτs₀, hτ₀, hC₀, hlive⟩ := h.fnPtr_step hγ hv₀ hv₁ hfr
  subst hτs₀ hτ₀ hC₀
  have hlv : ∀ (Θ : LftCtx) x, x ∈ Θ.live → x ∈ Θ.lifetimes := fun Θ x hx => by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx)
  -- `γ` and the `β⃗` are live in `Γ''`, hence distinct from `δ`
  obtain ⟨C₁, τs₁, τ₁, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
  have hv₁' := hv₁
  simp only [Value.mapOptLifetimes, Value.fnPtr.injEq] at hv₁'
  obtain ⟨-, rfl, rfl, rfl⟩ := hv₁'
  have hδΓ : δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).lifetimes := fun hm' =>
    hδ (Finset.mem_union_left _ (Finset.mem_union_left _ hm'))
  have hδγ : δ ≠ γ := fun he => hδΓ (by
    rw [he]; exact hlv _ _ (LftCtx.mem_extend_replaced_live hC' (Or.inl (Finset.mem_insert_self _ _))))
  have hδβ : δ ∉ βs := fun hm' => hδΓ (hlv _ _ (LftCtx.mem_extend_replaced_live hC' (Or.inr hm')))
  have hδv : ∀ v : Value, δ ∉ v.allLifetimes →
      δ ∉ (v.mapOptLifetimes (Γ.substDead γ)).allLifetimes := fun v hv hm' => by
    rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ γ v hm') with
      he | hm'
    · exact hδγ he
    · exact hv hm'
  have hδ₀ : δ ∉ (Value.fnPtr n C τs τ).allLifetimes := by
    rw [← hv₀]
    exact hδv v₀ (fun hm' => hδ (Finset.mem_union_left _ (Finset.mem_union_right _ hm')))
  have hδ₁ := hδv (.fnPtr n' C₁ τs₁ τ₁) (fun hm' => hδ (Finset.mem_union_right _ hm'))
  simp only [Value.mapOptLifetimes] at hδ₁
  -- the re-choice of `δ`
  set Y := (v₀.substLifetimes σ).allLifetimes ∪
    ((Value.fnPtr n' C₁ τs₁ τ₁).substLifetimes σ).allLifetimes ∪
    (Value.fnPtr n C τs τ).allLifetimes ∪
    ((Value.fnPtr n' C₁ τs₁ τ₁).mapOptLifetimes (Γ.substDead γ)).allLifetimes ∪ βs.toFinset
    with hY
  obtain ⟨δ', hδ'Y, -, -, hm₂, hlive₂⟩ := hm.freshBelow_rechoose (hlive hC') hδΓ Y
  simp only [hY, Value.mapOptLifetimes, Finset.mem_union, List.mem_toFinset, not_or] at hδ'Y
  obtain ⟨hδ'Ξ, ⟨⟨⟨hδ'w₀, hδ'w₁⟩, hδ'₀⟩, hδ'₁⟩, hδ'β⟩ := hδ'Y
  set σ₂ := σ₁ ∘ Equiv.swap δ δ' with hσ₂
  have hagV : ∀ x : Value, (∀ y ∈ x.allLifetimes, y ≠ δ ∧ y ≠ δ') →
      x.substLifetimes σ₂ = x.substLifetimes σ₁ := fun x hx =>
    Value.substLifetimes_congr x (fun y hy => by
      simp only [hσ₂, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne (hx y hy).1 (hx y hy).2])
  have hagC : ∀ C₃ : List LftVarConstraint,
      (∀ y ∈ LftVarConstraint.lifetimes C₃, y ≠ δ ∧ y ≠ δ') →
      LftVarConstraint.substLifetimes σ₂ C₃ = LftVarConstraint.substLifetimes σ₁ C₃ := by
    intro C₃ hC₃
    have hsw : LftVarConstraint.mapFree (Option.map (Equiv.swap δ δ')) C₃ = C₃ := by
      rw [← LftVarConstraint.substLifetimes_eq_mapFree]
      exact LftVarConstraint.substLifetimes_eq_self
        (fun y hy => Equiv.swap_apply_of_ne_of_ne (hC₃ y hy).1 (hC₃ y hy).2)
    rw [LftVarConstraint.substLifetimes_eq_mapFree, LftVarConstraint.substLifetimes_eq_mapFree,
      hσ₂, ← Option.map_comp_map,
      show (Option.map σ₁ ∘ Option.map (Equiv.swap δ δ')) =
        fun a => Option.map σ₁ (Option.map (Equiv.swap δ δ') a) from rfl,
      ← LftVarConstraint.mapFree_comp, hsw]
  obtain ⟨hC₀X, hτs₀X, hτ₀X⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
    (τs := τs) (τ := τ)
  obtain ⟨-, hτs₁X, hτ₁X⟩ := Value.allLifetimes_fnPtr_components (n := n')
    (C := LftVarConstraint.mapFree (Γ.substDead γ) C₁)
    (τs := τs₁.map (Value.mapOptLifetimes (Γ.substDead γ)))
    (τ := τ₁.mapOptLifetimes (Γ.substDead γ))
  have hne₀ : ∀ y ∈ (Value.fnPtr n C τs τ).allLifetimes, y ≠ δ ∧ y ≠ δ' :=
    fun y hy => ⟨fun he => hδ₀ (he ▸ hy), fun he => hδ'₀ (he ▸ hy)⟩
  have hne₁ : ∀ x : Value, (∀ y ∈ x.allLifetimes,
      y ∈ (Value.fnPtr n' (LftVarConstraint.mapFree (Γ.substDead γ) C₁)
        (τs₁.map (Value.mapOptLifetimes (Γ.substDead γ)))
        (τ₁.mapOptLifetimes (Γ.substDead γ))).allLifetimes) →
      ∀ y ∈ (x.openBody (βs.map some)).allLifetimes, y ≠ δ ∧ y ≠ δ' := by
    intro x hx y hy
    rcases Value.mem_allLifetimes_openBody hy with hy | hy
    · exact ⟨fun he => hδ₁ (he ▸ hx y hy), fun he => hδ'₁ (he ▸ hx y hy)⟩
    · exact ⟨fun he => hδβ (he ▸ hy), fun he => hδ'β (he ▸ hy)⟩
  have hlenτs₂' : τs₂'.length = (τs₁.map (Value.mapOptLifetimes (Γ.substDead γ))).length := by
    simpa only [List.length_map] using (congrArg List.length hτs').symm
  refine ⟨γ', δ', βs', σ₂, _, C₂', _, τs₂', _, τ₂', hγ', hw₀, hw₁, hfr', hcl' hC', ?_, hm₂,
    ?_, ?_, ?_, by simp only [List.length_map], hlenτs₂', ?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_union, not_or]
    exact ⟨⟨hδ'Ξ, hδ'w₀⟩, hδ'w₁⟩
  · intro ι hι
    obtain ⟨ι₀, hι₀, rfl⟩ := List.mem_map.mp hι
    exact hlive₂ ι₀ (hιlive ι₀ hι₀)
  · intro hcl
    rw [← hagC C (fun y hy => hne₀ y (hC₀X y hy)), ← LftVarConstraint.substLifetimes_openBody,
      LftVarConstraint.closed_substLifetimes_iff]
    exact hcl
  · intro c hc
    rw [← hagC C (fun y hy => hne₀ y (hC₀X y hy)), ← LftVarConstraint.substLifetimes_openFree] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc
    exact hm₂.lftLe (hsat c₀ hc₀)
  · intro k hk hk₂
    rw [hagV _ (hne₁ _ (hτs₁X _ (List.getElem_mem hk)))]
    exact LftMorph.map_eq_getElem hτs' hk hk₂
  · intro k hk hk₂
    rw [Value.substLifetimes_openBody, hagV _ (fun y hy => hne₀ y (hτs₀X _ (List.getElem_mem hk) y hy)),
      List.getElem_map]
  · rw [hagV _ (hne₁ _ hτ₁X)]
    exact hτ'
  · rw [Value.substLifetimes_openBody, hagV _ (fun y hy => hne₀ y (hτ₀X y hy))]

open LftMorph in
/-- **Collapse (R2).** Shared subtyping, subtyping and forgettability are preserved by a
    collapse morphism `LftMorph (Option.map σ) Γ Ξ'`. Template:
    `subtypeBlock_substLifetimes`; the function-pointer cases choose fresh lifetimes at
    `Ξ'` (`LftMorph.fnPtr_step`). -/
theorem subtypeBlock_collapse {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ'),
      (fun Γ τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [LftMorphI σ Γ Ξ'],
      SharedSubtype D Δ Ξ'
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) Γ τ τ' h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {τ τ' : Value}
      (h : Subtype D Δ Γ Α τ τ'), (fun Γ Α τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [LftMorphI σ Γ Ξ'],
      Subtype D Δ Ξ'
        (Α.image (Option.map σ))
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) Γ Α τ τ' h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Value}
      (h : Forgettable D Δ Γ Α inside τ), (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [LftMorphI σ Γ Ξ'],
      Forgettable D Δ Ξ'
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ)) Γ Α inside τ h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun Γ τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      SharedSubtype D Δ Ξ'
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      SharedSubtypeV D Δ Ξ' p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      Subtype D Δ Ξ'
        (Α.image (Option.map σ))
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      SubtypeV D Δ Ξ' p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      Forgettable D Δ Ξ'
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse,
    @Subtype.rec D Δ
      (fun Γ τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      SharedSubtype D Δ Ξ'
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      SharedSubtypeV D Δ Ξ' p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      Subtype D Δ Ξ'
        (Α.image (Option.map σ))
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      SubtypeV D Δ Ξ' p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      Forgettable D Δ Ξ'
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse,
    @Forgettable.rec D Δ
      (fun Γ τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      SharedSubtype D Δ Ξ'
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      SharedSubtypeV D Δ Ξ' p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      Subtype D Δ Ξ'
        (Α.image (Option.map σ))
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      SubtypeV D Δ Ξ' p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      Forgettable D Δ Ξ'
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse⟩
  case sLiteralValue =>
      intros
      rename_i hs ht σ Ξ' hσ
      subst hs; subst ht
      simpa [Value.substLifetimes, Literal.Val.toType] using
        (SharedSubtype.literalValue (D := D) (Δ := Δ)
          (Γ := Ξ') rfl rfl)
  case sSymbolicElim =>
      intros
      rename_i hs ht σ Ξ' hσ
      subst hs; subst ht
      simp only [Value.substLifetimes]
      exact .symbolicElim rfl rfl
  case sSymbolicSubtype =>
      intros
      rename_i hs ht hsub ih σ Ξ' hσ
      subst hs; subst ht
      have ih := ih (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl ih
  case sIfThenElse =>
      intros
      rename_i hs ht h₀ h₁ ih₀ ih₁ σ Ξ' hσ
      subst hs; subst ht
      simp only [Value.substLifetimes]
      exact .ifThenElse rfl rfl ih₀ ih₁
  case sResLoan =>
      intros
      rename_i hv hw ha hb hp hwp hc hf ihc ihf σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl rfl (hσ.out.lftLe ha) (hσ.out.lftLe hb)
        (Compat.substLifetimes σ hp) (hwp.substLifetimes σ) ihc ihf
  case sResBorrow =>
      intros
      rename_i hv hw ha hb _ _ hwf ihp ihf σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl rfl (hσ.out.lftLe ha) (hσ.out.lftLe hb)
        ihp ihf (hwf.substLifetimes σ)
  case sResLoanActivate =>
      intros
      rename_i hv hw hd hpc hcf σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoanActivate rfl rfl (hσ.out.lftDead hd)
        (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hcf)
  case sResBorrowActivate =>
      intros
      rename_i hv hw hd σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrowActivate rfl rfl (hσ.out.lftDead hd)
  case sResLoanDeadRight =>
      intros
      rename_i hv hw hd hpc hcf hwp hwc σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoanDeadRight rfl rfl (hσ.out.lftDead hd)
        (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hcf)
        (hwp.substLifetimes σ) (hwc.substLifetimes σ)
  case sResBorrowRight =>
      intros
      rename_i hv hw σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrowRight rfl rfl
  case sRefl =>
      intros
      rename_i heq σ Ξ' hσ
      subst_vars
      exact .refl rfl
  case sTransRule =>
      intros
      rename_i h₀ h₁ ih₀ ih₁ σ Ξ' hσ
      exact .transRule ih₀ ih₁
  case sMutBorrow =>
      intros
      rename_i h₀ h₁ hle _ hwf _ ihp ih σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl rfl
        (hσ.out.lftLe hle) ihp (hwf.substLifetimes σ) ih
  case sShrBorrow =>
      intros
      rename_i h₀ h₁ hle _ ih σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl rfl
        (hσ.out.lftLe hle) ih
  case sMutLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl rfl
        (hσ.out.lftLe hle) ih
  case sShrLoan =>
      intros
      rename_i h₀ h₁ _ ih σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl rfl ih
  case sBox =>
      intros
      rename_i h₀ h₁ _ ih σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes]
      exact .box rfl rfl ih
  case sTuple =>
      intros
      rename_i h₀ h₁ hlen hcomponents ih σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi) (σ := σ) (Ξ' := Ξ')
        simpa only [List.getElem_map] using hcomponent)
  case sBot =>
      intros
      rename_i h₀ h₁ hc hwf σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes]
      exact .bot rfl rfl (Compat.substLifetimes σ hc) (hwf.substLifetimes σ)
  case sMutLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hdead _ ih σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanDeadLeft rfl rfl
        (hσ.out.lftDead hdead) ih
  case sShrLoanLeft =>
      intros
      rename_i h₀ h₁ _ ih σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanLeft rfl rfl ih
  case sMutLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ Ξ' hσ
      subst_vars
      have ih := ih (σ := σ) (hσ := ⟨hσ.out.kill _⟩)
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanRight rfl rfl ih
  case sShrLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanRight rfl rfl ih
  case sAdt =>
      intros
      rename_i h₀ h₁ hd hlenα hlfts hlenτ _ hcontra hcall ih σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adt rfl rfl hd (by simpa)
        (fun i hi => ?_) (by simpa) (fun j hj => ?_)
        (fun j hj => by
          simpa only [List.getElem_map] using
            (hcontra j (by simpa using hj)).substLifetimes σ)
        (fun j hj hcj => ?_)
      · have hlft := hlfts i (by simpa using hi)
        simpa only [List.getElem_map] using
          hσ.out.lftComp hlft
      · have harg := ih (σ := σ) (Ξ' := Ξ') j (by simpa using hj)
        simpa only [List.getElem_map] using harg
      · obtain ⟨hc, hc'⟩ := hcall j (by simpa using hj) hcj
        simp only [List.getElem_map]
        exact ⟨hc.substLifetimesMap σ, hc'.substLifetimesMap σ⟩
  case sCons =>
      intros
      rename_i h₀ h₁ hlenτ hargs hwf hlenυ _ ihυ σ Ξ' hσ
      subst_vars
      simp only [Value.substLifetimes]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
        (fun j hj => by
          simpa only [List.getElem_map] using (hwf j (by simpa using hj)).substLifetimes σ)
        (by simpa) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) (Ξ' := Ξ') k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case sConsAdt =>
      intros
      rename_i h₀ h₁ hd hα hlenτ hargs hcall hwf' hn hfields hlenυ hsubs ihυ σ Ξ' hσ
      subst h₀; subst h₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcall j (by simpa using hj) hcj).substLifetimesMap σ)
        (fun j hj => by
          simpa only [List.getElem_map] using
            (hwf' j (by simpa using hj)).substLifetimes σ) hn
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
      · intro j hj
        simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) (Ξ' := Ξ') k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case sAdtStruct =>
      intros
      rename_i h₀ h₁ hd hα hone hlenτ hargs hcall hwf hwf' hfields hlenυ hsubs ihυ σ Ξ' hσ
      subst h₀; subst h₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adtStruct rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcall j (by simpa using hj) hcj).substLifetimesMap σ)
        (fun j hj => by
          simpa only [List.getElem_map] using (hwf j (by simpa using hj)).substLifetimes σ)
        (fun j hj => by
          simpa only [List.getElem_map] using (hwf' j (by simpa using hj)).substLifetimes σ)
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
      · intro j hj
        simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) (Ξ' := Ξ') k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case sCovariant =>
      intros
      rename_i _ ih σ Ξ' hσ
      exact .covariant ih
  case sContravariant =>
      intros
      rename_i _ ih σ Ξ' hσ
      exact .contravariant ih
  case sInvariant =>
      intros
      rename_i _ _ ih ih' σ Ξ' hσ
      exact .invariant ih ih'
  case literalValue =>
      intro Γ Α v₀ v₁ lit hs ht σ Ξ' hσ
      subst hs; subst ht
      simpa [Value.substLifetimes, Literal.Val.toType] using
        (Subtype.literalValue (D := D) (Δ := Δ)
          (Γ := Ξ') (Α := Α.image (Option.map σ)) rfl rfl)
  case symbolicElim =>
      intros
      rename_i hs ht σ Ξ' hσ
      subst hs; subst ht
      simp only [Value.substLifetimes]
      exact .symbolicElim rfl rfl
  case symbolicSubtype =>
      intros
      rename_i hs ht hsub ih σ Ξ' hσ
      subst hs; subst ht
      have ih := ih (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl ih
  case ifThenElse =>
      intros
      rename_i hs ht h₀ h₁ ih₀ ih₁ σ Ξ' hσ
      subst hs; subst ht
      simp only [Value.substLifetimes]
      exact .ifThenElse rfl rfl ih₀ ih₁
  case fsymbolic =>
      intros
      rename_i hs σ Ξ' hσ
      subst hs
      simp only [Value.substLifetimes]
      exact .symbolic rfl
  case fifThenElse =>
      intros
      rename_i hs h₀ h₁ ih₀ ih₁ σ Ξ' hσ
      subst hs
      simp only [Value.substLifetimes]
      exact .ifThenElse rfl ih₀ ih₁
  case resLoan =>
      intro Γ Α v₀ v₁ α α' β β' p p' c c' f f' hv hw ha hb hp hwp hc hf ihp ihc ihf σ Ξ' hσ
      subst hv; subst hw
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl rfl (hσ.out.lftLe ha) (hσ.out.lftLe hb)
        (by simpa using ihp (σ := σ) (Ξ' := Ξ') (hσ := hσ))
        (hwp.substLifetimes σ)
        ((ihc (σ := σ) (Ξ' := Ξ') (hσ := hσ)).change_alpha (hσ.out.filterLe_image)) ihf
  case resBorrow =>
      intro Γ Α v₀ v₁ α α' β β' p p' f f' hv hw ha hb hp hf hwf ihp ihf σ Ξ' hσ
      subst hv; subst hw
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl rfl (hσ.out.lftLe ha) (hσ.out.lftLe hb)
        ((ihp (σ := σ) (Ξ' := Ξ') (hσ := hσ)).change_alpha (hσ.out.filterLe_image))
        (by simpa using ihf (σ := σ) (Ξ' := Ξ') (hσ := hσ)) (hwf.substLifetimes σ)
  case resLoanActivate =>
      intro Γ Α v₀ v₁ α β p c f hv hw hd hcf hfg ihfg σ Ξ' hσ
      subst hv; subst hw
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoanActivate rfl rfl (hσ.out.lftDead hd)
        (Compat.substLifetimes σ hcf)
        (by simpa only [Value.substLifetimes, LftVar.map_rename_bind, Finset.image_empty] using ihfg (σ := σ) (Ξ' := Ξ') (hσ := hσ))
  case resBorrowActivate =>
      intro Γ Α v₀ v₁ α β p f hv hw hd σ Ξ' hσ
      subst hv; subst hw
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrowActivate rfl rfl (hσ.out.lftDead hd)
  case resLoanDeadRight =>
      intro Γ Α v₀ v₁ α β p c f hv hw hd hpc hcf hwp hwc σ Ξ' hσ
      subst hv; subst hw
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoanDeadRight rfl rfl (hσ.out.lftDead hd)
        (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hcf)
        (hwp.substLifetimes σ) (hwc.substLifetimes σ)
  case resBorrowRight =>
      intro Γ Α v₀ v₁ α β p f hv hw σ Ξ' hσ
      subst hv; subst hw
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrowRight rfl rfl
  case fresLoan =>
      intro Γ Α inside v α β p c f hv hc hf ihc ihf σ Ξ' hσ
      subst hv
      have hfuture := ihf (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      have ihc := ihc (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at hfuture ihc ⊢
      exact .resLoan rfl ihc hfuture
  case fresBorrow =>
      intro Γ Α inside v α β p f hv hf ih σ Ξ' hσ
      subst hv
      have ih := ih (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrow rfl ih
  case refl =>
      intros
      rename_i h₀ σ Ξ' hσ
      subst h₀
      exact .refl rfl
  case transRule =>
      intros
      rename_i ih₀ ih₁ σ Ξ' hσ
      exact .transRule ih₀ ih₁
  case mutBorrow =>
      intros
      rename_i h₀ h₁ hle _ hwf _ ihp ihc σ Ξ' hσ
      subst h₀
      subst h₁
      have ihp := ihp (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Finset.image_empty] at ihp
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl rfl
        (hσ.out.lftLe hle) ihp (hwf.substLifetimes σ)
        ((ihc (σ := σ) (Ξ' := Ξ') (hσ := hσ)).change_alpha (hσ.out.filterLe_image))
  case shrBorrow =>
      intros
      rename_i h₀ h₁ hle hshared ihs σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl rfl
        (hσ.out.lftLe hle)
        (ihs (hσ := hσ))
  case mutLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl rfl
        (hσ.out.lftLe hle) ih
  case shrLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      have ih := ih (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Finset.image_insert] at ih
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl rfl
        (hσ.out.lftLe hle) ih
  case shrLoanSubsumed =>
      /- Subtype-SharedLoan-Subsumed: the witness `β ∈ Α` travels into the
         renamed index by `Finset.mem_image_of_mem`. -/
      intros
      rename_i h₀ h₁ hmem hle _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanSubsumed rfl rfl
        (Finset.mem_image_of_mem (Option.map σ) hmem)
        (hσ.out.lftLe hle) ih
  case box =>
      intros
      rename_i h₀ h₁ _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes]
      exact .box rfl rfl ih
  case tuple =>
      intros
      rename_i τs τs' h₀ h₁ hlen _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi) (σ := σ) (Ξ' := Ξ')
        simpa only [List.getElem_map] using hcomponent)
  case bot =>
      intros
      rename_i h₀ h₁ _ hc hwf ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes]
      exact .bot rfl rfl ih (Compat.substLifetimes σ hc) (hwf.substLifetimes σ)
  case mutLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hdead _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanDeadLeft rfl rfl
        (hσ.out.lftDead hdead) ih
  case shrLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hdead _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanDeadLeft rfl rfl
        (hσ.out.lftDead hdead) ih
  case mutLoanRight =>
      intros
      rename_i h₀ h₁ _ _ ihinner ihforget σ Ξ' hσ
      subst h₀
      subst h₁
      have ihinner := ihinner (σ := σ) (hσ := ⟨hσ.out.kill _⟩)
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanRight rfl rfl ihinner ihforget
  case mutLoanSame =>
      intros
      rename_i h₀ h₁ _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanSame rfl rfl ih
  case shrLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      have ih := ih (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Finset.image_insert] at ih
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanRight rfl rfl ih
  case adt =>
      intros
      rename_i h₀ h₁ hd hlenα hlfts hlenτ _ hcontra hcall ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adt rfl rfl hd (by simpa)
        (fun i hi => ?_) (by simpa) (fun j hj => ?_)
        (fun j hj => by
          simpa only [List.getElem_map] using
            (hcontra j (by simpa using hj)).substLifetimes σ)
        (fun j hj hcj => ?_)
      · have hlft := hlfts i (by simpa using hi)
        simpa only [List.getElem_map] using
          hσ.out.lftComp hlft
      · have harg := ih (σ := σ) (Ξ' := Ξ') j (by simpa using hj)
        simpa only [List.getElem_map] using harg
      · obtain ⟨hc, hc'⟩ := hcall j (by simpa using hj) hcj
        simp only [List.getElem_map]
        exact ⟨hc.substLifetimesMap σ, hc'.substLifetimesMap σ⟩
  case cons =>
      intros
      rename_i h₀ h₁ hlenτ hargs hwf hlenυ hsubs ihυ σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
        (fun j hj => by
          simpa only [List.getElem_map] using (hwf j (by simpa using hj)).substLifetimes σ)
        (by simpa) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) (Ξ' := Ξ') k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case consAdt =>
      intros
      rename_i h₀ h₁ hd hα hlenτ hargs hcall hwf' hn hfields hlenυ hsubs ihυ σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcall j (by simpa using hj) hcj).substLifetimesMap σ)
        (fun j hj => by
          simpa only [List.getElem_map] using
            (hwf' j (by simpa using hj)).substLifetimes σ) hn
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
      · intro j hj
        simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) (Ξ' := Ξ') k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case adtStruct =>
      intros
      rename_i h₀ h₁ hd hα hone hlenτ hargs hcall hwf hwf' hfields hlenυ hsubs ihυ σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adtStruct rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            (hcall j (by simpa using hj) hcj).substLifetimesMap σ)
        (fun j hj => by
          simpa only [List.getElem_map] using (hwf j (by simpa using hj)).substLifetimes σ)
        (fun j hj => by
          simpa only [List.getElem_map] using (hwf' j (by simpa using hj)).substLifetimes σ)
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
      · intro j hj
        simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) (Ξ' := Ξ') k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case covariant =>
      intros
      rename_i ih σ Ξ' hσ
      exact .covariant ih
  case contravariant =>
      intros
      rename_i ih σ Ξ' hσ
      exact .contravariant ih
  case invariant =>
      intros
      rename_i ih ih' σ Ξ' hσ
      exact .invariant ih ih'
  case fvar =>
      intros
      rename_i hτ hconstraint σ Ξ' hσ
      subst hτ
      simp only [Value.substLifetimes]
      exact .var rfl hconstraint
  case fbox =>
      intros
      rename_i hτ _ ih σ Ξ' hσ
      subst hτ
      simp only [Value.substLifetimes]
      exact .box rfl ih
  case ftuple =>
      intros
      rename_i hτ _ ih σ Ξ' hσ
      subst hτ
      simp only [Value.substLifetimes]
      exact .tuple rfl (fun i hi => by
        have hcomponent := ih i (by simpa using hi) (σ := σ) (Ξ' := Ξ')
        simpa only [List.getElem_map] using hcomponent)
  case flit =>
      intros
      rename_i hτ σ Ξ' hσ
      subst hτ
      simp only [Value.substLifetimes]
      exact .lit rfl
  case fmutBorrow =>
      intros
      rename_i hτ _ _ ihsub ihinner σ Ξ' hσ
      subst hτ
      have ihsub := ihsub (σ := σ) (hσ := ⟨hσ.out.kill _⟩)
      have ihinner := ihinner (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Finset.image_empty] at ihsub ihinner
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl ihsub ihinner
  case fshrBorrow =>
      intros
      rename_i hτ σ Ξ' hσ
      subst hτ
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl
  case fmutLoan =>
      intros
      rename_i hτ _ hallow ih σ Ξ' hσ
      subst hτ
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl ih
        (hallow.imp_right hσ.out.lftDead)
  case fshrLoan =>
      /- Forgettable-SharedLoan's third disjunct travels with the index: the
         subsuming lifetime `γ ∈ Α` becomes `γ.map σ ∈ Α.image (Option.map σ)`. -/
      intros
      rename_i hτ _ hallow ih σ Ξ' hσ
      subst hτ
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      refine .shrLoan rfl ih ?_
      rcases hallow with hin | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl (hσ.out.lftDead hdead))
      · exact Or.inr (Or.inr
          ⟨γ.map σ,
            Finset.mem_image_of_mem (Option.map σ) hγ,
            hσ.out.lftLe hle⟩)
  case fadt =>
      intros
      rename_i hτ hd hlenα hlenτ hlft _ ih σ Ξ' hσ
      subst hτ
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ)
        (hσ.out.adtLftForgettable hlft)
        (fun j hj hC => ?_)
      have harg := ih (σ := σ) (Ξ' := Ξ') j (by simpa using hj) hC
      simp only [Finset.image_empty] at harg
      simpa only [List.getElem_map] using harg
  case fstruct =>
      intros
      rename_i hτ hd hlenα hlenτ hone hτf _ ih σ Ξ' hσ
      subst hτ
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_)
      have hfield := ih (σ := σ) (Ξ' := Ξ') k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fcons =>
      intros
      rename_i hτ hd hlenτ hn hlenυ hfields ih σ Ξ' hσ
      subst hτ
      simp only [Value.substLifetimes]
      refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
        (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
      have hfield := ih (σ := σ) (Ξ' := Ξ') k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fbot =>
      intros
      rename_i hτ σ Ξ' hσ
      subst hτ
      simp only [Value.substLifetimes]
      exact .bot rfl

  case sFnPtr =>
      /- A fresh choice at `Ξ'` and the morphism between the premise contexts
         (`LftMorph.fnPtr_inst_step`). -/
      intro Γ Γ_fb Γ' Γ₃ v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs hcs hcs' hwf' hγ hΓ_fb hv₀ hv₁ hlen
        hfr hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret σ Ξ' hσ
      subst hΓ_fb hΓ' hΓ₃
      obtain ⟨γ', δ', βs', σ₂, C₂, C₂', τs₂, τs₂', τ₂, τ₂', hγ', hw₀, hw₁, hfr', hcl', hδ', hm,
        hlive', hclι, hsat', hlen₀, hlen₁, hτs', hτs, hτ', hτ⟩ :=
        hσ.out.fnPtr_inst_step hγ hv₀ hv₁ hfr hC' hδ hιlive hsat
      refine .fnPtr (ιs := ιs.map σ₂) (hcs.substLifetimesMap σ) (hcs'.substLifetimesMap σ)
        (hwf'.substLifetimes σ) hγ' rfl hw₀ hw₁ (by omega) hfr' hcl' rfl hδ' rfl
        (by simp only [List.length_map, hιlen]) hlive' (hclι hC) hsat' ?_ ?_
      · intro k hk
        have hk₀ : k < τs.length := by omega
        have hk₁ : k < τs'.length := by omega
        have ih := ihargs k hk₀ (σ := σ₂) (hσ := ⟨hm⟩)
        rw [hτs' k hk₁ (by omega), hτs k hk₀ hk] at ih
        exact ih
      · have ih := ihret (σ := σ₂) (hσ := ⟨hm⟩)
        rw [hτ, hτ'] at ih
        exact ih
  case fnPtr =>
      /- A fresh choice at `Ξ'` and the morphism between the premise contexts
         (`LftMorph.fnPtr_inst_step`). -/
      intro Γ Γ_fb Γ' Γ₃ Α v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs hcs hcs' hwf' hγ hΓ_fb hv₀ hv₁ hlen
        hfr hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret σ Ξ' hσ
      subst hΓ_fb hΓ' hΓ₃
      obtain ⟨γ', δ', βs', σ₂, C₂, C₂', τs₂, τs₂', τ₂, τ₂', hγ', hw₀, hw₁, hfr', hcl', hδ', hm,
        hlive', hclι, hsat', hlen₀, hlen₁, hτs', hτs, hτ', hτ⟩ :=
        hσ.out.fnPtr_inst_step hγ hv₀ hv₁ hfr hC' hδ hιlive hsat
      refine .fnPtr (ιs := ιs.map σ₂) (hcs.substLifetimesMap σ) (hcs'.substLifetimesMap σ)
        (hwf'.substLifetimes σ) hγ' rfl hw₀ hw₁ (by omega) hfr' hcl' rfl hδ' rfl
        (by simp only [List.length_map, hιlen]) hlive' (hclι hC) hsat' ?_ ?_
      · intro k hk
        have hk₀ : k < τs.length := by omega
        have hk₁ : k < τs'.length := by omega
        have ih := ihargs k hk₀ (σ := σ₂) (hσ := ⟨hm⟩)
        rw [hτs' k hk₁ (by omega), hτs k hk₀ hk, Finset.image_empty] at ih
        exact ih
      · have ih := ihret (σ := σ₂) (hσ := ⟨hm⟩)
        rw [hτ, hτ', Finset.image_empty] at ih
        exact ih
  case ffnPtr =>
      intros
      rename_i hv σ Ξ' hσ
      subst hv
      simp only [Value.substLifetimes]
      exact .fnPtr rfl

/-- Shared subtyping is preserved by a collapse morphism. -/
theorem SharedSubtype.collapse {Δ : TyVarCtx} {Γ Ξ' : LftCtx} {σ : Lifetime → Lifetime}
    {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁) (hσ : LftMorph (Option.map σ) Γ Ξ') :
    SharedSubtype D Δ Ξ' (v₀.substLifetimes σ) (v₁.substLifetimes σ) :=
  haveI : LftMorphI σ Γ Ξ' := ⟨hσ⟩
  subtypeBlock_collapse.1 h

/-- Subtyping is preserved by a collapse morphism. -/
theorem Subtype.collapse {Δ : TyVarCtx} {Γ Ξ' : LftCtx} {Α : LftSet} {σ : Lifetime → Lifetime}
    {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁) (hσ : LftMorph (Option.map σ) Γ Ξ') :
    Subtype D Δ Ξ' (Α.image (Option.map σ)) (v₀.substLifetimes σ) (v₁.substLifetimes σ) :=
  haveI : LftMorphI σ Γ Ξ' := ⟨hσ⟩
  subtypeBlock_collapse.2.1 h

/-- Forgettability is preserved by a collapse morphism. -/
theorem Forgettable.collapse {Δ : TyVarCtx} {Γ Ξ' : LftCtx} {Α : LftSet} {inside : Bool}
    {σ : Lifetime → Lifetime} {v : Value} (h : Forgettable D Δ Γ Α inside v)
    (hσ : LftMorph (Option.map σ) Γ Ξ') :
    Forgettable D Δ Ξ' (Α.image (Option.map σ)) inside (v.substLifetimes σ) :=
  haveI : LftMorphI σ Γ Ξ' := ⟨hσ⟩
  subtypeBlock_collapse.2.2 h

/-- **Context weakening for `SharedSubtype-FnPtr`.** The premises, which hold in
    every weakening of the opened context, give the rule in any weakening of the
    context: the source derivation is mapped along the identity collapse
    (`subtypeBlock_collapse`). -/
theorem SharedSubtype.fnPtr_of_ctxLe {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ'' : LftCtx}
    (hle : Ctx.Le Γ Γ'') {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} {βs ιs : List Lifetime} {τ_fn τ'_fn : Value}
    (hcs : τ_fn.Callable D Δ) (hcs' : τ'_fn.Callable D Δ) (hwf' : τ'_fn.WellFormed D Δ)
    {γ δ : Lifetime} (hγ : γ ∉ Γ.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes)
    (hv₀ : τ_fn.mapOptLifetimes (Γ.substDead γ) = .fnPtr n C τs τ)
    (hv₁ : τ'_fn.mapOptLifetimes (Γ.substDead γ) = .fnPtr n' C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hδ : δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
      τ_fn.allLifetimes ∪ τ'_fn.allLifetimes)
    (hιlen : ιs.length = n)
    (hιlive : ∀ ι ∈ ιs, LftLive (((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ι)
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) C))
    (hsat : (((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).SatisfiesList
      (LftVarConstraint.openFree (ιs.map some) C))
    (hargs : ∀ k (hk : k < τs.length) (Γ₂ : LftCtx),
      Ctx.Le (((Γ.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) Γ₂ →
      SharedSubtype D Δ Γ₂ (τs'[k].openBody (βs.map some)) (τs[k].openBody (ιs.map some)))
    (hret : ∀ (Γ₂ : LftCtx),
      Ctx.Le (((Γ.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) Γ₂ →
      SharedSubtype D Δ Γ₂ (τ.openBody (ιs.map some)) (τ'.openBody (βs.map some))) :
    SharedSubtype D Δ Γ'' τ_fn τ'_fn := by
  have hsrc : SharedSubtype D Δ Γ τ_fn τ'_fn :=
    .fnPtr hcs hcs' hwf' hγ rfl hv₀ hv₁ hlen hfr hC' rfl hδ rfl hιlen hιlive hC hsat
      (fun k hk => hargs k hk _ (Ctx.Le.refl _)) (hret _ (Ctx.Le.refl _))
  have := (hsrc.collapse (σ := id) (by rw [Option.map_id]; exact LftMorph.of_ctxLe hle))
  simpa only [Value.substLifetimes_id] using this

/-- **Context weakening for `Subtype-FnPtr`.** The premises, which hold in
    every weakening of the opened context, give the rule in any weakening of the
    context: the source derivation is mapped along the identity collapse
    (`subtypeBlock_collapse`). -/
theorem Subtype.fnPtr_of_ctxLe {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ'' : LftCtx}
    (hle : Ctx.Le Γ Γ'') {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} {βs ιs : List Lifetime} {τ_fn τ'_fn : Value}
    (hcs : τ_fn.Callable D Δ) (hcs' : τ'_fn.Callable D Δ) (hwf' : τ'_fn.WellFormed D Δ)
    {γ δ : Lifetime} (hγ : γ ∉ Γ.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes)
    (hv₀ : τ_fn.mapOptLifetimes (Γ.substDead γ) = .fnPtr n C τs τ)
    (hv₁ : τ'_fn.mapOptLifetimes (Γ.substDead γ) = .fnPtr n' C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hδ : δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
      τ_fn.allLifetimes ∪ τ'_fn.allLifetimes)
    (hιlen : ιs.length = n)
    (hιlive : ∀ ι ∈ ιs, LftLive (((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ι)
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) C))
    (hsat : (((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).SatisfiesList
      (LftVarConstraint.openFree (ιs.map some) C))
    (hargs : ∀ k (hk : k < τs.length) (Γ₂ : LftCtx),
      Ctx.Le (((Γ.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) Γ₂ →
      Subtype D Δ Γ₂ ∅ (τs'[k].openBody (βs.map some)) (τs[k].openBody (ιs.map some)))
    (hret : ∀ (Γ₂ : LftCtx),
      Ctx.Le (((Γ.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) Γ₂ →
      Subtype D Δ Γ₂ ∅ (τ.openBody (ιs.map some)) (τ'.openBody (βs.map some))) :
    ∀ {Α : LftSet}, Subtype D Δ Γ'' Α τ_fn τ'_fn := by
  intro Α
  have hsrc : Subtype D Δ Γ Α τ_fn τ'_fn :=
    .fnPtr hcs hcs' hwf' hγ rfl hv₀ hv₁ hlen hfr hC' rfl hδ rfl hιlen hιlive hC hsat
      (fun k hk => hargs k hk _ (Ctx.Le.refl _)) (hret _ (Ctx.Le.refl _))
  have := (hsrc.collapse (σ := id) (by rw [Option.map_id]; exact LftMorph.of_ctxLe hle))
  simpa only [Value.substLifetimes_id, Option.map_id, Finset.image_id] using this

end BorrowCheck.BC

end
