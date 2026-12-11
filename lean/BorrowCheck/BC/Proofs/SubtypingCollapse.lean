/-
  BorrowCheck.BC.Proofs.SubtypingCollapse — subtyping is preserved by the collapse
  morphisms `LftMorph` (R2): a derivation at `Γ` maps along `σ` to a derivation at `Ξ'`
  whenever `LftMorph (Option.map σ) Γ Ξ'`. With `σ = id` this is context weakening
  (`Ctx.Le`); in general `σ` may identify lifetimes (it collapses lifetimes killed by the
  weakening). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.FnPtrInst
public import BorrowCheck.BC.Proofs.OpenMap

@[expose] public section

open scoped Classical

namespace BorrowCheck.BC

namespace LftMorph

/-- **The function-pointer step of a collapse.** A fresh choice `(γ, β⃗)` for a
    function-pointer rule at `Γ` gives a fresh choice `(γ', β⃗')` at `Ξ'` for the mapped
    pointers, and a morphism `σ₁` between the opened premise contexts sending the opened
    components and constraints at `Γ` to those at `Ξ'`. -/
theorem fnPtr_step {σ : Lifetime → Lifetime} {Γ Ξ' : LftCtx}
    (h : LftMorph (Option.map σ) Γ Ξ') {v₀ v₁ : Ty} {γ : Lifetime} {n n' : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Ty} {τ τ' : Ty} {βs : List Lifetime}
    (hγ : γ ∉ Γ.lifetimes ∪ v₀.lifetimes ∪ v₁.lifetimes)
    (hv₀ : v₀.mapOptLifetimes (Γ.replaceDead γ) = .fnPtr n C τs τ)
    (hv₁ : v₁.mapOptLifetimes (Γ.replaceDead γ) = .fnPtr n' C' τs' τ')
    (hfr : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ v₀.lifetimes ∪ v₁.lifetimes)) :
    ∃ (γ' : Lifetime) (βs' : List Lifetime) (σ₁ : Lifetime → Lifetime)
      (C₂ C₂' : List LftVarConstraint) (τs₂ τs₂' : List Ty) (τ₂ τ₂' : Ty),
      γ' ∉ Ξ'.lifetimes ∪ (v₀.substLifetimes σ).fullLifetimes ∪
        (v₁.substLifetimes σ).fullLifetimes ∧
      (v₀.substLifetimes σ).mapOptLifetimes (Ξ'.replaceDead γ') = .fnPtr n C₂ τs₂ τ₂ ∧
      (v₁.substLifetimes σ).mapOptLifetimes (Ξ'.replaceDead γ') = .fnPtr n' C₂' τs₂' τ₂' ∧
      Fresh n' βs' ((Ξ'.freshBelow γ').lifetimes ∪ (v₀.substLifetimes σ).fullLifetimes ∪
        (v₁.substLifetimes σ).fullLifetimes) ∧
      LftMorph (Option.map σ₁)
        ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C'))
        ((Ξ'.freshBelow γ').extend βs' (LftVarConstraint.openFree (βs'.map some) C₂')) ∧
      τs.map (fun x => (x.open (βs.map some)).substLifetimes σ₁) =
        τs₂.map (fun x => x.open (βs'.map some)) ∧
      τs'.map (fun x => (x.open (βs.map some)).substLifetimes σ₁) =
        τs₂'.map (fun x => x.open (βs'.map some)) ∧
      (τ.open (βs.map some)).substLifetimes σ₁ = τ₂.open (βs'.map some) ∧
      (τ'.open (βs.map some)).substLifetimes σ₁ = τ₂'.open (βs'.map some) ∧
      (LftVarConstraint.openFree (βs.map some) C).map (optMap (Option.map σ₁)) =
        LftVarConstraint.openFree (βs'.map some) C₂ ∧
      (LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C) →
        LftVarConstraint.Closed (LftVarConstraint.open (βs'.map some) 0 C₂)) ∧
      (LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C') →
        LftVarConstraint.Closed (LftVarConstraint.open (βs'.map some) 0 C₂')) ∧
      τs.map (Ty.substLifetimes σ₁) = τs₂ ∧ τ.substLifetimes σ₁ = τ₂ ∧
      LftVarConstraint.substLifetimes σ₁ C = C₂ ∧
      (LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C') →
        ∀ x ∈ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).live,
          σ₁ x ∈ ((Ξ'.freshBelow γ').extend βs'
            (LftVarConstraint.openFree (βs'.map some) C₂')).live) := by
  obtain ⟨C₀, τs₀, τ₀, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₀
  obtain ⟨C₁, τs₁, τ₁, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₁
  simp only [Ty.mapOptLifetimes, Ty.fnPtr.injEq] at hv₀ hv₁
  obtain ⟨-, rfl, rfl, rfl⟩ := hv₀
  obtain ⟨-, rfl, rfl, rfl⟩ := hv₁
  have hlive : ∀ (Ξ : LftCtx) x, x ∈ Ξ.live → x ∈ Ξ.lifetimes := fun Ξ x hx => by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hx
  set X := (Ty.fnPtr n C₀ τs₀ τ₀).lifetimes ∪ (Ty.fnPtr n' C₁ τs₁ τ₁).lifetimes
    with hX
  obtain ⟨S, hS⟩ := h.cofin
  set B := Γ.lifetimes ∪ X ∪ Ξ'.lifetimes ∪
    ((Ty.fnPtr n C₀ τs₀ τ₀).substLifetimes σ).fullLifetimes ∪
    ((Ty.fnPtr n' C₁ τs₁ τ₁).substLifetimes σ).fullLifetimes ∪ S with hB
  obtain ⟨γ', hγ'⟩ := Infinite.exists_notMem_finset B
  obtain ⟨βs', hlen', hnd', hβs'⟩ := Lifetime.exists_fresh_list
    (insert γ' B ∪ (Ξ'.freshBelow γ').lifetimes ∪ (Γ.freshBelow γ').lifetimes) n'
  simp only [hB, Finset.mem_union, not_or] at hγ'
  obtain ⟨⟨⟨⟨⟨hγ'Γ, hγ'X⟩, hγ'Ξ⟩, hγ'w₀⟩, hγ'w₁⟩, hγ'S⟩ := hγ'
  have hβ' : ∀ β ∈ βs', β ≠ γ' ∧ β ∉ Γ.lifetimes ∧ β ∉ X ∧ β ∉ S ∧
      β ∉ (Ξ'.freshBelow γ').lifetimes ∧ β ∉ (Γ.freshBelow γ').lifetimes ∧
      β ∉ ((Ty.fnPtr n C₀ τs₀ τ₀).substLifetimes σ).fullLifetimes ∧
      β ∉ ((Ty.fnPtr n' C₁ τs₁ τ₁).substLifetimes σ).fullLifetimes := by
    intro β hβ
    have := hβs' β hβ
    simp only [hB, Finset.mem_union, Finset.mem_insert, not_or] at this
    tauto
  -- exchange `(γ, β⃗)` with `(γ', β⃗')` at the source
  obtain ⟨ρ, hctx, hopen, hmap, hCs, hunopen, Sρ, hSρ⟩ := fnPtr_rechoose_γ (Γ := Γ) (C' := C₁) (X := X)
    (γ₀ := γ) (γ := γ') (β₀ := βs) (βs := βs')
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
        nestMap_dead (Ξ := Γ) (Ξ' := Ξ') (LftDead.emptyDead rfl), Option.map_none])
      (fun x => nestMap_some_ne_none (map_some_ne_none σ) (ρ x))
  set σ₁ := toFun (N ∘ Option.map ρ) with hσ₁
  have hm₁ := ofPerm ρ hSρ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
    (LftVarConstraint.mapFree (Γ.replaceDead γ) C₁)))
  rw [hctx] at hm₁
  have hm₂ := h.nest hγF hγΓl hγΞl hβF hβΓ hγβ
    (LftVarConstraint.openFree (βs'.map some) (LftVarConstraint.mapFree (Γ.replaceDead γ') C₁))
  rw [h.nestMap_openFree hγF hγΓl hγΞl hβF hβΓ hγβ] at hm₂
  have hm := hm₁.comp hm₂
  rw [hfun] at hm
  -- the opened components
  have hcomp : ∀ x : Ty,
      ((x.mapOptLifetimes (Γ.replaceDead γ)).open (βs.map some)).substLifetimes σ₁ =
        ((x.mapOptLifetimes (Option.map σ)).mapOptLifetimes (Ξ'.replaceDead γ')).open
          (βs'.map some) := by
    intro x
    rw [Ty.substLifetimes_eq_mapOpt σ₁, ← hfun, Function.comp_def,
      ← Ty.mapOptLifetimes_comp (Option.map ρ) N, ← Ty.substLifetimes_eq_mapOpt ρ,
      hopen x]
    exact h.nestMap_openBody hγF hγΓl hβF hβΓ hγβ x
  -- the opened constraints
  have hcons : ∀ C₃ : List LftVarConstraint,
      (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.replaceDead γ) C₃)).map (optMap (Option.map σ₁)) =
        LftVarConstraint.openFree (βs'.map some) (LftVarConstraint.mapFree (Ξ'.replaceDead γ')
          (LftVarConstraint.mapFree (Option.map σ) C₃)) := by
    intro C₃
    rw [← hfun, ← h.nestMap_openFree hγF hγΓl hγΞl hβF hβΓ hγβ, ← hCs C₃,
      ← hmap, ← LftVarConstraint.substLifetimes_openFree, LftOptConstraint.substLifetimes,
      List.map_map]
    rfl
  have hclosed : ∀ C₃ : List LftVarConstraint,
      LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0
          (LftVarConstraint.mapFree (Γ.replaceDead γ) C₃)) →
      LftVarConstraint.Closed (LftVarConstraint.open (βs'.map some) 0
        (LftVarConstraint.mapFree (Ξ'.replaceDead γ') (LftVarConstraint.mapFree (Option.map σ) C₃))) := by
    intro C₃ hcl
    rw [← LftVarConstraint.closed_substLifetimes_iff (f := ρ),
      LftVarConstraint.substLifetimes_openBody, hmap, hCs C₃] at hcl
    have heq : LftVarConstraint.mapFree (Ξ'.replaceDead γ') (LftVarConstraint.mapFree (Option.map σ) C₃) =
        LftVarConstraint.mapFree N (LftVarConstraint.mapFree (Γ.replaceDead γ') C₃) := by
      rw [LftVarConstraint.mapFree_comp, LftVarConstraint.mapFree_comp]
      congr 1
      funext a
      exact (h.nestMap_substDead hγF hγΓl a).symm
    rw [heq, ← LftVarConstraint.mapFree_openBody N (nestMap_map_some (Ξ' := Ξ') hβF hβΓ hγβ),
      LftVarConstraint.closed_mapFree_iff]
    exact hcl
  -- the unopened components and constraints
  have hcomp₀ : ∀ x : Ty,
      (x.mapOptLifetimes (Γ.replaceDead γ)).substLifetimes σ₁ =
        (x.mapOptLifetimes (Option.map σ)).mapOptLifetimes (Ξ'.replaceDead γ') := by
    intro x
    rw [Ty.substLifetimes_eq_mapOpt σ₁, ← hfun, Function.comp_def,
      ← Ty.mapOptLifetimes_comp (Option.map ρ) N, ← Ty.substLifetimes_eq_mapOpt ρ,
      hunopen x, Ty.mapOptLifetimes_comp, Ty.mapOptLifetimes_comp]
    congr 1
    funext a
    exact h.nestMap_substDead hγF hγΓl a
  have hcons₀ : ∀ C₃ : List LftVarConstraint,
      LftVarConstraint.substLifetimes σ₁ (LftVarConstraint.mapFree (Γ.replaceDead γ) C₃) =
        LftVarConstraint.mapFree (Ξ'.replaceDead γ')
          (LftVarConstraint.mapFree (Option.map σ) C₃) := by
    intro C₃
    rw [LftVarConstraint.substLifetimes_eq_mapFree, ← hfun,
      show N ∘ Option.map ρ = fun α => N (Option.map ρ α) from rfl,
      ← LftVarConstraint.mapFree_comp (Option.map ρ) N,
      ← LftVarConstraint.substLifetimes_eq_mapFree ρ, hCs C₃,
      LftVarConstraint.mapFree_comp, LftVarConstraint.mapFree_comp]
    congr 1
    funext a
    exact h.nestMap_substDead hγF hγΓl a
  refine ⟨γ', βs', σ₁,
    LftVarConstraint.mapFree (Ξ'.replaceDead γ') (LftVarConstraint.mapFree (Option.map σ) C₀),
    LftVarConstraint.mapFree (Ξ'.replaceDead γ') (LftVarConstraint.mapFree (Option.map σ) C₁),
    τs₀.map (fun x => (x.mapOptLifetimes (Option.map σ)).mapOptLifetimes (Ξ'.replaceDead γ')),
    τs₁.map (fun x => (x.mapOptLifetimes (Option.map σ)).mapOptLifetimes (Ξ'.replaceDead γ')),
    (τ₀.mapOptLifetimes (Option.map σ)).mapOptLifetimes (Ξ'.replaceDead γ'),
    (τ₁.mapOptLifetimes (Option.map σ)).mapOptLifetimes (Ξ'.replaceDead γ'),
    ?_, ?_, ?_, ?_, hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_union, not_or]
    exact ⟨⟨hγ'Ξ, hγ'w₀⟩, hγ'w₁⟩
  · rw [Ty.substLifetimes_eq_mapOpt]
    simp only [Ty.mapOptLifetimes, List.map_map, Function.comp_def]
  · rw [Ty.substLifetimes_eq_mapOpt]
    simp only [Ty.mapOptLifetimes, List.map_map, Function.comp_def]
  · refine Fresh.of_forall hlen' hnd' fun β hβ hm => ?_
    have := hβ' β hβ
    simp only [Finset.mem_union] at hm
    tauto
  · simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun x _ => hcomp x
  · simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun x _ => hcomp x
  · exact hcomp τ₀
  · exact hcomp τ₁
  · exact hcons C₀
  · exact hclosed C₀
  · exact hclosed C₁
  · simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun x _ => hcomp₀ x
  · exact hcomp₀ τ₀
  · exact hcons₀ C₀
  · intro hcl₁ x hx
    have hx' : LftLive (LftCtx.substLifetimes ρ ((Γ.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.replaceDead γ) C₁)))) (ρ x) :=
      (LftLive.substLifetimes_iff ρ).mpr hx
    rw [hctx] at hx'
    have hσ₁x : nestMap (Option.map σ) Γ Ξ' γ' (some (ρ x)) = some (σ₁ x) := by
      have := congrFun hfun (some x)
      simpa only [Function.comp_apply, Option.map_some, hN] using this
    refine LftCtx.mem_extend_replaced_live (hclosed C₁ hcl₁) ?_
    rcases LftCtx.mem_extend_live hx' with hx' | hx'
    · rcases Finset.mem_insert.mp hx' with hx' | hx'
      · rw [hx', nestMap_dead (.dead rfl hγΓl), hγF.1] at hσ₁x
        rw [← Option.some.inj hσ₁x]
        exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inl (nestMap_live (fun hd => by exact LftDead.not_live hd hx') hσ₁x)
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
    (h : LftMorph (Option.map σ) Γ Ξ') {v₀ v₁ : Ty} {γ δ : Lifetime} {n n' : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Ty} {τ τ' : Ty}
    {βs ιs : List Lifetime}
    (hγ : γ ∉ Γ.lifetimes ∪ v₀.lifetimes ∪ v₁.lifetimes)
    (hv₀ : v₀.mapOptLifetimes (Γ.replaceDead γ) = .fnPtr n C τs τ)
    (hv₁ : v₁.mapOptLifetimes (Γ.replaceDead γ) = .fnPtr n' C' τs' τ')
    (hfr : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ v₀.lifetimes ∪ v₁.lifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C'))
    (hδ : δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
      v₀.lifetimes ∪ v₁.lifetimes)
    (hιlive : ∀ ι ∈ ιs, LftLive (((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ι)
    (hsat : (((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).SatisfiesList
      (LftVarConstraint.openFree (ιs.map some) C)) :
    ∃ (γ' δ' : Lifetime) (βs' : List Lifetime) (σ₂ : Lifetime → Lifetime)
      (C₂ C₂' : List LftVarConstraint) (τs₂ τs₂' : List Ty) (τ₂ τ₂' : Ty),
      γ' ∉ Ξ'.lifetimes ∪ (v₀.substLifetimes σ).fullLifetimes ∪
        (v₁.substLifetimes σ).fullLifetimes ∧
      (v₀.substLifetimes σ).mapOptLifetimes (Ξ'.replaceDead γ') = .fnPtr n C₂ τs₂ τ₂ ∧
      (v₁.substLifetimes σ).mapOptLifetimes (Ξ'.replaceDead γ') = .fnPtr n' C₂' τs₂' τ₂' ∧
      Fresh n' βs' ((Ξ'.freshBelow γ').lifetimes ∪ (v₀.substLifetimes σ).fullLifetimes ∪
        (v₁.substLifetimes σ).fullLifetimes) ∧
      LftVarConstraint.Closed (LftVarConstraint.open (βs'.map some) 0 C₂') ∧
      δ' ∉ ((Ξ'.freshBelow γ').extend βs' (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪
        (v₀.substLifetimes σ).fullLifetimes ∪ (v₁.substLifetimes σ).fullLifetimes ∧
      LftMorph (Option.map σ₂)
        (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
        (((Ξ'.freshBelow γ').extend βs'
          (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') ∧
      (∀ ι ∈ ιs.map σ₂, LftLive (((Ξ'.freshBelow γ').extend βs'
          (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') ι) ∧
      (LftVarConstraint.Closed (LftVarConstraint.open (ιs.map some) 0 C) →
        LftVarConstraint.Closed (LftVarConstraint.open ((ιs.map σ₂).map some) 0 C₂)) ∧
      (((Ξ'.freshBelow γ').extend βs'
          (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ').SatisfiesList
        (LftVarConstraint.openFree ((ιs.map σ₂).map some) C₂) ∧
      τs₂.length = τs.length ∧ τs₂'.length = τs'.length ∧
      (∀ k (hk : k < τs'.length) (hk₂ : k < τs₂'.length),
        (τs'[k].open (βs.map some)).substLifetimes σ₂ = τs₂'[k].open (βs'.map some)) ∧
      (∀ k (hk : k < τs.length) (hk₂ : k < τs₂.length),
        (τs[k].open (ιs.map some)).substLifetimes σ₂ =
          τs₂[k].open ((ιs.map σ₂).map some)) ∧
      (τ'.open (βs.map some)).substLifetimes σ₂ = τ₂'.open (βs'.map some) ∧
      (τ.open (ιs.map some)).substLifetimes σ₂ = τ₂.open ((ιs.map σ₂).map some) := by
  obtain ⟨γ', βs', σ₁, C₂, C₂', τs₂, τs₂', τ₂, τ₂', hγ', hw₀, hw₁, hfr', hm, -, hτs', -, hτ', -,
    -, hcl', hτs₀, hτ₀, hC₀, hlive⟩ := h.fnPtr_step hγ hv₀ hv₁ hfr
  subst hτs₀ hτ₀ hC₀
  have hlv : ∀ (Θ : LftCtx) x, x ∈ Θ.live → x ∈ Θ.lifetimes := fun Θ x hx => by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hx
  -- `γ` and the `β⃗` are live in `Γ''`, hence distinct from `δ`
  obtain ⟨C₁, τs₁, τ₁, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₁
  have hv₁' := hv₁
  simp only [Ty.mapOptLifetimes, Ty.fnPtr.injEq] at hv₁'
  obtain ⟨-, rfl, rfl, rfl⟩ := hv₁'
  have hδΓ : δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree (Γ.replaceDead γ) C₁))).lifetimes := fun hm' =>
    hδ (Finset.mem_union_left _ (Finset.mem_union_left _ hm'))
  have hδγ : δ ≠ γ := fun he => hδΓ (by
    rw [he]; exact hlv _ _ (LftCtx.mem_extend_replaced_live hC' (Or.inl (Finset.mem_insert_self _ _))))
  have hδβ : δ ∉ βs := fun hm' => hδΓ (hlv _ _ (LftCtx.mem_extend_replaced_live hC' (Or.inr hm')))
  -- after `replace_dead`, every lifetime (layout annotations included) is `γ` or live
  have hδv : ∀ v : Ty, δ ∉ (v.mapOptLifetimes (Γ.replaceDead γ)).fullLifetimes :=
    fun v hm' => (Ty.mem_fullLifetimes_mapOpt_substDead hm').elim hδγ fun hl =>
      hδΓ (hlv _ _ (LftCtx.mem_extend_replaced_live hC' (Or.inl (Finset.mem_insert_of_mem hl))))
  have hδ₀ : δ ∉ (Ty.fnPtr n C τs τ).fullLifetimes := by
    rw [← hv₀]
    exact hδv v₀
  have hδ₁ := hδv (.fnPtr n' C₁ τs₁ τ₁)
  simp only [Ty.mapOptLifetimes] at hδ₁
  -- the re-choice of `δ`
  set Y := (v₀.substLifetimes σ).fullLifetimes ∪
    ((Ty.fnPtr n' C₁ τs₁ τ₁).substLifetimes σ).fullLifetimes ∪
    (Ty.fnPtr n C τs τ).fullLifetimes ∪
    ((Ty.fnPtr n' C₁ τs₁ τ₁).mapOptLifetimes (Γ.replaceDead γ)).fullLifetimes ∪ βs.toFinset
    with hY
  obtain ⟨δ', hδ'Y, -, -, hm₂, hlive₂⟩ := hm.freshBelow_rechoose (hlive hC') hδΓ Y
  simp only [hY, Ty.mapOptLifetimes, Finset.mem_union, List.mem_toFinset, not_or] at hδ'Y
  obtain ⟨hδ'Ξ, ⟨⟨⟨hδ'w₀, hδ'w₁⟩, hδ'₀⟩, hδ'₁⟩, hδ'β⟩ := hδ'Y
  set σ₂ := σ₁ ∘ Equiv.swap δ δ' with hσ₂
  have hagV : ∀ x : Ty, (∀ y ∈ x.fullLifetimes, y ≠ δ ∧ y ≠ δ') →
      x.substLifetimes σ₂ = x.substLifetimes σ₁ := fun x hx =>
    Ty.substLifetimes_congr x (fun y hy => by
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
  obtain ⟨hC₀X, hτs₀X, hτ₀X⟩ := Ty.fullLifetimes_fnPtr_components (n := n) (C := C)
    (τs := τs) (τ := τ)
  obtain ⟨-, hτs₁X, hτ₁X⟩ := Ty.fullLifetimes_fnPtr_components (n := n')
    (C := LftVarConstraint.mapFree (Γ.replaceDead γ) C₁)
    (τs := τs₁.map (Ty.mapOptLifetimes (Γ.replaceDead γ)))
    (τ := τ₁.mapOptLifetimes (Γ.replaceDead γ))
  have hne₀ : ∀ y ∈ (Ty.fnPtr n C τs τ).fullLifetimes, y ≠ δ ∧ y ≠ δ' :=
    fun y hy => ⟨fun he => hδ₀ (he ▸ hy), fun he => hδ'₀ (he ▸ hy)⟩
  have hne₁ : ∀ x : Ty, (∀ y ∈ x.fullLifetimes,
      y ∈ (Ty.fnPtr n' (LftVarConstraint.mapFree (Γ.replaceDead γ) C₁)
        (τs₁.map (Ty.mapOptLifetimes (Γ.replaceDead γ)))
        (τ₁.mapOptLifetimes (Γ.replaceDead γ))).fullLifetimes) →
      ∀ y ∈ (x.open (βs.map some)).fullLifetimes, y ≠ δ ∧ y ≠ δ' := by
    intro x hx y hy
    rcases Ty.mem_fullLifetimes_openBody hy with hy | hy
    · exact ⟨fun he => hδ₁ (he ▸ hx y hy), fun he => hδ'₁ (he ▸ hx y hy)⟩
    · exact ⟨fun he => hδβ (he ▸ hy), fun he => hδ'β (he ▸ hy)⟩
  have hlenτs₂' : τs₂'.length = (τs₁.map (Ty.mapOptLifetimes (Γ.replaceDead γ))).length := by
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
    rw [Ty.substLifetimes_openBody, hagV _ (fun y hy => hne₀ y (hτs₀X _ (List.getElem_mem hk) y hy)),
      List.getElem_map]
  · rw [hagV _ (hne₁ _ hτ₁X)]
    exact hτ'
  · rw [Ty.substLifetimes_openBody, hagV _ (fun y hy => hne₀ y (hτ₀X y hy))]

open LftMorph in
/-- **Collapse (R2).** Subtyping (in both modes) and forgettability are preserved by a
    collapse morphism `LftMorph (Option.map σ) Γ Ξ'`. Template:
    `subtypeMBlock_substLifetimes`; the function-pointer cases choose fresh lifetimes at
    `Ξ'` (`LftMorph.fnPtr_step`). -/
theorem subtypeBlock_collapse {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty}
      (h : SubtypeM D Δ Γ Α m τ τ'), (fun Γ Α m τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [LftMorphI σ Γ Ξ'],
      SubtypeM D Δ Ξ'
        (Α.image (Option.map σ)) m
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) Γ Α m τ τ' h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Ty}
      (h : Forgettable D Δ Γ Α inside τ), (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [LftMorphI σ Γ Ξ'],
      Forgettable D Δ Ξ'
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ)) Γ Α inside τ h) := by
  refine ⟨@SubtypeM.recAll D Δ
      (fun Γ Α m τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      SubtypeM D Δ Ξ'
        (Α.image (Option.map σ)) m
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ m p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      SubtypeMV D Δ Ξ' m p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      Forgettable D Δ Ξ'
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants
          ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fsubtype ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse ?fvariants,
    @Forgettable.recAll D Δ
      (fun Γ Α m τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      SubtypeM D Δ Ξ'
        (Α.image (Option.map σ)) m
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ m p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      SubtypeMV D Δ Ξ' m p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} {Ξ' : LftCtx} [hσ : LftMorphI σ Γ Ξ'],
      Forgettable D Δ Ξ'
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants
          ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fsubtype ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse ?fvariants⟩
  case literalValue =>
      intro Γ Α _ v₀ v₁ lit hs ht σ Ξ' hσ
      subst hs; subst ht
      simpa [Ty.substLifetimes, Literal.Val.toType] using
        (SubtypeM.literalValue (D := D) (Δ := Δ)
          (Γ := Ξ') (Α := Α.image (Option.map σ)) rfl rfl)
  case symbolicElim =>
      intros
      rename_i hs ht hne σ Ξ' hσ
      subst hs; subst ht
      simp only [Ty.substLifetimes]
      exact .symbolicElim rfl rfl hne
  case symbolicSubtype =>
      intros
      rename_i hs ht hne hsub ih σ Ξ' hσ
      subst hs; subst ht
      have ih := ih (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Ty.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl hne ih
  case ifThenElse =>
      intros
      rename_i hs ht h₀ h₁ ih₀ ih₁ σ Ξ' hσ
      subst hs; subst ht
      simp only [Ty.substLifetimes]
      exact .ifThenElse rfl rfl ih₀ ih₁
  case fsymbolic =>
      intros
      rename_i hs σ Ξ' hσ
      subst hs
      simp only [Ty.substLifetimes]
      exact .symbolic rfl
  case fifThenElse =>
      intros
      rename_i hs h₀ h₁ ih₀ ih₁ σ Ξ' hσ
      subst hs
      simp only [Ty.substLifetimes]
      exact .ifThenElse rfl ih₀ ih₁
  case resLoan =>
      intro Γ Α _ v₀ v₁ α α' β β' p p' c c' f f' hv hw ha hb hp hc hf ihp ihc ihf σ Ξ' hσ
      subst hv; subst hw
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl rfl (hσ.out.lftLe ha) (hσ.out.lftLe hb)
        (by simpa using ihp (σ := σ) (Ξ' := Ξ') (hσ := hσ))
        ((ihc (σ := σ) (Ξ' := Ξ') (hσ := hσ)).change_alpha (hσ.out.filterLe_image)) ihf
  case resBorrow =>
      intro Γ Α _ v₀ v₁ α α' β β' p p' f f' hv hw ha hb hp hf ihp ihf σ Ξ' hσ
      subst hv; subst hw
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl rfl (hσ.out.lftLe ha) (hσ.out.lftLe hb)
        ((ihp (σ := σ) (Ξ' := Ξ') (hσ := hσ)).change_alpha (hσ.out.filterLe_image))
        (by simpa using ihf (σ := σ) (Ξ' := Ξ') (hσ := hσ))
  case resLoanActivate =>
      intro Γ Α _ v₀ v₁ α β p c f hv hw hne hd hcf hfg ihfg σ Ξ' hσ
      subst hv; subst hw
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resLoanActivate rfl rfl hne (hσ.out.lftDead hd)
        (Compat.substLifetimes σ hcf)
        (by simpa only [Ty.substLifetimes, LftVar.map_rename_bind, Finset.image_empty] using ihfg (σ := σ) (Ξ' := Ξ') (hσ := hσ))
  case resBorrowActivate =>
      intro Γ Α _ v₀ v₁ α β p f hv hw hne hd σ Ξ' hσ
      subst hv; subst hw
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrowActivate rfl rfl hne (hσ.out.lftDead hd)
  case resLoanDeadRight =>
      intro Γ Α _ v₀ v₁ α β p c f hv hw hne hd hpc hcf σ Ξ' hσ
      subst hv; subst hw
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resLoanDeadRight rfl rfl hne (hσ.out.lftDead hd)
        (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hcf)
  case resBorrowRight =>
      intro Γ Α _ v₀ v₁ α β p f hv hw σ Ξ' hσ
      subst hv; subst hw
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrowRight rfl rfl
  case fresLoan =>
      intro Γ Α inside v α β p c f hv hc hf ihc ihf σ Ξ' hσ
      subst hv
      have hfuture := ihf (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      have ihc := ihc (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Ty.substLifetimes, LftVar.map_rename_bind] at hfuture ihc ⊢
      exact .resLoan rfl ihc hfuture
  case fresBorrow =>
      intro Γ Α inside v α β p f hv hf ih σ Ξ' hσ
      subst hv
      have ih := ih (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Ty.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrow rfl ih
  case refl =>
      intros
      rename_i h₀ σ Ξ' hσ
      subst h₀
      exact .refl
  case transRule =>
      intros
      rename_i ih₀ ih₁ σ Ξ' hσ
      exact SubtypeM.trans ih₀ ih₁
  case mutBorrow =>
      intros
      rename_i h₀ h₁ hle _ _ ihp ihc σ Ξ' hσ
      subst h₀
      subst h₁
      have ihp := ihp (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Finset.image_empty] at ihp
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl rfl
        (hσ.out.lftLe hle) ihp
        ((ihc (σ := σ) (Ξ' := Ξ') (hσ := hσ)).change_alpha (hσ.out.filterLe_image))
  case shrBorrow =>
      intros
      rename_i h₀ h₁ hle hshared ihs σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl rfl
        (hσ.out.lftLe hle)
        (ihs (hσ := hσ))
  case mutLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl rfl
        (hσ.out.lftLe hle) ih
  case shrLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      have ih := ih (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Finset.image_insert] at ih
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanOld rfl rfl
        (hσ.out.lftLe hle) ih
  case shrLoanSubsumed =>
      /- Subtype-SharedLoan-Subsumed: the witness `β ∈ Α` travels into the
         renamed index by `Finset.mem_image_of_mem`. -/
      intros
      rename_i h₀ h₁ hne hmem hle _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanSubsumedOld rfl rfl hne
        (Finset.mem_image_of_mem (Option.map σ) hmem)
        (hσ.out.lftLe hle) ih
  case box =>
      intros
      rename_i h₀ h₁ _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes]
      exact .box rfl rfl ih
  case tuple =>
      intros
      rename_i τs τs' h₀ h₁ hlen _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi) (σ := σ) (Ξ' := Ξ')
        simpa only [List.getElem_map] using hcomponent)
  case bot =>
      intros
      rename_i h₀ h₁ _ hc hbot ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes]
      refine .botOld rfl rfl ih (Compat.substLifetimes σ hc) fun hm => ?_
      obtain ⟨τ'', rfl⟩ := hbot hm
      exact ⟨τ''.substLifetimes σ, by simp only [Ty.substLifetimes]⟩
  case mutLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hne hdead _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanDeadLeftOld rfl rfl hne
        (hσ.out.lftDead hdead) ih
  case shrLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hne hdead _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanDeadLeftOld rfl rfl hne
        (hσ.out.lftDead hdead) ih
  case mutLoanRightForget =>
      intros
      rename_i h₀ h₁ hne _ _ ihinner ihforget σ Ξ' hσ
      subst h₀
      subst h₁
      have ihinner := ihinner (σ := σ) (hσ := ⟨hσ.out.kill _⟩)
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanRightForgetOld rfl rfl hne ihinner ihforget
  case mutLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanRightOld rfl rfl ih
  case shrLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ Ξ' hσ
      subst h₀
      subst h₁
      have ih := ih (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Finset.image_insert] at ih
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanRightOld rfl rfl ih
  case mutBorrowDeadRight =>
      intros
      rename_i h₀ h₁ hne hdead _ hpc hc ih σ Ξ' hσ
      subst h₀
      subst h₁
      have hc' := Compat.substLifetimes σ hc
      simp only [Ty.substLifetimes, LftVar.map_rename_bind] at hc' ⊢
      exact .mutBorrowDeadRightOld rfl rfl hne (hσ.out.lftDead hdead) ih
        (Compat.substLifetimes σ hpc) hc'
  case shrBorrowDeadRight =>
      intros
      rename_i h₀ h₁ hne hdead _ hc ih σ Ξ' hσ
      subst h₀
      subst h₁
      have hc' := Compat.substLifetimes σ hc
      simp only [Ty.substLifetimes, LftVar.map_rename_bind] at hc' ⊢
      exact .shrBorrowDeadRightOld rfl rfl hne (hσ.out.lftDead hdead) ih hc'
  case adt =>
      intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' h₀ h₁ hd hlenα hlfts hlenτ hsub ih σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adtOld rfl rfl hd (by simpa)
        (fun i hi => ?_) (by simpa) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa using hi)
        simpa only [List.getElem_map] using
          hσ.out.lftComp hlft
      · have harg := ih (σ := σ) (Ξ' := Ξ') j (by simpa using hj)
        simpa only [List.getElem_map] using harg
  case cons =>
      intros
      rename_i h₀ h₁ hlenτ hargs hlenυ hsubs ihυ σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
        (by simpa) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) (Ξ' := Ξ') k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case consAdt =>
      intros
      rename_i h₀ h₁ hd hα hlenτ hargs hn hfields hlenυ hsubs ihυ harity hex σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .consAdtOld rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_ hn
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_) (by simpa using harity) hex
      · intro j hj
        simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) (Ξ' := Ξ') k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case adtStruct =>
      intros
      rename_i h₀ h₁ hd hα hone hlenτ hargs hfields hlenυ hsubs ihυ harity hex σ Ξ' hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adtStructOld rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_) (by simpa using harity) hex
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
  case fsubtype =>
      intros
      rename_i ihs ihf σ Ξ' hσ
      exact .subtype ihs ihf
  case fvar =>
      intros
      rename_i hτ hconstraint σ Ξ' hσ
      subst hτ
      simp only [Ty.substLifetimes]
      exact .var rfl hconstraint
  case fbox =>
      intros
      rename_i hτ _ ih σ Ξ' hσ
      subst hτ
      simp only [Ty.substLifetimes]
      exact .box rfl ih
  case ftuple =>
      intros
      rename_i hτ _ ih σ Ξ' hσ
      subst hτ
      simp only [Ty.substLifetimes]
      exact .tuple rfl (fun i hi => by
        have hcomponent := ih i (by simpa using hi) (σ := σ) (Ξ' := Ξ')
        simpa only [List.getElem_map] using hcomponent)
  case flit =>
      intros
      rename_i hτ σ Ξ' hσ
      subst hτ
      simp only [Ty.substLifetimes]
      exact .lit rfl
  case fmutBorrow =>
      intros
      rename_i hτ _ _ ihsub ihinner σ Ξ' hσ
      subst hτ
      have ihsub := ihsub (σ := σ) (hσ := ⟨hσ.out.kill _⟩)
      have ihinner := ihinner (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Finset.image_empty] at ihsub
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl ihsub
        (ihinner.change_alpha (LftSet.Retarget.of_mem_or_dead hσ.out.filterLe_image))
  case fshrBorrow =>
      intros
      rename_i hτ σ Ξ' hσ
      subst hτ
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl
  case fmutLoan =>
      intros
      rename_i hτ _ hallow ih σ Ξ' hσ
      subst hτ
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl ih
        (hallow.imp_right hσ.out.lftDead)
  case fshrLoan =>
      /- Forgettable-SharedLoan's third disjunct travels with the index: the
         subsuming lifetime `γ ∈ Α` becomes `γ.map σ ∈ Α.image (Option.map σ)`. -/
      intros
      rename_i hτ _ hallow ih σ Ξ' hσ
      subst hτ
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      have ih := ih (σ := σ) (Ξ' := Ξ') (hσ := hσ)
      simp only [Finset.image_insert] at ih
      refine .shrLoanOld rfl ih ?_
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
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ)
        (hσ.out.adtLftForgettable hlft)
        (fun j hj hC => ?_)
      have harg := ih (σ := σ) (Ξ' := Ξ') j (by simpa using hj) hC
      simp only [Finset.image_empty] at harg
      simpa only [List.getElem_map] using harg
  case fstruct =>
      intros
      rename_i hτ hd hlenα hlenτ hone hτf _ ih hex σ Ξ' hσ
      subst hτ
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .structOld rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_) hex
      have hfield := ih (σ := σ) (Ξ' := Ξ') k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fcons =>
      intros
      rename_i hτ hd hlenτ hn hlenυ hfields ih σ Ξ' hσ
      subst hτ
      simp only [Ty.substLifetimes]
      refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
        (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
      have hfield := ih (σ := σ) (Ξ' := Ξ') k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fbot =>
      intros
      rename_i hτ σ Ξ' hσ
      subst hτ
      simp only [Ty.substLifetimes]
      exact .bot rfl

  case fnPtr =>
      /- A fresh choice at `Ξ'` and the morphism between the premise contexts
         (`LftMorph.fnPtr_inst_step`). -/
      intro Γ Γ_fb Γ' Γ₃ Α _ v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁ hlen
        hfr hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret σ Ξ' hσ
      subst hΓ_fb hΓ' hΓ₃
      obtain ⟨γ', δ', βs', σ₂, C₂, C₂', τs₂, τs₂', τ₂, τ₂', hγ', hw₀, hw₁, hfr', hcl', hδ', hm,
        hlive', hclι, hsat', hlen₀, hlen₁, hτs', hτs, hτ', hτ⟩ :=
        hσ.out.fnPtr_inst_step hγ hv₀ hv₁ hfr hC' hδ hιlive hsat
      refine .fnPtrOld (ιs := ιs.map σ₂) (Ty.not_mem_union_lifetimes_of_full hγ') rfl hw₀ hw₁
        (by omega) (hfr'.mono (Ty.union_lifetimes_subset_fullLifetimes _ _ _)) hcl' rfl
        (Ty.not_mem_union_lifetimes_of_full hδ') rfl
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
      simp only [Ty.substLifetimes]
      exact .fnPtr rfl
  case sharedResLoan =>
      intros
      rename_i hv hw ha hb hp hc hf ihc ihf σ Ξ' hσ
      subst_vars
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .sharedResLoan rfl rfl rfl (hσ.out.lftLe ha) (hσ.out.lftLe hb)
        (Compat.substLifetimes σ hp)
        ((ihc (σ := σ) (Ξ' := Ξ') (hσ := hσ)).change_alpha (hσ.out.filterLe_image)) ihf
  case sharedResLoanActivate =>
      intros
      rename_i hv hw hd hpc hcf σ Ξ' hσ
      subst_vars
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .sharedResLoanActivate rfl rfl rfl (hσ.out.lftDead hd)
        (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hcf)
  case sharedBot =>
      intros
      rename_i h₀ h₁ hc σ Ξ' hσ
      subst_vars
      simp only [Ty.substLifetimes]
      exact .sharedBotOld rfl rfl rfl (Compat.substLifetimes σ hc)
  case sharedMutBorrowDeadRight =>
      intros
      rename_i h₀ h₁ hdead hc σ Ξ' hσ
      subst_vars
      have hc' := Compat.substLifetimes σ hc
      simp only [Ty.substLifetimes, LftVar.map_rename_bind] at hc' ⊢
      exact .sharedMutBorrowDeadRightOld rfl rfl rfl (hσ.out.lftDead hdead) hc'
  case sharedShrBorrowDeadRight =>
      intros
      rename_i h₀ h₁ hdead hc σ Ξ' hσ
      subst_vars
      have hc' := Compat.substLifetimes σ hc
      simp only [Ty.substLifetimes, LftVar.map_rename_bind] at hc' ⊢
      exact .sharedShrBorrowDeadRightOld rfl rfl rfl (hσ.out.lftDead hdead) hc'
  case sharedShrLoanLeft =>
      intros
      rename_i h₀ h₁ _ ih σ Ξ' hσ
      subst_vars
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .sharedShrLoanLeftOld rfl rfl rfl ih
  case sharedMutLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ Ξ' hσ
      subst_vars
      have ih := ih (σ := σ) (hσ := ⟨hσ.out.kill _⟩)
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .sharedMutLoanRightOld rfl rfl rfl ih
  case variants =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd hlenτ harity hargs hV hV' hnone hlenυ _ hσd hlen'
        hcomp ih σ Ξ' hσ
      subst h₀ h₁ hσd
      rw [Ty.substLifetimes_variants, Ty.substLifetimes_variants]
      refine .variants rfl rfl hd (by simpa using hlenτ) (by simpa using harity)
        (fun j hj => ?_) (by simpa using hV) (by simpa using hV')
        (fun n hn => ?_)
        (fun n υs υs' h => ?_) (fun n υs υs' h k hk hk' => ?_) rfl (fun n υs' h => ?_)
        (fun n υs' h k hk hk' => ?_)
      · simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · rw [Ne, Variants.lookup_map_optMap_eq_none] at hn ⊢
        exact hnone n hn
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        simpa using hlenυ n υs₀ υs₀' ⟨h₀, h₀'⟩
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        simpa only [List.getElem_map] using
          ih n υs₀ υs₀' ⟨h₀, h₀'⟩ k (by simpa using hk) (by simpa using hk') (σ := σ) (Ξ' := Ξ')
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        simpa using hlen' n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        rw [TypeDecl.subst_field_substLifetimes_empty hk']
        simpa only [List.getElem_map] using Compat.substLifetimes σ
          (hcomp n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩ k (by simpa using hk) hk')
  case consVariants =>
      intro _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd hV hn hnone σ Ξ' hσ
      subst h₀ h₁
      rw [Ty.substLifetimes_variants]
      simp only [Ty.substLifetimes]
      refine .consVariants rfl rfl hd (by simpa using hV) ?_ (fun n' hn' => ?_)
      · rw [Variants.lookup_map_optMap, hn]
        rfl
      · rw [Variants.lookup_map_optMap, hnone n' hn']
        rfl
  case variantsCons =>
      intro _ _ _ _ _ _ _ _ _ _ υs _ _ h₀ h₁ hd hV hlenτ hargs hn hnone hlenυ _ ih σ Ξ' hσ
      subst h₀ h₁
      rw [Ty.substLifetimes_variants]
      simp only [Ty.substLifetimes]
      refine .variantsCons (υs := υs.map (·.substLifetimes σ)) rfl rfl hd
        (by simpa using hV) (by simpa using hlenτ) (fun j hj => ?_) ?_ (fun n' hn' => ?_)
        (by simpa using hlenυ) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · rw [Variants.lookup_map_optMap, hn]
        rfl
      · rw [Variants.lookup_map_optMap, hnone n' hn']
        rfl
      · simpa only [List.getElem_map] using ih k (by simpa using hk) (σ := σ) (Ξ' := Ξ')
  case variantsAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd hα hlenτ harity hargs hV hex hσd hlen _ ih σ Ξ' hσ
      subst h₀ h₁ hσd
      rw [Ty.substLifetimes_variants]
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .variantsAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (by simpa using harity) (fun j hj => ?_) (by simpa using hV) (fun n υs h => ?_)
        rfl (fun n υs h => ?_)
        (fun n υs h k hk hk' => ?_)
      · simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        exact hex n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlen n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        rw [TypeDecl.subst_field_substLifetimes hk']
        simpa only [List.getElem_map] using ih n υs₀ h₀ k (by simpa using hk) hk' (σ := σ)
            (Ξ' := Ξ')
  case fvariants =>
      intro _ _ _ _ _ _ _ _ he hd hτ hV hlen _ ih σ Ξ' hσ
      subst he
      rw [Ty.substLifetimes_variants]
      refine .variants rfl hd (by simpa using hτ) (by simpa using hV) (fun n υs h => ?_)
        (fun n υs h k hk => ?_)
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlen n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa only [List.getElem_map] using ih n υs₀ h₀ k (by simpa using hk) (σ := σ) (Ξ' := Ξ')


/-- Shared subtyping is preserved by a collapse morphism. -/
theorem SharedSubtype.collapse {Δ : TyVarCtx} {Γ Ξ' : LftCtx} {σ : Lifetime → Lifetime}
    {v₀ v₁ : Ty} (h : SharedSubtype D Δ Γ v₀ v₁) (hσ : LftMorph (Option.map σ) Γ Ξ') :
    SharedSubtype D Δ Ξ' (v₀.substLifetimes σ) (v₁.substLifetimes σ) :=
  haveI : LftMorphI σ Γ Ξ' := ⟨hσ⟩
  by simpa only [Finset.image_empty] using subtypeBlock_collapse.1 h (σ := σ) (Ξ' := Ξ')

/-- Subtyping is preserved by a collapse morphism. -/
theorem SubtypeM.collapse {Δ : TyVarCtx} {Γ Ξ' : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {σ : Lifetime → Lifetime}
    {v₀ v₁ : Ty} (h : SubtypeM D Δ Γ Α m v₀ v₁) (hσ : LftMorph (Option.map σ) Γ Ξ') :
    SubtypeM D Δ Ξ' (Α.image (Option.map σ)) m (v₀.substLifetimes σ) (v₁.substLifetimes σ) :=
  haveI : LftMorphI σ Γ Ξ' := ⟨hσ⟩
  subtypeBlock_collapse.1 h

/-- Subtyping is preserved by a collapse morphism. -/
theorem Subtype.collapse {Δ : TyVarCtx} {Γ Ξ' : LftCtx} {Α : LftSet} {σ : Lifetime → Lifetime}
    {v₀ v₁ : Ty} (h : Subtype D Δ Γ Α v₀ v₁) (hσ : LftMorph (Option.map σ) Γ Ξ') :
    Subtype D Δ Ξ' (Α.image (Option.map σ)) (v₀.substLifetimes σ) (v₁.substLifetimes σ) :=
  haveI : LftMorphI σ Γ Ξ' := ⟨hσ⟩
  subtypeBlock_collapse.1 h

/-- Forgettability is preserved by a collapse morphism. -/
theorem Forgettable.collapse {Δ : TyVarCtx} {Γ Ξ' : LftCtx} {Α : LftSet} {inside : Bool}
    {σ : Lifetime → Lifetime} {v : Ty} (h : Forgettable D Δ Γ Α inside v)
    (hσ : LftMorph (Option.map σ) Γ Ξ') :
    Forgettable D Δ Ξ' (Α.image (Option.map σ)) inside (v.substLifetimes σ) :=
  haveI : LftMorphI σ Γ Ξ' := ⟨hσ⟩
  subtypeBlock_collapse.2 h

/-- **A `Subtype-FnPtr` instance is preserved by every collapse morphism**, in every mode:
    the dead lifetimes of the compared pointers are replaced before the opening, so the
    morphism between the premise contexts keeps the live lifetimes live. -/
theorem SubtypeM.fnPtr_collapse {Δ : TyVarCtx} {Γ Ξ' : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {σ : Lifetime → Lifetime} (hσ : LftMorph (Option.map σ) Γ Ξ')
    {τ_fn τ'_fn : Ty} {γ δ : Lifetime} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Ty} {τ τ' : Ty} {βs ιs : List Lifetime}
    (hγ : γ ∉ Γ.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes)
    (hv₀ : Ty.replaceDead Γ γ τ_fn = .fnPtr n C τs τ)
    (hv₁ : Ty.replaceDead Γ γ τ'_fn = .fnPtr n' C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C'))
    (hδ : δ ∉ ((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
      τ_fn.lifetimes ∪ τ'_fn.lifetimes)
    (hιlen : ιs.length = n)
    (hιlive : ∀ ι ∈ ιs, LftLive (((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ι)
    (hC : LftVarConstraint.Closed (LftVarConstraint.open (ιs.map some) 0 C))
    (hsat : (((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).SatisfiesList
      (LftVarConstraint.openFree (ιs.map some) C))
    (hargs : ∀ k (hk : k < τs.length),
      SubtypeM D Δ (((Γ.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ∅ .fnptr
        (τs'[k].open (βs.map some)) (τs[k].open (ιs.map some)))
    (hret : SubtypeM D Δ (((Γ.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ∅ .fnptr
        (τ.open (ιs.map some)) (τ'.open (βs.map some))) :
    SubtypeM D Δ Ξ' Α m (τ_fn.substLifetimes σ) (τ'_fn.substLifetimes σ) := by
  unfold Ty.replaceDead at hv₀ hv₁
  obtain ⟨γ', δ', βs', σ₂, C₂, C₂', τs₂, τs₂', τ₂, τ₂', hγ', hw₀, hw₁, hfr', hcl', hδ', hm,
    hlive', hclι, hsat', hlen₀, hlen₁, hτs', hτs, hτ', hτ⟩ :=
    hσ.fnPtr_inst_step hγ hv₀ hv₁ hfr hC' hδ hιlive hsat
  refine .fnPtrOld (ιs := ιs.map σ₂) (Ty.not_mem_union_lifetimes_of_full hγ') rfl hw₀ hw₁
    (by omega) (hfr'.mono (Ty.union_lifetimes_subset_fullLifetimes _ _ _)) hcl' rfl
    (Ty.not_mem_union_lifetimes_of_full hδ') rfl
    (by simp only [List.length_map, hιlen]) hlive' (hclι hC) hsat' ?_ ?_
  · intro k hk
    have hk₀ : k < τs.length := by omega
    have hk₁ : k < τs'.length := by omega
    have ih := (hargs k hk₀).collapse hm
    rw [hτs' k hk₁ (by omega), hτs k hk₀ hk, Finset.image_empty] at ih
    exact ih
  · have ih := hret.collapse hm
    rw [hτ, hτ', Finset.image_empty] at ih
    exact ih

end BorrowCheck.BC

end
