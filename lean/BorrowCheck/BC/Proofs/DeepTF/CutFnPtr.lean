/-
  BorrowCheck.BC.Proofs.DeepTF.CutFnPtr — the `fnPtr ∘ fnPtr` case of the deep cut
  elimination (`DeepTF/Cut.lean`).

  The two steps `fn<n₀>… ≤ fn<n₁>…` and `fn<n₁>… ≤ fn<n₂>…` are composed as in
  `FnPremAt.trans`: the second step is opened at a fresh `(γ, β⃗₂, δ₂)` and instantiates
  the bound lifetimes of the middle type with `ι⃗₂`; the first step, opened at fresh
  `(γ, β⃗₁, δ₁)`, is collapsed into the second premise context along
  `{β⃗₁ ↦ ι⃗₂, δ₁ ↦ δ₂}` (`FnPremAt.inst`), which preserves the heights.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.CutPrelude

@[expose] public section

namespace BorrowCheck.BC

/-- **Instantiating a function-pointer step.** The premises of a step at fresh `β⃗₁`, `δ₁`
    are collapsed into the premise context `Γ₂ = (Γ ∪ {β⃗₂, open(β⃗₂, C'')}).freshBelow δ₂`
    of another step that instantiates the bound lifetimes of the target with `ι⃗₂`, along
    `{β⃗₁ ↦ ι⃗₂, δ₁ ↦ δ₂}` (the lifetimes `δ₂`, `β⃗₂` being sent to a fresh dead lifetime).
    Only the collapse closure of `R` is used. The context `Γ₂` must kill no lifetime of
    `Γ`. -/
theorem FnPremAt.inst {R : LftCtx → Value → Value → Prop}
    (hRc : ∀ {Γ Ξ' : LftCtx} {σ : Lifetime → Lifetime} {a b : Value},
      LftMorph (Option.map σ) Γ Ξ' → R Γ a b → R Ξ' (a.substLifetimes σ) (b.substLifetimes σ))
    {Γ : LftCtx} {n n₁ : Nat} {βs₁ βs₂ ιs₂ : List Lifetime}
    {δ₁ δ₂ : Lifetime} {C C' C'' : List LftVarConstraint} {τs τs' : List Value}
    {τ τ' : Value}
    (hY₂ : ∀ x, x = δ₂ ∨ x ∈ βs₂ → x ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n₁ C' τs' τ').allLifetimes)
    (hβ₁ : Fresh n₁ βs₁ (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n₁ C' τs' τ').allLifetimes ∪ (δ₂ :: βs₂).toFinset))
    (hδ₁ : δ₁ ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n₁ C' τs' τ').allLifetimes ∪ (δ₂ :: βs₂).toFinset ∪ βs₁.toFinset)
    (hnk₂ : ∀ x ∈ Γ.live,
      x ∈ (Γ.extend βs₂ (LftVarConstraint.openFree (βs₂.map some) C'')).live)
    (h₁ : FnPremAt R Γ n βs₁ δ₁ C τs τ C' τs' τ')
    (hιlen₂ : ιs₂.length = n₁)
    (hlive₂ : ∀ ι ∈ ιs₂, LftLive ((Γ.extend βs₂
      (LftVarConstraint.openFree (βs₂.map some) C'')).freshBelow δ₂) ι)
    (hsat₂ : ((Γ.extend βs₂ (LftVarConstraint.openFree (βs₂.map some) C'')).freshBelow
      δ₂).SatisfiesList (LftVarConstraint.openFree (ιs₂.map some) C')) :
    ∃ hlen : τs.length = τs'.length, ∃ ιs : List Lifetime, ιs.length = n ∧
      (∀ ι ∈ ιs, LftLive ((Γ.extend βs₂
        (LftVarConstraint.openFree (βs₂.map some) C'')).freshBelow δ₂) ι) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) C) ∧
      ((Γ.extend βs₂ (LftVarConstraint.openFree (βs₂.map some) C'')).freshBelow
        δ₂).SatisfiesList (LftVarConstraint.openFree (ιs.map some) C) ∧
      (∀ k (hk : k < τs.length),
        R ((Γ.extend βs₂ (LftVarConstraint.openFree (βs₂.map some) C'')).freshBelow δ₂)
          ((τs'[k]'(hlen ▸ hk)).openBody (ιs₂.map some)) (τs[k].openBody (ιs.map some))) ∧
      R ((Γ.extend βs₂ (LftVarConstraint.openFree (βs₂.map some) C'')).freshBelow δ₂)
        (τ.openBody (ιs.map some)) (τ'.openBody (ιs₂.map some)) := by
  obtain ⟨hlen₁, -, ιs₁, hιlen₁, hlive₁, hcl₁, hsat₁, hargs₁, hret₁⟩ := h₁
  set Y := Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
    (Value.fnPtr n₁ C' τs' τ').allLifetimes with hY
  set E₂ := LftVarConstraint.openFree (βs₂.map some) C'' with hE₂
  set Γ₂ := (Γ.extend βs₂ E₂).freshBelow δ₂ with hΓ₂
  have hlv : ∀ (Θ : LftCtx) x, x ∈ Θ.live → x ∈ Θ.lifetimes := fun Θ x hx => by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx)
  have hΓY : ∀ x ∈ Γ.lifetimes, x ∈ Y := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  -- a fresh lifetime, dead in `Γ₂`
  obtain ⟨z, hz⟩ := Lifetime.exists_fresh (Y ∪ (δ₂ :: βs₂).toFinset ∪ βs₁.toFinset ∪ {δ₁} ∪
    ιs₂.toFinset ∪ Γ₂.lifetimes)
  simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at hz
  obtain ⟨⟨⟨⟨⟨hzY, hz₂⟩, hzβ₁⟩, -⟩, hzι⟩, hzΓ₂⟩ := hz
  have hβ₁Y : ∀ x ∈ βs₁, x ∉ Y ∧ ¬ (x = δ₂ ∨ x ∈ βs₂) := fun x hx => by
    have := hβ₁.not_mem hx
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, not_or] at this
    exact ⟨this.1, by tauto⟩
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, not_or] at hδ₁
  obtain ⟨⟨hδ₁Y, hδ₁δ₂, hδ₁β₂⟩, hδ₁β₁⟩ := hδ₁
  have hδ₁Y' : δ₁ ∉ Y := hδ₁Y
  set σ : Lifetime → Lifetime := fun x =>
    if x ∈ βs₁ then Lifetime.instList βs₁ ιs₂ x else if x = δ₂ ∨ x ∈ βs₂ then z else x
    with hσ
  have hσfix : ∀ x, x ∉ βs₁ → ¬ (x = δ₂ ∨ x ∈ βs₂) → σ x = x := fun x h1 h2 => by
    simp only [hσ, if_neg h1, if_neg h2]
  have hσβ : ∀ x ∈ βs₁, σ x = Lifetime.instList βs₁ ιs₂ x := fun x hx => by
    simp only [hσ, if_pos hx]
  have hσ₂ : ∀ x, x = δ₂ ∨ x ∈ βs₂ → σ x = z := fun x hx => by
    have : x ∉ βs₁ := fun hm => (hβ₁Y x hm).2 hx
    simp only [hσ, if_neg this, if_pos hx]
  have hσY : ∀ x ∈ Y, σ x = x := fun x hx =>
    hσfix x (fun hm => (hβ₁Y x hm).1 hx) (fun h2 => hY₂ x h2 hx)
  have hlenβ₁ : βs₁.length = ιs₂.length := by rw [hβ₁.1, hιlen₂]
  have hσmap : βs₁.map σ = ιs₂ := by
    rw [List.map_congr_left hσβ]
    exact Lifetime.instList_map hβ₁.2.1 hlenβ₁
  have hσι : ∀ x ∈ βs₁, σ x ∈ ιs₂ := fun x hx => by
    rw [hσβ x hx]; exact Lifetime.instList_mem hlenβ₁ hx
  -- the live lifetimes of `Γ₂`
  have hΓlive : ∀ x ∈ Γ.live, x ∈ Γ₂.live := fun x hx => Finset.mem_insert_of_mem (hnk₂ x hx)
  have hΓ₂live : ∀ x ∈ Γ₂.live, x = δ₂ ∨ x ∈ Γ.live ∨ x ∈ βs₂ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (LftCtx.mem_extend_live hx)
  have hσlive : ∀ l ∈ (Γ.extend βs₁ (LftVarConstraint.openFree (βs₁.map some) C')).live,
      σ l ∈ Γ₂.live := by
    intro l hl
    rcases LftCtx.mem_extend_live hl with hl | hl
    · rw [hσY l (hΓY l (hlv Γ l hl))]; exact hΓlive l hl
    · exact hlive₂ _ (hσι l hl)
  -- the morphism out of the opened context of the first step
  have hm₀ : LftMorph (Option.map σ)
      (Γ.extend βs₁ (LftVarConstraint.openFree (βs₁.map some) C')) Γ₂ := by
    refine LftMorph.extend_inst ?_ ?_ rfl ?_ ?_
    · intro k hk
      have hu := (Γ.liveValid k hk).1
      have hv := (Γ.liveValid k hk).2
      rw [Option.map_some, Option.map_some, hσY _ (hΓY _ (hlv Γ _ hu)),
        hσY _ (hΓY _ (hlv Γ _ hv))]
      have hk' : k ∈ (Γ.extendPre βs₂ E₂).constraints := by
        simp only [LftCtx.extendPre, Finset.mem_union]; exact Or.inl hk
      have hle : LftLe (Γ.extend βs₂ E₂) (some k.shorter) (some k.longer) := by
        have hP : Ctx.Le (Γ.extendPre βs₂ E₂) (Γ.extend βs₂ E₂) := by
          rw [LftCtx.extend_eq_killSet]; exact Ctx.Le.killSet_self _ _
        exact hP.lftLe (.assum hk')
      have h2 := LftMorph.lftLe_substDead (Ξ' := Γ.extend βs₂ E₂) (γ := δ₂)
        (subset_refl _) hle
      have hnd : ∀ x ∈ Γ.live, ¬ LftDead (Γ.extend βs₂ E₂) (some x) := fun x hx hd =>
        LftDead.some_iff.mp hd (hnk₂ x hx)
      rwa [LftCtx.substDead_of_not_dead (hnd _ hu), LftCtx.substDead_of_not_dead (hnd _ hv)]
        at h2
    · intro x hxΓ hxβ
      rw [Option.map_some]
      by_cases hx2 : x = δ₂ ∨ x ∈ βs₂
      · rw [hσ₂ x hx2]
        exact .mem (fun hm => hzΓ₂ (hlv _ _ hm))
      · rw [hσfix x hxβ hx2]
        refine .mem (fun hm => ?_)
        rcases hΓ₂live x hm with h | h | h
        · exact hx2 (Or.inl h)
        · exact hxΓ h
        · exact hx2 (Or.inr h)
    · refine ⟨βs₁.toFinset ∪ βs₂.toFinset ∪ {δ₂, z} ∪ ιs₂.toFinset, fun x hx => ?_⟩
      simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hx
      obtain ⟨⟨⟨hxβ₁, hxβ₂⟩, hxδ₂, hxz⟩, hxι⟩ := hx
      have hx2 : ¬ (x = δ₂ ∨ x ∈ βs₂) := by tauto
      refine ⟨by rw [Option.map_some, hσfix x hxβ₁ hx2], fun a ha => ?_⟩
      rcases a with _ | a
      · simp at ha
      · simp only [Option.map_some, Option.some.injEq] at ha
        by_cases haβ : a ∈ βs₁
        · exact absurd (ha ▸ hσι a haβ) hxι
        · by_cases ha2 : a = δ₂ ∨ a ∈ βs₂
          · rw [hσ₂ a ha2] at ha; exact absurd ha.symm hxz
          · rw [hσfix a haβ ha2] at ha; rw [ha]
    · have hC' : ∀ x ∈ LftVarConstraint.lifetimes C', σ x = x := fun x hx =>
        hσY x (Finset.mem_union_right _
          ((Value.allLifetimes_fnPtr_components (n := n₁) (C := C') (τs := τs')
            (τ := τ')).1 x hx))
      have heq : (LftVarConstraint.openFree (βs₁.map some) C').map
          (LftMorph.optMap (Option.map σ)) = LftVarConstraint.openFree (ιs₂.map some) C' := by
        have := LftVarConstraint.substLifetimes_openFree σ βs₁ C'
        rw [hσmap, LftVarConstraint.substLifetimes_eq_self hC'] at this
        rw [← this]
        rfl
      rw [heq]
      exact hsat₂
  have hδ₁Γ₁ : δ₁ ∉ (Γ.extend βs₁ (LftVarConstraint.openFree (βs₁.map some) C')).lifetimes :=
    fun hm => by
      rcases LftCtx.mem_extend_live (LftCtx.mem_live_of_mem_lifetimes hm) with h | h
      · exact hδ₁Y' (hΓY _ (hlv Γ _ h))
      · exact hδ₁β₁ h
  have hm := LftMorph.freshBelow_update hm₀ hδ₁Γ₁
    (fun l hl => LftCtx.freshBelow_le_live _ δ₂ (hσlive l hl))
  set σ' := Function.update σ δ₁ δ₂ with hσ'
  have hσ'ne : ∀ x, x ≠ δ₁ → σ' x = σ x := fun x hx => Function.update_of_ne hx _ _
  have hσ'Y : ∀ x ∈ Y, σ' x = x := fun x hx => by
    rw [hσ'ne x (fun he => hδ₁Y' (he ▸ hx)), hσY x hx]
  have hσ'map : βs₁.map σ' = ιs₂ := by
    rw [← hσmap]
    exact List.map_congr_left fun x hx => hσ'ne x (fun he => hδ₁β₁ (he ▸ hx))
  obtain ⟨hC₀X, hτs₀X, hτ₀X⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
    (τs := τs) (τ := τ)
  obtain ⟨-, hτs₁X, hτ₁X⟩ := Value.allLifetimes_fnPtr_components (n := n₁) (C := C')
    (τs := τs') (τ := τ')
  have hfix₀ : ∀ v ∈ τs, v.substLifetimes σ' = v := fun v hv =>
    Value.substLifetimes_eq_self fun x hx =>
      hσ'Y x (Finset.mem_union_left _ (Finset.mem_union_right _ (hτs₀X v hv x hx)))
  have hfix₁ : ∀ v ∈ τs', v.substLifetimes σ' = v := fun v hv =>
    Value.substLifetimes_eq_self fun x hx => hσ'Y x (Finset.mem_union_right _ (hτs₁X v hv x hx))
  refine ⟨hlen₁, ιs₁.map σ', by simp [hιlen₁], ?_, ?_, ?_, ?_, ?_⟩
  · intro ι hι
    obtain ⟨ι₀, hι₀, rfl⟩ := List.mem_map.mp hι
    rcases Finset.mem_insert.mp (hlive₁ ι₀ hι₀) with rfl | hι₀
    · rw [hσ', Function.update_self]; exact Finset.mem_insert_self _ _
    · rw [hσ'ne ι₀ (fun he => hδ₁Γ₁ (he ▸ hlv _ _ hι₀))]
      exact hσlive ι₀ hι₀
  · exact (LftVarConstraint.closed_openLft_congr (by simp) C).mp hcl₁
  · intro c hc
    have hC : LftVarConstraint.substLifetimes σ' C = C := LftVarConstraint.substLifetimes_eq_self
      fun x hx => hσ'Y x (Finset.mem_union_left _ (Finset.mem_union_right _ (hC₀X x hx)))
    rw [← hC, ← LftVarConstraint.substLifetimes_openFree] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc
    exact hm.lftLe (hsat₁ c₀ hc₀)
  · intro k hk
    have hk₁ : k < τs'.length := hlen₁ ▸ hk
    have hc := hRc hm (hargs₁ k hk)
    rw [Value.substLifetimes_openBody, Value.substLifetimes_openBody, hσ'map,
      hfix₁ _ (List.getElem_mem hk₁), hfix₀ _ (List.getElem_mem hk)] at hc
    exact hc
  · have hc := hRc hm hret₁
    rw [Value.substLifetimes_openBody, Value.substLifetimes_openBody, hσ'map,
      Value.substLifetimes_eq_self fun x hx =>
        hσ'Y x (Finset.mem_union_left _ (Finset.mem_union_right _ (hτ₀X x hx))),
      Value.substLifetimes_eq_self fun x hx => hσ'Y x (Finset.mem_union_right _ (hτ₁X x hx))]
      at hc
    exact hc

/-- `FnPremAt.inst` for the cofinite premises of a deep function-pointer certificate
    `fn<n₀>(τ⃗₀) → τ₀ where C₀ ≤ fn<n₁>(τ⃗₁) → τ₁ where C₁` (any relation `R` closed under
    collapses): at a fresh `γ`, the premises are instantiated in the premise context
    `Γ₂ = ((Γ.freshBelow γ) ∪ {β⃗₂, open(β⃗₂, C₂)}).freshBelow δ₂` of a step out of
    `fn<n₁>…`, which instantiates `β⃗₁` with `ι⃗₂`. -/
theorem fnPtr_cut_instD {R : LftCtx → Value → Value → Prop}
    (hRc : ∀ {Γ Ξ' : LftCtx} {σ : Lifetime → Lifetime} {a b : Value},
      LftMorph (Option.map σ) Γ Ξ' → R Γ a b → R Ξ' (a.substLifetimes σ) (b.substLifetimes σ))
    {Γ : LftCtx} {n₀ n₁ : Nat} {C₀ C₁ C₂ : List LftVarConstraint} {τs₀ τs₁ : List Value}
    {τ₀ τ₁ : Value} (hlen₀ : τs₀.length = τs₁.length) (L₀ : Finset Lifetime)
    (ιf₀ : Lifetime → List Lifetime → Lifetime → List Lifetime)
    (hc₀ : ∀ γ, γ ∉ L₀ ∪ Γ.lifetimes ∪ (Value.fnPtr n₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr n₁ C₁ τs₁ τ₁).allLifetimes → ∀ βs,
      Fresh n₁ βs (L₀ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr n₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr n₁ C₁ τs₁ τ₁).allLifetimes) →
      ∀ δ, δ ∉ L₀ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).lifetimes ∪
        (Value.fnPtr n₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr n₁ C₁ τs₁ τ₁).allLifetimes →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₁)) ∧
      (ιf₀ γ βs δ).length = n₀ ∧
      (∀ ι ∈ ιf₀ γ βs δ, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree
        (βs.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).freshBelow δ) ι) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody ((ιf₀ γ βs δ).map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₀)) ∧
      (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).freshBelow δ).SatisfiesList
        (LftVarConstraint.openFree ((ιf₀ γ βs δ).map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₀)))
    (hs₀ : ∀ γ, γ ∉ L₀ ∪ Γ.lifetimes ∪ (Value.fnPtr n₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr n₁ C₁ τs₁ τ₁).allLifetimes → ∀ βs,
      Fresh n₁ βs (L₀ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr n₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr n₁ C₁ τs₁ τ₁).allLifetimes) →
      ∀ δ, δ ∉ L₀ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).lifetimes ∪
        (Value.fnPtr n₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr n₁ C₁ τs₁ τ₁).allLifetimes →
      ∀ k (hk : k < τs₀.length),
      R (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).freshBelow δ)
        (((τs₁[k]'(hlen₀ ▸ hk)).mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
        ((τs₀[k].mapOptLifetimes (Γ.substDead γ)).openBody ((ιf₀ γ βs δ).map some)))
    (hr₀ : ∀ γ, γ ∉ L₀ ∪ Γ.lifetimes ∪ (Value.fnPtr n₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr n₁ C₁ τs₁ τ₁).allLifetimes → ∀ βs,
      Fresh n₁ βs (L₀ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr n₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr n₁ C₁ τs₁ τ₁).allLifetimes) →
      ∀ δ, δ ∉ L₀ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).lifetimes ∪
        (Value.fnPtr n₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr n₁ C₁ τs₁ τ₁).allLifetimes →
      R (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).freshBelow δ)
        ((τ₀.mapOptLifetimes (Γ.substDead γ)).openBody ((ιf₀ γ βs δ).map some))
        ((τ₁.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some)))
    {γ δ₂ : Lifetime} {βs₂ ιs₂ : List Lifetime}
    (hγ : γ ∉ L₀ ∪ Γ.lifetimes ∪ (Value.fnPtr n₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr n₁ C₁ τs₁ τ₁).allLifetimes)
    (hY₂ : ∀ x, x = δ₂ ∨ x ∈ βs₂ → x ∉ (Γ.freshBelow γ).lifetimes ∪
      (Value.fnPtr n₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr n₁ C₁ τs₁ τ₁).allLifetimes)
    (hcl₂ : LftVarConstraint.Closed (LftVarConstraint.openBody (βs₂.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ) C₂)))
    (hιlen₂ : ιs₂.length = n₁)
    (hlive₂ : ∀ ι ∈ ιs₂, LftLive (((Γ.freshBelow γ).extend βs₂ (LftVarConstraint.openFree
      (βs₂.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).freshBelow δ₂) ι)
    (hsat₂ : (((Γ.freshBelow γ).extend βs₂ (LftVarConstraint.openFree (βs₂.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).freshBelow δ₂).SatisfiesList
      (LftVarConstraint.openFree (ιs₂.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C₁))) :
    ∃ ιs : List Lifetime, ιs.length = n₀ ∧
      (∀ ι ∈ ιs, LftLive (((Γ.freshBelow γ).extend βs₂ (LftVarConstraint.openFree
        (βs₂.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).freshBelow δ₂) ι) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₀)) ∧
      (((Γ.freshBelow γ).extend βs₂ (LftVarConstraint.openFree (βs₂.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).freshBelow δ₂).SatisfiesList
        (LftVarConstraint.openFree (ιs.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C₀)) ∧
      (∀ k (hk : k < τs₀.length),
        R (((Γ.freshBelow γ).extend βs₂ (LftVarConstraint.openFree (βs₂.map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).freshBelow δ₂)
          (((τs₁[k]'(hlen₀ ▸ hk)).mapOptLifetimes (Γ.substDead γ)).openBody (ιs₂.map some))
          ((τs₀[k].mapOptLifetimes (Γ.substDead γ)).openBody (ιs.map some))) ∧
      R (((Γ.freshBelow γ).extend βs₂ (LftVarConstraint.openFree (βs₂.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).freshBelow δ₂)
        ((τ₀.mapOptLifetimes (Γ.substDead γ)).openBody (ιs.map some))
        ((τ₁.mapOptLifetimes (Γ.substDead γ)).openBody (ιs₂.map some)) := by
  set g := Γ.substDead γ with hg
  set v₀ := Value.fnPtr n₀ C₀ τs₀ τ₀ with hv₀
  set v₁ := Value.fnPtr n₁ C₁ τs₁ τ₁ with hv₁
  have e₀ : v₀.mapOptLifetimes g = Value.fnPtr n₀ (LftVarConstraint.mapFree g C₀)
      (τs₀.map (Value.mapOptLifetimes g)) (τ₀.mapOptLifetimes g) := by
    simp only [hv₀, Value.mapOptLifetimes]
  have e₁ : v₁.mapOptLifetimes g = Value.fnPtr n₁ (LftVarConstraint.mapFree g C₁)
      (τs₁.map (Value.mapOptLifetimes g)) (τ₁.mapOptLifetimes g) := by
    simp only [hv₁, Value.mapOptLifetimes]
  have hsub₀ := Value.allLifetimes_replaced_subset e₀
  have hsub₁ := Value.allLifetimes_replaced_subset e₁
  set Y₀ := (Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes with hY₀
  have hY : ∀ x, x ∈ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr n₀ (LftVarConstraint.mapFree g C₀)
      (τs₀.map (Value.mapOptLifetimes g)) (τ₀.mapOptLifetimes g)).allLifetimes ∪
      (Value.fnPtr n₁ (LftVarConstraint.mapFree g C₁)
      (τs₁.map (Value.mapOptLifetimes g)) (τ₁.mapOptLifetimes g)).allLifetimes → x ∈ Y₀ :=
    fun x hx => by
      simp only [hY₀, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · rcases Finset.mem_union.mp (hsub₀ hx) with hx | hx
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr hx)
      · rcases Finset.mem_union.mp (hsub₁ hx) with hx | hx
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
  -- the first step, opened fresh for everything (the second step included)
  obtain ⟨βs₁, hβ₁⟩ := Fresh.exists (L₀ ∪ Y₀ ∪ (δ₂ :: βs₂).toFinset) n₁
  obtain ⟨δ₁, hδ₁⟩ := Lifetime.exists_fresh (L₀ ∪ ((Γ.freshBelow γ).extend βs₁
    (LftVarConstraint.openFree (βs₁.map some) (LftVarConstraint.mapFree g C₁))).lifetimes ∪
    Y₀ ∪ (δ₂ :: βs₂).toFinset ∪ βs₁.toFinset)
  simp only [Finset.mem_union, not_or] at hδ₁
  obtain ⟨⟨⟨⟨hδ₁L, hδ₁Γ''⟩, hδ₁Y⟩, hδ₁₂⟩, hδ₁β⟩ := hδ₁
  have hfr₁ : Fresh n₁ βs₁ (L₀ ∪ (Γ.freshBelow γ).lifetimes ∪ v₀.allLifetimes ∪
      v₁.allLifetimes) :=
    hβ₁.mono (by intro x; simp only [hY₀, Finset.mem_union]; tauto)
  have hδ₁' : δ₁ ∉ L₀ ∪ ((Γ.freshBelow γ).extend βs₁ (LftVarConstraint.openFree (βs₁.map some)
      (LftVarConstraint.mapFree g C₁))).lifetimes ∪ v₀.allLifetimes ∪ v₁.allLifetimes := by
    simp only [hY₀, Finset.mem_union, not_or] at hδ₁Y ⊢
    exact ⟨⟨⟨hδ₁L, hδ₁Γ''⟩, hδ₁Y.1.2⟩, hδ₁Y.2⟩
  obtain ⟨hcl₁', hιlen₁, hlive₁, hcl₁, hsat₁⟩ := hc₀ γ hγ βs₁ hfr₁ δ₁ hδ₁'
  have hP : FnPremAt R (Γ.freshBelow γ) n₀ βs₁ δ₁ (LftVarConstraint.mapFree g C₀)
      (τs₀.map (Value.mapOptLifetimes g)) (τ₀.mapOptLifetimes g)
      (LftVarConstraint.mapFree g C₁) (τs₁.map (Value.mapOptLifetimes g))
      (τ₁.mapOptLifetimes g) := by
    refine ⟨by simp only [List.length_map, hlen₀], hcl₁', ιf₀ γ βs₁ δ₁, hιlen₁, hlive₁, hcl₁,
      hsat₁, fun k hk => ?_, hr₀ γ hγ βs₁ hfr₁ δ₁ hδ₁'⟩
    have hk₀ : k < τs₀.length := by simpa only [List.length_map] using hk
    simp only [List.getElem_map]
    exact hs₀ γ hγ βs₁ hfr₁ δ₁ hδ₁' k hk₀
  have hnk₂ : ∀ x ∈ (Γ.freshBelow γ).live, x ∈ ((Γ.freshBelow γ).extend βs₂
      (LftVarConstraint.openFree (βs₂.map some) (LftVarConstraint.mapFree g C₂))).live :=
    fun x hx => LftCtx.mem_extend_replaced_live hcl₂ (Or.inl hx)
  obtain ⟨hlen, ιs, hιlen, hlive, hcl, hsat, hargs, hret⟩ := FnPremAt.inst hRc
    (fun x hx hm => hY₂ x hx (hY x hm))
    (hβ₁.mono fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hY x hx))
      · exact Finset.mem_union_right _ hx)
    (fun hm => by
      rcases Finset.mem_union.mp hm with hm | hm
      · rcases Finset.mem_union.mp hm with hm | hm
        · exact hδ₁Y (hY _ hm)
        · exact hδ₁₂ hm
      · exact hδ₁β hm)
    hnk₂ hP hιlen₂ hlive₂ hsat₂
  refine ⟨ιs, hιlen, hlive, hcl, hsat, fun k hk => ?_, hret⟩
  have h := hargs k (by simpa only [List.length_map] using hk)
  simp only [List.getElem_map] at h
  exact h

/-- A function-pointer comparison at one fresh choice `(γ₀, β⃗, δ₀)` (the premises of
    `Subtype-FnPtr`, with the instantiation `ι⃗`) gives the deep, cofinite rule: the premises
    are renamed to every other fresh choice (`fnPtr_deep_of_at`). -/
theorem SubtypeDTF.fnPtr_of_at {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {n n' : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value} {γ₀ δ₀ : Lifetime}
    {βs ιs : List Lifetime}
    (hcs : (Value.fnPtr n C τs τ).Callable D Δ)
    (hcs' : (Value.fnPtr n' C' τs' τ').Callable D Δ)
    (hw' : (Value.fnPtr n' C' τs' τ').WellFormed D Δ) (hlen : τs.length = τs'.length)
    (hγ : γ₀ ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n' C' τs' τ').allLifetimes)
    (hfr : Fresh n' βs ((Γ.freshBelow γ₀).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n' C' τs' τ').allLifetimes))
    (hδ : δ₀ ∉ ((Γ.freshBelow γ₀).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).lifetimes ∪
      (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n' C' τs' τ').allLifetimes)
    (hc : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ₀) C')) ∧
      ιs.length = n ∧
      (∀ ι ∈ ιs, LftLive (((Γ.freshBelow γ₀).extend βs (LftVarConstraint.openFree
        (βs.map some) (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).freshBelow δ₀) ι) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ₀) C)) ∧
      (((Γ.freshBelow γ₀).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).freshBelow δ₀).SatisfiesList
        (LftVarConstraint.openFree (ιs.map some) (LftVarConstraint.mapFree (Γ.substDead γ₀) C)))
    (hs : ∀ k (hk : k < τs.length),
      SubtypeDTF D Δ (((Γ.freshBelow γ₀).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).freshBelow δ₀) ∅
        ((τs'[k].mapOptLifetimes (Γ.substDead γ₀)).openBody (βs.map some))
        ((τs[k].mapOptLifetimes (Γ.substDead γ₀)).openBody (ιs.map some)))
    (ht : SubtypeDTF D Δ (((Γ.freshBelow γ₀).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ₀) C'))).freshBelow δ₀) ∅
        ((τ.mapOptLifetimes (Γ.substDead γ₀)).openBody (ιs.map some))
        ((τ'.mapOptLifetimes (Γ.substDead γ₀)).openBody (βs.map some))) :
    SubtypeDTF D Δ Γ Α (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ') := by
  obtain ⟨ιf, hc', hs', hr'⟩ := fnPtr_deep_of_at (R := fun Θ a b => SubtypeDTF D Δ Θ ∅ a b)
    (fun ρ h => by have h' := h.renameU ρ; rwa [Finset.image_empty] at h') rfl rfl hlen hγ hfr
    hδ hc hs ht ∅
  exact .fnPtr rfl rfl hcs hcs' hlen ∅ ιf hc' hs' hr' hw'

/-- The `fnPtr ∘ fnPtr` case of the cut: the second step is opened at a fresh
    `(γ, β⃗, δ)` (instantiation `ι⃗₂` of the middle type), the first one is instantiated in
    its premise context (`fnPtr_cut_instD`), and the components are composed with the
    `small` callbacks. -/
theorem SubtypeDTFH.fnPtr_cut {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet}
    {n m k₀ k₁ k₂ : Nat} {C₀ C₁ C₂ : List LftVarConstraint} {τs₀ τs₁ τs₂ : List Value}
    {τ₀ τ₁ τ₂ : Value} (focus : Bool)
    (small : ∀ j < (if focus then n + 1 else m + 1), DTFHComposable D Δ j)
    (hcsA : (Value.fnPtr k₀ C₀ τs₀ τ₀).Callable D Δ)
    (hcsC : (Value.fnPtr k₂ C₂ τs₂ τ₂).Callable D Δ)
    (hwC : (Value.fnPtr k₂ C₂ τs₂ τ₂).WellFormed D Δ)
    (hlen₀ : τs₀.length = τs₁.length) (L₀ : Finset Lifetime)
    (ιf₀ : Lifetime → List Lifetime → Lifetime → List Lifetime)
    (hc₀ : ∀ γ, γ ∉ L₀ ∪ Γ.lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes → ∀ βs,
      Fresh k₁ βs (L₀ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes) →
      ∀ δ, δ ∉ L₀ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).lifetimes ∪
        (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₁)) ∧
      (ιf₀ γ βs δ).length = k₀ ∧
      (∀ ι ∈ ιf₀ γ βs δ, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).freshBelow δ) ι) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody ((ιf₀ γ βs δ).map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₀)) ∧
      (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).freshBelow δ).SatisfiesList
        (LftVarConstraint.openFree ((ιf₀ γ βs δ).map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₀)))
    (hs₀ : ∀ γ, γ ∉ L₀ ∪ Γ.lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes → ∀ βs,
      Fresh k₁ βs (L₀ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes) →
      ∀ δ, δ ∉ L₀ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).lifetimes ∪
        (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes →
      ∀ j (hj : j < τs₀.length),
      SubtypeDTFH D Δ n (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).freshBelow δ) ∅
        (((τs₁[j]'(hlen₀ ▸ hj)).mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
        ((τs₀[j].mapOptLifetimes (Γ.substDead γ)).openBody ((ιf₀ γ βs δ).map some)))
    (hr₀ : ∀ γ, γ ∉ L₀ ∪ Γ.lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes → ∀ βs,
      Fresh k₁ βs (L₀ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes) →
      ∀ δ, δ ∉ L₀ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).lifetimes ∪
        (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes →
      SubtypeDTFH D Δ n (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).freshBelow δ) ∅
        ((τ₀.mapOptLifetimes (Γ.substDead γ)).openBody ((ιf₀ γ βs δ).map some))
        ((τ₁.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some)))
    (hlen₁ : τs₁.length = τs₂.length) (L₁ : Finset Lifetime)
    (ιf₁ : Lifetime → List Lifetime → Lifetime → List Lifetime)
    (hc₁ : ∀ γ, γ ∉ L₁ ∪ Γ.lifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
        (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes → ∀ βs,
      Fresh k₂ βs (L₁ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
        (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes) →
      ∀ δ, δ ∉ L₁ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).lifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪ (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₂)) ∧
      (ιf₁ γ βs δ).length = k₁ ∧
      (∀ ι ∈ ιf₁ γ βs δ, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).freshBelow δ) ι) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody ((ιf₁ γ βs δ).map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₁)) ∧
      (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).freshBelow δ).SatisfiesList
        (LftVarConstraint.openFree ((ιf₁ γ βs δ).map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁)))
    (hs₁ : ∀ γ, γ ∉ L₁ ∪ Γ.lifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
        (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes → ∀ βs,
      Fresh k₂ βs (L₁ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
        (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes) →
      ∀ δ, δ ∉ L₁ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).lifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪ (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes →
      ∀ j (hj : j < τs₁.length),
      SubtypeDTFH D Δ m (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).freshBelow δ) ∅
        (((τs₂[j]'(hlen₁ ▸ hj)).mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
        ((τs₁[j].mapOptLifetimes (Γ.substDead γ)).openBody ((ιf₁ γ βs δ).map some)))
    (hr₁ : ∀ γ, γ ∉ L₁ ∪ Γ.lifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
        (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes → ∀ βs,
      Fresh k₂ βs (L₁ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
        (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes) →
      ∀ δ, δ ∉ L₁ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).lifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪ (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes →
      SubtypeDTFH D Δ m (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).freshBelow δ) ∅
        ((τ₁.mapOptLifetimes (Γ.substDead γ)).openBody ((ιf₁ γ βs δ).map some))
        ((τ₂.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some)))
    (hw₀ : (Value.fnPtr k₀ C₀ τs₀ τ₀).WellFormedL D Δ) (hw₂ : (Value.fnPtr k₂ C₂ τs₂ τ₂).WellFormedL D Δ)
    (hl₀ : (Value.fnPtr k₀ C₀ τs₀ τ₀).Closed) (hl₂ : (Value.fnPtr k₂ C₂ τs₂ τ₂).Closed)
    (hcs₀ : (Value.fnPtr k₀ C₀ τs₀ τ₀).WellFormedCS D Δ) :
    SubtypeDTF D Δ Γ Α (.fnPtr k₀ C₀ τs₀ τ₀) (.fnPtr k₂ C₂ τs₂ τ₂) := by
  obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh (L₀ ∪ L₁ ∪ Γ.lifetimes ∪
    (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
    (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes)
  simp only [Finset.mem_union, not_or] at hγ
  obtain ⟨⟨⟨⟨⟨hγL₀, hγL₁⟩, hγΓ⟩, hγ₀⟩, hγ₁⟩, hγ₂⟩ := hγ
  obtain ⟨βs, hβ⟩ := Fresh.exists (L₁ ∪ (Γ.freshBelow γ).lifetimes ∪
    (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
    (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes) k₂
  obtain ⟨δ, hδ⟩ := Lifetime.exists_fresh (L₁ ∪ ((Γ.freshBelow γ).extend βs
    (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).lifetimes ∪
    (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
    (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes)
  simp only [Finset.mem_union, not_or] at hδ
  obtain ⟨⟨⟨⟨hδL, hδΓ⟩, hδ₀⟩, hδ₁⟩, hδ₂⟩ := hδ
  have hfr₁ : Fresh k₂ βs (L₁ ∪ (Γ.freshBelow γ).lifetimes ∪
      (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪ (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes) :=
    hβ.mono (by intro x; simp only [Finset.mem_union]; tauto)
  have hγ₁' : γ ∉ L₁ ∪ Γ.lifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
      (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes := by
    simp only [Finset.mem_union, not_or]; exact ⟨⟨⟨hγL₁, hγΓ⟩, hγ₁⟩, hγ₂⟩
  have hδ' : δ ∉ L₁ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).lifetimes ∪
      (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪ (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes := by
    simp only [Finset.mem_union, not_or]; exact ⟨⟨⟨hδL, hδΓ⟩, hδ₁⟩, hδ₂⟩
  obtain ⟨hcl₂, hιlen₂, hlive₂, -, hsat₂⟩ := hc₁ γ hγ₁' βs hfr₁ δ hδ'
  have hδfr := fnPrem_δ_fresh hcl₂ hδΓ
  have hY₂ : ∀ x, x = δ ∨ x ∈ βs → x ∉ (Γ.freshBelow γ).lifetimes ∪
      (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes := by
    rintro x (rfl | hx) hm
    · simp only [Finset.mem_union] at hm
      rcases hm with (hm | hm) | hm
      · exact hδfr.1 hm
      · exact hδ₀ hm
      · exact hδ₁ hm
    · exact hβ.not_mem hx (by simp only [Finset.mem_union] at hm ⊢; tauto)
  obtain ⟨ιs, hιlen, hlive, hcl, hsat, hargs, hret⟩ := fnPtr_cut_instD
    (R := fun Θ a b => SubtypeDTFH D Δ n Θ ∅ a b) (fun hm h => h.collapse (Nat.le_refl _) hm
      (by rw [Finset.image_empty]; exact AlphaRetarget.empty))
    hlen₀ L₀ ιf₀ hc₀ hs₀ hr₀ (γ := γ)
    (by simp only [Finset.mem_union, not_or]; exact ⟨⟨⟨hγL₀, hγΓ⟩, hγ₀⟩, hγ₁⟩)
    hY₂ hcl₂ hιlen₂ hlive₂ hsat₂
  obtain ⟨h₀s, h₀r⟩ := Value.fnPtr_mapOpt_open_wf hD (Γ.substDead γ) hl₀ hw₀ hιlen
  obtain ⟨h₂s, h₂r⟩ := Value.fnPtr_mapOpt_open_wf hD (Γ.substDead γ) hl₂ hw₂ hβ.1
  have h₀cs := Value.WellFormedCS.fnPtr_mapOpt_open (Γ.substDead γ) hcs₀ hιlen
  have h₂cs := Value.WellFormedCS.fnPtr_mapOpt_open (Γ.substDead γ) hwC.toCS hβ.1
  have hγ' : γ ∉ Γ.lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
      (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes := by
    simp only [Finset.mem_union, not_or]; exact ⟨⟨hγΓ, hγ₀⟩, hγ₂⟩
  have hfr' : Fresh k₂ βs ((Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
      (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes) :=
    hβ.mono fun x hx => by
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
  have hδ'' : δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).lifetimes ∪
      (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes := by
    simp only [Finset.mem_union, not_or]; exact ⟨⟨hδΓ, hδ₀⟩, hδ₂⟩
  refine SubtypeDTF.fnPtr_of_at hcsA hcsC hwC (hlen₀.trans hlen₁) hγ' hfr' hδ''
    ⟨hcl₂, hιlen, hlive, hcl, hsat⟩ (fun j hj => ?_) ?_
  · have hx := hs₁ γ hγ₁' βs hfr₁ δ hδ' j (by omega)
    have hcsj := h₂cs.1 _ (List.getElem_mem (show j < τs₂.length by omega))
    have hy := hargs j hj
    cases focus with
    | true =>
        exact ((small n (by simp)).1 hy).2 (h₀s _ (List.getElem_mem hj)).2
          (h₂s _ (List.getElem_mem _)).1 (h₀s _ (List.getElem_mem hj)).1 hx.erase
    | false =>
        exact ((small m (by simp)).1 hx).1 (h₂s _ (List.getElem_mem _)).2
          (h₂s _ (List.getElem_mem _)).1 (h₀s _ (List.getElem_mem hj)).1 hy.erase
  · have hy := hr₁ γ hγ₁' βs hfr₁ δ hδ'
    cases focus with
    | true =>
        exact ((small n (by simp)).1 hret).1 h₀r.2 h₀r.1 h₂r.1 hy.erase
    | false =>
        exact ((small m (by simp)).1 hy).2 h₂r.2 h₀r.1 h₂r.1 hret.erase

/-- The `fnPtr ∘ fnPtr` case of the cut: the second step is opened at a fresh
    `(γ, β⃗, δ)` (instantiation `ι⃗₂` of the middle type), the first one is instantiated in
    its premise context (`fnPtr_cut_instD`), and the components are composed with the
    `small` callbacks. -/
theorem SharedDTFH.fnPtr_cut {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {n m k₀ k₁ k₂ : Nat} {C₀ C₁ C₂ : List LftVarConstraint} {τs₀ τs₁ τs₂ : List Value}
    {τ₀ τ₁ τ₂ : Value} (focus : Bool)
    (small : ∀ j < (if focus then n + 1 else m + 1), DTFHComposableS D Δ j)
    (hcsA : (Value.fnPtr k₀ C₀ τs₀ τ₀).Callable D Δ)
    (hcsC : (Value.fnPtr k₂ C₂ τs₂ τ₂).Callable D Δ)
    (hwC : (Value.fnPtr k₂ C₂ τs₂ τ₂).WellFormed D Δ)
    (hlen₀ : τs₀.length = τs₁.length) (L₀ : Finset Lifetime)
    (ιf₀ : Lifetime → List Lifetime → Lifetime → List Lifetime)
    (hc₀ : ∀ γ, γ ∉ L₀ ∪ Γ.lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes → ∀ βs,
      Fresh k₁ βs (L₀ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes) →
      ∀ δ, δ ∉ L₀ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).lifetimes ∪
        (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₁)) ∧
      (ιf₀ γ βs δ).length = k₀ ∧
      (∀ ι ∈ ιf₀ γ βs δ, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).freshBelow δ) ι) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody ((ιf₀ γ βs δ).map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₀)) ∧
      (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).freshBelow δ).SatisfiesList
        (LftVarConstraint.openFree ((ιf₀ γ βs δ).map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₀)))
    (hs₀ : ∀ γ, γ ∉ L₀ ∪ Γ.lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes → ∀ βs,
      Fresh k₁ βs (L₀ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes) →
      ∀ δ, δ ∉ L₀ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).lifetimes ∪
        (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes →
      ∀ j (hj : j < τs₀.length),
      SharedDTFH D Δ n (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).freshBelow δ)
        (((τs₁[j]'(hlen₀ ▸ hj)).mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
        ((τs₀[j].mapOptLifetimes (Γ.substDead γ)).openBody ((ιf₀ γ βs δ).map some)))
    (hr₀ : ∀ γ, γ ∉ L₀ ∪ Γ.lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes → ∀ βs,
      Fresh k₁ βs (L₀ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes) →
      ∀ δ, δ ∉ L₀ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).lifetimes ∪
        (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes →
      SharedDTFH D Δ n (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).freshBelow δ)
        ((τ₀.mapOptLifetimes (Γ.substDead γ)).openBody ((ιf₀ γ βs δ).map some))
        ((τ₁.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some)))
    (hlen₁ : τs₁.length = τs₂.length) (L₁ : Finset Lifetime)
    (ιf₁ : Lifetime → List Lifetime → Lifetime → List Lifetime)
    (hc₁ : ∀ γ, γ ∉ L₁ ∪ Γ.lifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
        (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes → ∀ βs,
      Fresh k₂ βs (L₁ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
        (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes) →
      ∀ δ, δ ∉ L₁ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).lifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪ (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₂)) ∧
      (ιf₁ γ βs δ).length = k₁ ∧
      (∀ ι ∈ ιf₁ γ βs δ, LftLive (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).freshBelow δ) ι) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody ((ιf₁ γ βs δ).map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₁)) ∧
      (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).freshBelow δ).SatisfiesList
        (LftVarConstraint.openFree ((ιf₁ γ βs δ).map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁)))
    (hs₁ : ∀ γ, γ ∉ L₁ ∪ Γ.lifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
        (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes → ∀ βs,
      Fresh k₂ βs (L₁ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
        (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes) →
      ∀ δ, δ ∉ L₁ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).lifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪ (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes →
      ∀ j (hj : j < τs₁.length),
      SharedDTFH D Δ m (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).freshBelow δ)
        (((τs₂[j]'(hlen₁ ▸ hj)).mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
        ((τs₁[j].mapOptLifetimes (Γ.substDead γ)).openBody ((ιf₁ γ βs δ).map some)))
    (hr₁ : ∀ γ, γ ∉ L₁ ∪ Γ.lifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
        (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes → ∀ βs,
      Fresh k₂ βs (L₁ ∪ (Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
        (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes) →
      ∀ δ, δ ∉ L₁ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).lifetimes ∪
        (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪ (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes →
      SharedDTFH D Δ m (((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).freshBelow δ)
        ((τ₁.mapOptLifetimes (Γ.substDead γ)).openBody ((ιf₁ γ βs δ).map some))
        ((τ₂.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some)))
    (hw₀ : (Value.fnPtr k₀ C₀ τs₀ τ₀).WellFormedL D Δ) (hw₂ : (Value.fnPtr k₂ C₂ τs₂ τ₂).WellFormedL D Δ)
    (hl₀ : (Value.fnPtr k₀ C₀ τs₀ τ₀).Closed) (hl₂ : (Value.fnPtr k₂ C₂ τs₂ τ₂).Closed) :
    SharedDTF D Δ Γ (.fnPtr k₀ C₀ τs₀ τ₀) (.fnPtr k₂ C₂ τs₂ τ₂) := by
  obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh (L₀ ∪ L₁ ∪ Γ.lifetimes ∪
    (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
    (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes)
  simp only [Finset.mem_union, not_or] at hγ
  obtain ⟨⟨⟨⟨⟨hγL₀, hγL₁⟩, hγΓ⟩, hγ₀⟩, hγ₁⟩, hγ₂⟩ := hγ
  obtain ⟨βs, hβ⟩ := Fresh.exists (L₁ ∪ (Γ.freshBelow γ).lifetimes ∪
    (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
    (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes) k₂
  obtain ⟨δ, hδ⟩ := Lifetime.exists_fresh (L₁ ∪ ((Γ.freshBelow γ).extend βs
    (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).lifetimes ∪
    (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
    (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes)
  simp only [Finset.mem_union, not_or] at hδ
  obtain ⟨⟨⟨⟨hδL, hδΓ⟩, hδ₀⟩, hδ₁⟩, hδ₂⟩ := hδ
  have hfr₁ : Fresh k₂ βs (L₁ ∪ (Γ.freshBelow γ).lifetimes ∪
      (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪ (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes) :=
    hβ.mono (by intro x; simp only [Finset.mem_union]; tauto)
  have hγ₁' : γ ∉ L₁ ∪ Γ.lifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪
      (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes := by
    simp only [Finset.mem_union, not_or]; exact ⟨⟨⟨hγL₁, hγΓ⟩, hγ₁⟩, hγ₂⟩
  have hδ' : δ ∉ L₁ ∪ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).lifetimes ∪
      (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes ∪ (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes := by
    simp only [Finset.mem_union, not_or]; exact ⟨⟨⟨hδL, hδΓ⟩, hδ₁⟩, hδ₂⟩
  obtain ⟨hcl₂, hιlen₂, hlive₂, -, hsat₂⟩ := hc₁ γ hγ₁' βs hfr₁ δ hδ'
  have hδfr := fnPrem_δ_fresh hcl₂ hδΓ
  have hY₂ : ∀ x, x = δ ∨ x ∈ βs → x ∉ (Γ.freshBelow γ).lifetimes ∪
      (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₁ C₁ τs₁ τ₁).allLifetimes := by
    rintro x (rfl | hx) hm
    · simp only [Finset.mem_union] at hm
      rcases hm with (hm | hm) | hm
      · exact hδfr.1 hm
      · exact hδ₀ hm
      · exact hδ₁ hm
    · exact hβ.not_mem hx (by simp only [Finset.mem_union] at hm ⊢; tauto)
  obtain ⟨ιs, hιlen, hlive, hcl, hsat, hargs, hret⟩ := fnPtr_cut_instD
    (R := SharedDTFH D Δ n) (fun hm h => h.collapse (Nat.le_refl _) hm)
    hlen₀ L₀ ιf₀ hc₀ hs₀ hr₀ (γ := γ)
    (by simp only [Finset.mem_union, not_or]; exact ⟨⟨⟨hγL₀, hγΓ⟩, hγ₀⟩, hγ₁⟩)
    hY₂ hcl₂ hιlen₂ hlive₂ hsat₂
  obtain ⟨h₀s, h₀r⟩ := Value.fnPtr_mapOpt_open_wf hD (Γ.substDead γ) hl₀ hw₀ hιlen
  obtain ⟨h₂s, h₂r⟩ := Value.fnPtr_mapOpt_open_wf hD (Γ.substDead γ) hl₂ hw₂ hβ.1
  have hγ' : γ ∉ Γ.lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
      (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes := by
    simp only [Finset.mem_union, not_or]; exact ⟨⟨hγΓ, hγ₀⟩, hγ₂⟩
  have hfr' : Fresh k₂ βs ((Γ.freshBelow γ).lifetimes ∪ (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪
      (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes) :=
    hβ.mono fun x hx => by
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
  have hδ'' : δ ∉ ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ) C₂))).lifetimes ∪
      (Value.fnPtr k₀ C₀ τs₀ τ₀).allLifetimes ∪ (Value.fnPtr k₂ C₂ τs₂ τ₂).allLifetimes := by
    simp only [Finset.mem_union, not_or]; exact ⟨⟨hδΓ, hδ₀⟩, hδ₂⟩
  refine SharedDTF.fnPtr_of_at hcsA hcsC hwC (hlen₀.trans hlen₁) hγ' hfr' hδ''
    ⟨hcl₂, hιlen, hlive, hcl, hsat⟩ (fun j hj => ?_) ?_
  · have hx := hs₁ γ hγ₁' βs hfr₁ δ hδ' j (by omega)
    have hy := hargs j hj
    cases focus with
    | true =>
        exact ((small n (by simp)) hy).2 (h₀s _ (List.getElem_mem hj)).2
          (h₂s _ (List.getElem_mem _)).1 (h₀s _ (List.getElem_mem hj)).1 hx.erase
    | false =>
        exact ((small m (by simp)) hx).1 (h₂s _ (List.getElem_mem _)).2
          (h₂s _ (List.getElem_mem _)).1 (h₀s _ (List.getElem_mem hj)).1 hy.erase
  · have hy := hr₁ γ hγ₁' βs hfr₁ δ hδ'
    cases focus with
    | true =>
        exact ((small n (by simp)) hret).1 h₀r.2 h₀r.1 h₂r.1 hy.erase
    | false =>
        exact ((small m (by simp)) hy).2 h₂r.2 h₀r.1 h₂r.1 hret.erase

end BorrowCheck.BC

end
