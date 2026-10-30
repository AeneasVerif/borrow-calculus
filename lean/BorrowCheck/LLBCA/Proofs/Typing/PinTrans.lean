module

public import BorrowCheck.LLBCA.Proofs.Typing.PinRebind

/-!
# Composing pinned relations

Two pinned relations (`doc/Proofs/llbca.typ`, § Basic) in `shared-strict` over `ext(Γ)` compose:
the two alias lists are made disjoint from each other and from the lifetimes occurring in the
other chain (renaming the aliases along permutations which also rename the bounds of the
chains, `Pin.BSteps.rename_strict`), then each chain is lifted into the alias context of the
union of the two lists (`Pin.BSteps.lift_strict`, the aliases of the other list being fresh
live lifetimes for it). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **Renaming a bounded chain of `shared-strict` steps** in the alias context of `fs`/`κs`
    along a permutation fixing the lifetimes of `Γ` and the aliased lifetimes: the aliases, the
    endpoints and the bound are renamed. -/
theorem Pin.BSteps.rename_strict (ρ : Equiv.Perm Lifetime) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {fs κs : List Lifetime} {B : Finset Lifetime} {a b : BC.Value}
    (hΓ : ∀ x ∈ Γ.lifetimes, ρ x = x) (hκ : ∀ κ ∈ κs, ρ κ = κ)
    (h : Relation.ReflTransGen
      (Pin.BStep D Δ (Pin.aliasLft Γ fs κs) (Pin.StepMode (.ext Γ) .sharedStrict) B) a b) :
    Relation.ReflTransGen
      (Pin.BStep D Δ (Pin.aliasLft Γ (fs.map ρ) κs) (Pin.StepMode (.ext Γ) .sharedStrict)
        (B.image ρ)) (a.substLifetimes ρ) (b.substLifetimes ρ) := by
  induction h with
  | refl => exact .refl
  | @tail y z _ hs ih =>
    obtain ⟨X, m', hm, hsub, hX⟩ := hs
    obtain rfl := hm.eq_sharedStrict
    have h' := Pin.ext_step_rename ρ (by simp [BC.LftSet.lifetimes]) hX
    rw [Pin.aliasLft_substLifetimes ρ hΓ hκ] at h'
    refine ih.tail ⟨X.image ρ, .sharedStrict, Or.inl rfl, ?_, h'⟩
    intro x hx
    simp only [Finset.mem_union, BC.Value.allLifetimes_substLifetimes, Finset.mem_image] at hx
    rcases hx with ((⟨w, hw, rfl⟩ | hm0) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
    · exact Finset.mem_image_of_mem ρ (hsub (by simp [hw]))
    · simp [BC.ExtSubtypeMode.lifetimes] at hm0
    · exact Finset.mem_image_of_mem ρ (hsub (by simp [hw]))
    · exact Finset.mem_image_of_mem ρ (hsub (by simp [hw]))

/-- **Lifting a bounded chain of `shared-strict` steps** from a well-formed source to a
    context weakening its own extended with fresh live lifetimes avoiding the bound. -/
theorem Pin.BSteps.lift_strict (hD : D.WellFormed) {Δ : TyVarCtx} {Θ T : BC.LftCtx}
    {M : BC.ExtSubtypeMode → Prop} (hM : ∀ m', M m' → m' = .sharedStrict)
    {B : Finset Lifetime} (ls : List Lifetime) (hls : ∀ f ∈ ls, f ∉ Θ.lifetimes ∧ f ∉ B)
    (hle : BC.Ctx.Le (Θ.extend ls []) T) {a b : BC.Value}
    (hwa : a.WellFormed D Δ.toBC) (h : Relation.ReflTransGen (Pin.BStep D Δ Θ M B) a b) :
    b.WellFormed D Δ.toBC ∧ Relation.ReflTransGen
      (fun x y => ∃ X, BC.ExtSubtype D Δ.toBC ⟨T, X, ∅⟩ ∅ .sharedStrict x y) a b := by
  induction h with
  | refl => exact ⟨hwa, .refl⟩
  | @tail y z _ hs ih =>
    obtain ⟨hwy, hc⟩ := ih
    obtain ⟨X, m', hm, hsub, hX⟩ := hs
    obtain rfl := hM m' hm
    have hfs : ∀ f ∈ ls, f ∉ Θ.lifetimes ∧ f ∉ X ∧ f ∉ y.allLifetimes ∧ f ∉ z.allLifetimes ∧
        f ∉ BC.ExtSubtypeMode.sharedStrict.lifetimes := by
      intro f hf
      have h₁ := (hls f hf).2
      refine ⟨(hls f hf).1, fun h => h₁ (hsub ?_), fun h => h₁ (hsub ?_), fun h => h₁ (hsub ?_),
        by simp [BC.ExtSubtypeMode.lifetimes]⟩
      · simp [h]
      · simp [h]
      · simp [h]
    have hstep := Pin.step_lift hD BC.ExtSubtypeMode.isShared_sharedStrict ls hfs hle
      (fun _ hm => by cases hm) hwy hX
    exact ⟨hX.wf_fwd hD hwy, hc.tail ⟨X, hstep⟩⟩

/-- A lifetime of an alias context is a live lifetime of the base context or an alias. -/
theorem Pin.mem_aliasLft_lifetimes {Γ : BC.LftCtx} {fs κs : List Lifetime}
    (hκ : ∀ κ ∈ κs, κ ∈ Γ.live) {x : Lifetime} (hx : x ∈ (Pin.aliasLft Γ fs κs).lifetimes) :
    x ∈ Γ.lifetimes ∨ x ∈ fs := by
  have hl := Pin.lifetimes_live _ hx
  rw [Pin.aliasLft_live hκ] at hl
  rcases Finset.mem_union.mp hl with h | h
  · exact Or.inl (Pin.live_lifetimes Γ h)
  · exact Or.inr (List.mem_toFinset.mp h)

/-- **Composition of pinned relations in `shared-strict`** over `ext(Γ)`, from a well-formed
    source. -/
theorem Pin.trans_strict (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {a b c : BC.Value} (hwa : a.WellFormed D Δ.toBC)
    (h₁ : Pin D Δ (.ext Γ) ∅ .sharedStrict a b) (h₂ : Pin D Δ (.ext Γ) ∅ .sharedStrict b c) :
    Pin D Δ (.ext Γ) ∅ .sharedStrict a c := by
  obtain ⟨fs₁₀, κs₁, hA₁, hc₁⟩ := Pin.iff.1 h₁
  obtain ⟨fs₂₀, κs₂, hA₂, hc₂⟩ := Pin.iff.1 h₂
  obtain ⟨B₁, hb₁⟩ := Pin.StepsM.bounded hc₁
  obtain ⟨B₂, hb₂⟩ := Pin.StepsM.bounded hc₂
  have hκ₁ : ∀ κ ∈ κs₁, κ ∈ Γ.live := hA₁.2.2.2
  have hκ₂ : ∀ κ ∈ κs₂, κ ∈ Γ.live := hA₂.2.2.2
  have hfresh : ∀ {fs κs : List Lifetime} {x y : BC.Value}, Pin.Aliases (.ext Γ) fs κs x y →
      ∀ f ∈ fs, f ∉ Γ.lifetimes ∧ f ∉ x.allLifetimes ∧ f ∉ y.allLifetimes := by
    intro fs κs x y hA f hf
    have := hA.2.2.1 f hf
    rw [BC.ExtLftCtx.lifetimes_ext] at this
    simp only [Finset.mem_union, not_or] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  -- Rename the aliases of the second chain away from the first chain.
  obtain ⟨ρ₂, hfix₂, hmove₂⟩ := BC.exists_swap_away fs₂₀.toFinset
    (Γ.lifetimes ∪ κs₂.toFinset ∪ b.allLifetimes ∪ c.allLifetimes)
    (B₁ ∪ fs₁₀.toFinset ∪ a.allLifetimes) (by
      intro f hf hm
      rw [List.mem_toFinset] at hf
      obtain ⟨h₁, h₂, h₃⟩ := hfresh hA₂ f hf
      simp only [Finset.mem_union, List.mem_toFinset] at hm
      rcases hm with ((hm | hm) | hm) | hm
      · exact h₁ hm
      · exact h₁ (Pin.live_lifetimes Γ (hκ₂ f hm))
      · exact h₂ hm
      · exact h₃ hm)
  have hc₂' := Pin.BSteps.rename_strict ρ₂ (fun x hx => hfix₂ x (by simp [hx]))
    (fun κ hκ => hfix₂ κ (by simp [hκ])) hb₂
  rw [BC.Value.substLifetimes_eq_self (fun x hx => hfix₂ x (by simp [hx])),
    BC.Value.substLifetimes_eq_self (fun x hx => hfix₂ x (by simp [hx]))] at hc₂'
  -- Rename the aliases of the first chain away from the renamed second chain.
  obtain ⟨ρ₁, hfix₁, hmove₁⟩ := BC.exists_swap_away fs₁₀.toFinset
    (Γ.lifetimes ∪ κs₁.toFinset ∪ a.allLifetimes ∪ b.allLifetimes ∪ (B₁ \ fs₁₀.toFinset))
    (B₂.image ρ₂ ∪ (fs₂₀.map ρ₂).toFinset ∪ c.allLifetimes) (by
      intro f hf hm
      rw [List.mem_toFinset] at hf
      obtain ⟨h₁, h₂, h₃⟩ := hfresh hA₁ f hf
      simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_sdiff] at hm
      rcases hm with (((hm | hm) | hm) | hm) | hm
      · exact h₁ hm
      · exact h₁ (Pin.live_lifetimes Γ (hκ₁ f hm))
      · exact h₂ hm
      · exact h₃ hm
      · exact hm.2 hf)
  have hc₁' := Pin.BSteps.rename_strict ρ₁ (fun x hx => hfix₁ x (by simp [hx]))
    (fun κ hκ => hfix₁ κ (by simp [hκ])) hb₁
  rw [BC.Value.substLifetimes_eq_self (fun x hx => hfix₁ x (by simp [hx])),
    BC.Value.substLifetimes_eq_self (fun x hx => hfix₁ x (by simp [hx]))] at hc₁'
  set fs₁ := fs₁₀.map ρ₁ with hfs₁
  set fs₂ := fs₂₀.map ρ₂ with hfs₂
  -- Freshness of each alias list.
  have hf₁ : ∀ f ∈ fs₁, f ∉ Γ.lifetimes ∧ f ∉ a.allLifetimes ∧ f ∉ b.allLifetimes ∧
      f ∉ B₂.image ρ₂ ∧ f ∉ fs₂ ∧ f ∉ c.allLifetimes := by
    intro f hf
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hf
    obtain ⟨hY, hX⟩ := hmove₁ z (List.mem_toFinset.mpr hz)
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_sdiff, not_or] at hY hX
    exact ⟨hX.1.1.1.1, hX.1.1.2, hX.1.2, hY.1.1, hY.1.2, hY.2⟩
  have hf₂ : ∀ f ∈ fs₂, f ∉ Γ.lifetimes ∧ f ∉ b.allLifetimes ∧ f ∉ c.allLifetimes ∧
      f ∉ B₁ ∧ f ∉ fs₁₀ ∧ f ∉ a.allLifetimes := by
    intro f hf
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hf
    obtain ⟨hY, hX⟩ := hmove₂ z (List.mem_toFinset.mpr hz)
    simp only [Finset.mem_union, List.mem_toFinset, not_or] at hY hX
    exact ⟨hX.1.1.1, hX.1.2, hX.2, hY.1.1, hY.1.2, hY.2⟩
  have hf₂B₁ : ∀ f ∈ fs₂, f ∉ B₁.image ρ₁ := by
    intro f hf hm
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hm
    by_cases hx₀ : x ∈ fs₁₀
    · exact (hf₁ (ρ₁ x) (List.mem_map_of_mem hx₀)).2.2.2.2.1 (hxe ▸ hf)
    · rw [hfix₁ x (by simp [hx, hx₀])] at hxe
      exact (hf₂ f hf).2.2.2.1 (hxe ▸ hx)
  have hlen₁ : fs₁.length = κs₁.length := by rw [hfs₁, List.length_map]; exact hA₁.1
  have hlen₂ : fs₂.length = κs₂.length := by rw [hfs₂, List.length_map]; exact hA₂.1
  have hκ : ∀ κ ∈ κs₁ ++ κs₂, κ ∈ Γ.live := by
    intro κ hκ
    rcases List.mem_append.mp hκ with h | h
    · exact hκ₁ κ h
    · exact hκ₂ κ h
  have hzip : (fs₁ ++ fs₂).zip (κs₁ ++ κs₂) = fs₁.zip κs₁ ++ fs₂.zip κs₂ :=
    List.zip_append hlen₁
  have hle₁ := Pin.aliasLft_extend_le (Γ := Γ) (fs := fs₁) (κs := κs₁) (fs' := fs₁ ++ fs₂)
    (κs' := κs₁ ++ κs₂) (ls := fs₂) hκ₁ hκ
    (fun p hp => by rw [hzip]; exact List.mem_append_left _ hp)
    (fun f hf => List.mem_append.mp hf)
  have hle₂ := Pin.aliasLft_extend_le (Γ := Γ) (fs := fs₂) (κs := κs₂) (fs' := fs₁ ++ fs₂)
    (κs' := κs₁ ++ κs₂) (ls := fs₁) hκ₂ hκ
    (fun p hp => by rw [hzip]; exact List.mem_append_right _ hp)
    (fun f hf => (List.mem_append.mp hf).symm)
  have hM : ∀ m', Pin.StepMode (.ext Γ) .sharedStrict m' → m' = .sharedStrict :=
    fun _ hm => hm.eq_sharedStrict
  obtain ⟨hwb, hl₁⟩ := Pin.BSteps.lift_strict hD hM fs₂ (fun f hf => ⟨fun hm => by
      rcases Pin.mem_aliasLft_lifetimes hκ₁ hm with h | h
      · exact (hf₂ f hf).1 h
      · exact (hf₁ f h).2.2.2.2.1 hf, hf₂B₁ f hf⟩) hle₁ hwa hc₁'
  obtain ⟨-, hl₂⟩ := Pin.BSteps.lift_strict hD hM fs₁ (fun f hf => ⟨fun hm => by
      rcases Pin.mem_aliasLft_lifetimes hκ₂ hm with h | h
      · exact (hf₁ f hf).1 h
      · exact (hf₁ f hf).2.2.2.2.1 h, (hf₁ f hf).2.2.2.1⟩) hle₂ hwb hc₂'
  refine Pin.intro (fs := fs₁ ++ fs₂) (κs := κs₁ ++ κs₂) ⟨by simp [hlen₁, hlen₂], ?_, ?_, hκ⟩
    (Pin.rtg_mono (fun x y h => by
      obtain ⟨X, hX⟩ := h
      exact ⟨X, .sharedStrict, Or.inl rfl, by rw [Pin.ext_ctx]; exact hX⟩) (hl₁.trans hl₂))
  · refine List.nodup_append.mpr ⟨hA₁.2.1.map ρ₁.injective, hA₂.2.1.map ρ₂.injective, ?_⟩
    intro x hx y hy hxy
    exact (hf₁ x hx).2.2.2.2.1 (hxy ▸ hy)
  · intro f hf
    rw [BC.ExtLftCtx.lifetimes_ext]
    simp only [Finset.mem_union, not_or]
    rcases List.mem_append.mp hf with h | h
    · exact ⟨⟨(hf₁ f h).1, (hf₁ f h).2.1⟩, (hf₁ f h).2.2.2.2.2⟩
    · exact ⟨⟨(hf₂ f h).1, (hf₂ f h).2.2.2.2.2⟩, (hf₂ f h).2.2.1⟩

end BorrowCheck.LLBCA

end
