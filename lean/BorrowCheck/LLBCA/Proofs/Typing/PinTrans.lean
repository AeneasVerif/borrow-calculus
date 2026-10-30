module

public import BorrowCheck.LLBCA.Proofs.Typing.PinRebind

/-!
# Composing pinned relations

Two pinned relations (`doc/Proofs/llbca.typ`, § Basic) in `shared-strict` over `ext(Γ)` compose:
the two alias lists are made disjoint from each other and from the lifetimes occurring in the
other chain (renaming the aliases along permutations which also rename the bounds of the
chains, `Pin.BSteps.rename_strict`), then each chain is lifted into the alias context of the
union of the two lists (`Pin.BSteps.lift_strict`, the aliases of the other list being fresh
live lifetimes for it). A pinned relation is also normalized so that its steps bind no
lifetime of a given finite set (`Pin.normalizeL`, rebinding all the offending lifetimes of a
step at once along a product of swaps), which gives its congruence under the type contexts
lifting such steps (`Pin.map_strict`). Proof-only.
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

/-! ### Products of swaps -/

/-- Lean-only: the product of the swaps of a list of pairs of lifetimes. Proof-only. -/
def Pin.swapsPerm : List (Lifetime × Lifetime) → Equiv.Perm Lifetime
  | [] => Equiv.refl _
  | p :: ps => (Pin.swapsPerm ps).trans (Equiv.swap p.1 p.2)

/-- A product of swaps of equivalent lifetimes sends every lifetime to an equivalent one. -/
theorem Pin.swapsPerm_lftEq {T : BC.LftCtx} {ps : List (Lifetime × Lifetime)}
    (h : ∀ p ∈ ps, BC.LftEq T (some p.1) (some p.2)) :
    ∀ y, BC.LftEq T (some y) (some (Pin.swapsPerm ps y)) := by
  induction ps with
  | nil =>
    intro y
    exact ⟨.refl (by simp [Pin.swapsPerm]), .refl (by simp [Pin.swapsPerm])⟩
  | cons p ps ih =>
    intro y
    have h₁ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) y
    have h₂ := Pin.lftEq_swap (h p List.mem_cons_self) (Pin.swapsPerm ps y)
    simp only [Pin.swapsPerm, Equiv.trans_apply]
    exact ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- A product of swaps sends a lifetime to itself or to a lifetime of a pair. -/
theorem Pin.swapsPerm_mem (ps : List (Lifetime × Lifetime)) (y : Lifetime) :
    Pin.swapsPerm ps y = y ∨ Pin.swapsPerm ps y ∈ ps.map Prod.fst ∨
      Pin.swapsPerm ps y ∈ ps.map Prod.snd := by
  induction ps with
  | nil => exact Or.inl (by simp [Pin.swapsPerm])
  | cons p ps ih =>
    simp only [Pin.swapsPerm, Equiv.trans_apply, List.map_cons, List.mem_cons]
    by_cases h₁ : Pin.swapsPerm ps y = p.1
    case pos =>
      rw [h₁, Equiv.swap_apply_left]
      exact Or.inr (Or.inr (Or.inl rfl))
    case neg =>
      by_cases h₂ : Pin.swapsPerm ps y = p.2
      case pos =>
        rw [h₂, Equiv.swap_apply_right]
        exact Or.inr (Or.inl (Or.inl rfl))
      case neg =>
        rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
        rcases ih with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr h))

/-- A product of swaps fixes a lifetime of no pair. -/
theorem Pin.swapsPerm_fix {ps : List (Lifetime × Lifetime)} {y : Lifetime}
    (h₁ : y ∉ ps.map Prod.fst) (h₂ : y ∉ ps.map Prod.snd) : Pin.swapsPerm ps y = y := by
  induction ps with
  | nil => simp [Pin.swapsPerm]
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h₁ h₂
    simp only [Pin.swapsPerm, Equiv.trans_apply]
    rw [ih h₁.2 h₂.2, Equiv.swap_apply_of_ne_of_ne h₁.1 h₂.1]

/-- A product of disjoint swaps sends the first lifetime of a pair to the second one. -/
theorem Pin.swapsPerm_fst {ps : List (Lifetime × Lifetime)}
    (hnd : (ps.map Prod.fst ++ ps.map Prod.snd).Nodup) {p : Lifetime × Lifetime}
    (hp : p ∈ ps) : Pin.swapsPerm ps p.1 = p.2 := by
  induction ps with
  | nil => exact absurd hp List.not_mem_nil
  | cons q ps ih =>
    simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_append,
      List.mem_cons, not_or] at hnd
    obtain ⟨hq₁, hnd'⟩ := hnd
    rw [List.nodup_append] at hnd'
    obtain ⟨hf, hsn, hdisj⟩ := hnd'
    rw [List.nodup_cons] at hsn
    have hnd₀ : (ps.map Prod.fst ++ ps.map Prod.snd).Nodup :=
      List.nodup_append.mpr ⟨hf, hsn.2, fun a ha b hb => hdisj a ha b (List.mem_cons_of_mem _ hb)⟩
    simp only [Pin.swapsPerm, Equiv.trans_apply]
    rcases List.mem_cons.mp hp with rfl | hp
    · have hfix : Pin.swapsPerm ps p.1 = p.1 :=
        Pin.swapsPerm_fix hq₁.1 hq₁.2.2
      rw [hfix, Equiv.swap_apply_left]
    · rw [ih hnd₀ hp]
      have hp₂ : p.2 ∈ ps.map Prod.snd := List.mem_map_of_mem hp
      have hp₁ : p.1 ∈ ps.map Prod.fst := List.mem_map_of_mem hp
      refine Equiv.swap_apply_of_ne_of_ne (fun h => hq₁.2.2 (h ▸ hp₂)) (fun h => ?_)
      exact hsn.1 (h ▸ hp₂)

/-- A product of disjoint swaps sends the second lifetime of a pair to the first one. -/
theorem Pin.swapsPerm_snd {ps : List (Lifetime × Lifetime)}
    (hnd : (ps.map Prod.fst ++ ps.map Prod.snd).Nodup) {p : Lifetime × Lifetime}
    (hp : p ∈ ps) : Pin.swapsPerm ps p.2 = p.1 := by
  induction ps with
  | nil => exact absurd hp List.not_mem_nil
  | cons q ps ih =>
    simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_append,
      List.mem_cons, not_or] at hnd
    obtain ⟨hq₁, hnd'⟩ := hnd
    rw [List.nodup_append] at hnd'
    obtain ⟨hf, hsn, hdisj⟩ := hnd'
    rw [List.nodup_cons] at hsn
    have hnd₀ : (ps.map Prod.fst ++ ps.map Prod.snd).Nodup :=
      List.nodup_append.mpr ⟨hf, hsn.2, fun a ha b hb => hdisj a ha b (List.mem_cons_of_mem _ hb)⟩
    simp only [Pin.swapsPerm, Equiv.trans_apply]
    rcases List.mem_cons.mp hp with rfl | hp
    · have hfix : Pin.swapsPerm ps p.2 = p.2 :=
        Pin.swapsPerm_fix (fun h => hdisj _ h _ List.mem_cons_self rfl) hsn.1
      rw [hfix, Equiv.swap_apply_right]
    · rw [ih hnd₀ hp]
      have hp₁ : p.1 ∈ ps.map Prod.fst := List.mem_map_of_mem hp
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hq₁.1 (h ▸ hp₁))
        (fun h => hdisj _ hp₁ _ List.mem_cons_self h)

/-! ### Normalizing a pinned relation away from a finite set -/

/-- A list of pairwise distinct lifetimes outside a finite set, of any length. -/
theorem Pin.exists_fresh_list : ∀ (zs : List Lifetime) (A : Finset Lifetime),
    ∃ gs : List Lifetime, gs.length = zs.length ∧ gs.Nodup ∧ ∀ g ∈ gs, g ∉ A
  | [], _ => ⟨[], rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | _ :: zs, A => by
    obtain ⟨gs, h₁, h₂, h₃⟩ := Pin.exists_fresh_list zs A
    obtain ⟨g, hg⟩ := BC.Lifetime.exists_fresh (A ∪ gs.toFinset)
    simp only [Finset.mem_union, List.mem_toFinset, not_or] at hg
    exact ⟨g :: gs, by simp [h₁], List.nodup_cons.mpr ⟨hg.2, h₂⟩,
      fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hg.1) (h₃ x)⟩

/-- Lean-only: a bound set avoiding the finite set `L` and the mode lifetime. Proof-only. -/
def Pin.QL (L : Finset Lifetime) (X : Finset Lifetime) (m' : BC.ExtSubtypeMode) : Prop :=
  (∀ x ∈ X, x ∉ L) ∧ ∀ x ∈ m'.lifetimes, x ∉ X

/-- **Normalizing a bounded `shared-strict` chain away from a finite set `L`** (the multi-swap
    variant of `Pin.normalize_aux`): every step binding lifetimes of `L` is rebound along a
    product of swaps of all of them with fresh lifetimes, each a new alias of the live lifetime
    its original is equivalent to, or left dead with a dead original. -/
theorem Pin.normalizeL_aux (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {fs₀ κs₀ : List Lifetime} (hlen₀ : fs₀.length = κs₀.length)
    (hκ₀ : ∀ κ ∈ κs₀, κ ∈ Γ.live) (L : Finset Lifetime) {S : Finset Lifetime} {c b : BC.Value}
    (h : Relation.ReflTransGen
      (Pin.BStep D Δ (Pin.aliasLft Γ fs₀ κs₀) (Pin.StepMode (.ext Γ) .sharedStrict) S) c b) :
    c.WellFormed D Δ.toBC → ∀ A : Finset Lifetime,
    ∃ (G K : List Lifetime) (E : Finset Lifetime), G.length = K.length ∧ G.Nodup ∧
      (∀ g ∈ G, g ∈ E) ∧ (∀ e ∈ E, e ∉ A ∧ e ∉ S ∧ e ∉ Γ.live ∧ e ∉ fs₀) ∧
      (∀ k ∈ K, k ∈ Γ.live) ∧
      Relation.ReflTransGen (Pin.NStep D Δ (Pin.aliasLft Γ (G ++ fs₀) (K ++ κs₀))
        (Pin.StepMode (.ext Γ) .sharedStrict) (Pin.QL L) (S ∪ E)) c b := by
  have hsh : ∀ m', Pin.StepMode (.ext Γ) .sharedStrict m' → m'.IsShared := by
    intro m' hm
    rw [hm.eq_sharedStrict]
    exact BC.ExtSubtypeMode.isShared_sharedStrict
  have hQok : ∀ X m', Pin.QL L X m' → ∀ x ∈ m'.lifetimes, x ∉ X := fun _ _ h => h.2
  have hQ0 : ∀ m', Pin.StepMode (.ext Γ) .sharedStrict m' → Pin.QL L ∅ m' :=
    fun _ _ => ⟨fun _ h => absurd h (Finset.notMem_empty _),
      fun _ _ h => absurd h (Finset.notMem_empty _)⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ A
    exact ⟨[], [], ∅, rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h List.not_mem_nil, .refl⟩
  | @head c d hcd _ ih =>
    intro hwc A
    obtain ⟨X, m', hm, hB, hstep⟩ := hcd
    have hm' := hm.eq_sharedStrict
    subst hm'
    have hwd := hstep.wf_fwd hD hwc
    have hΘ : ∀ x, x ∈ (Pin.aliasLft Γ fs₀ κs₀).lifetimes ↔ x ∈ Γ.live ∨ x ∈ fs₀ := by
      intro x
      rw [BC.LftCtx.mem_lifetimes_iff_live, Pin.aliasLft_live hκ₀, Finset.mem_union,
        List.mem_toFinset]
    have hBS : ∀ y, y ∈ X ∪ BC.ExtSubtypeMode.sharedStrict.lifetimes ∪ c.allLifetimes ∪
        d.allLifetimes → y ∈ S := fun y hy => hB hy
    have hXS : ∀ y ∈ X, y ∈ S := fun y hy => hBS y (by simp [hy])
    have hlsOf : ∀ (ls : List Lifetime) (E : Finset Lifetime),
        (∀ e ∈ E, e ∉ S ∧ e ∉ Γ.live ∧ e ∉ fs₀) → (∀ f ∈ ls, f ∈ E) →
        ∀ f ∈ ls, f ∉ (Pin.aliasLft Γ fs₀ κs₀).lifetimes ∧ f ∉ X ∧ f ∉ c.allLifetimes ∧
          f ∉ d.allLifetimes ∧ f ∉ BC.ExtSubtypeMode.sharedStrict.lifetimes := by
      intro ls E hE hlsE f hf
      have hfE := hE f (hlsE f hf)
      refine ⟨fun h => ((hΘ f).mp h).elim hfE.2.1 hfE.2.2, fun h => hfE.1 (hBS f ?_),
        fun h => hfE.1 (hBS f ?_), fun h => hfE.1 (hBS f ?_), fun h => hfE.1 (hBS f ?_)⟩
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
    have hlive' : ∀ (K : List Lifetime), (∀ k ∈ K, k ∈ Γ.live) →
        ∀ k ∈ K ++ κs₀, k ∈ Γ.live := by
      intro K hK k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact hK k hk
      · exact hκ₀ k hk
    by_cases hq : Pin.QL L X .sharedStrict
    case pos =>
      obtain ⟨G, K, E, hGK, hGnd, hGE, hE, hK, hrest⟩ := ih hwd A
      have hle := Pin.aliasLft_extend_le (fs := fs₀) (κs := κs₀) (fs' := G ++ fs₀)
        (κs' := K ++ κs₀) (ls := G) hκ₀ (hlive' K hK)
        (fun p hp => by rw [List.zip_append hGK]; exact List.mem_append_right _ hp)
        (fun f hf => (List.mem_append.mp hf).symm)
      have hs' := Pin.step_lift hD (hsh _ hm) G
        (hlsOf G E (fun e he => (hE e he).2) hGE) hle (Pin.modeOk_of (hQok X _ hq)) hwc hstep
      exact ⟨G, K, E, hGK, hGnd, hGE, hE, hK,
        .head ⟨X, _, hm, hq, hB.trans Finset.subset_union_left, hwc, hs'⟩ hrest⟩
    case neg =>
      classical
      -- the bound lifetimes of `L`, each swapped with a fresh lifetime
      obtain ⟨zs, hzs⟩ : ∃ zs, zs = (X.filter (· ∈ L)).toList := ⟨_, rfl⟩
      have hzsX : ∀ z ∈ zs, z ∈ X ∧ z ∈ L := by
        intro z hz
        rw [hzs, Finset.mem_toList, Finset.mem_filter] at hz
        exact hz
      have hXzs : ∀ z ∈ X, z ∈ L → z ∈ zs := by
        intro z hz hzL
        rw [hzs, Finset.mem_toList, Finset.mem_filter]
        exact ⟨hz, hzL⟩
      obtain ⟨gs, hgslen, hgsnd, hgsA⟩ :=
        Pin.exists_fresh_list zs (A ∪ S ∪ Γ.live ∪ fs₀.toFinset ∪ L)
      have hgs : ∀ g ∈ gs, g ∉ A ∧ g ∉ S ∧ g ∉ Γ.live ∧ g ∉ fs₀ ∧ g ∉ L := by
        intro g hg
        have := hgsA g hg
        simp only [Finset.mem_union, List.mem_toFinset, not_or] at this
        exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
      obtain ⟨ps, hps⟩ : ∃ ps, ps = zs.zip gs := ⟨_, rfl⟩
      have hpsf : ps.map Prod.fst = zs := hps ▸ List.map_fst_zip (le_of_eq hgslen.symm)
      have hpss : ps.map Prod.snd = gs := hps ▸ List.map_snd_zip (le_of_eq hgslen)
      have hpsnd : (ps.map Prod.fst ++ ps.map Prod.snd).Nodup := by
        rw [hpsf, hpss]
        refine List.nodup_append.mpr ⟨hzs ▸ Finset.nodup_toList _, hgsnd, ?_⟩
        intro a ha b hb hab
        exact (hgs b hb).2.1 (hab ▸ hXS a (hzsX a ha).1)
      obtain ⟨σ, hσdef⟩ : ∃ σ, σ = Pin.swapsPerm ps := ⟨_, rfl⟩
      -- the remaining steps
      obtain ⟨G, K, E, hGK, hGnd, hGE, hE, hK, hrest⟩ := ih hwd (A ∪ gs.toFinset)
      have hEgs : ∀ e ∈ E, e ∉ gs := fun e he h =>
        (hE e he).1 (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
      -- the live-equivalent bound lifetimes get aliases
      let live : Lifetime → Prop := fun z => ∃ κ, κ ∈ Γ.live ∧ (z = κ ∨ (z, κ) ∈ fs₀.zip κs₀)
      let κOf : Lifetime → Lifetime := fun z => if h : live z then Classical.choose h else z
      have hκOf : ∀ z, live z → κOf z ∈ Γ.live ∧ (z = κOf z ∨ (z, κOf z) ∈ fs₀.zip κs₀) := by
        intro z hz
        simp only [κOf, dif_pos hz]
        exact Classical.choose_spec hz
      obtain ⟨qs, hqs⟩ : ∃ qs, qs = ps.filter (fun p => decide (live p.1)) := ⟨_, rfl⟩
      have hqsm : ∀ p, p ∈ qs ↔ p ∈ ps ∧ live p.1 := by
        intro p
        rw [hqs, List.mem_filter, decide_eq_true_iff]
      obtain ⟨G₁, hG₁⟩ : ∃ G₁, G₁ = qs.map Prod.snd := ⟨_, rfl⟩
      obtain ⟨K₁, hK₁d⟩ : ∃ K₁, K₁ = qs.map (fun p => κOf p.1) := ⟨_, rfl⟩
      have hG₁K₁ : G₁.length = K₁.length := by simp [hG₁, hK₁d]
      have hG₁gs : ∀ g ∈ G₁, g ∈ gs := by
        intro g hg
        rw [hG₁] at hg
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
        rw [← hpss]
        exact List.mem_map_of_mem ((hqsm p).mp hp).1
      have hG₁nd : G₁.Nodup := by
        rw [hG₁, hqs]
        exact (hpss ▸ hgsnd : (ps.map Prod.snd).Nodup).sublist (List.filter_sublist.map _)
      have hK₁ : ∀ k ∈ K₁, k ∈ Γ.live := by
        intro k hk
        rw [hK₁d] at hk
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
        exact (hκOf p.1 ((hqsm p).mp hp).2).1
      have hzip₁ : G₁.zip K₁ = qs.map (fun p => (p.2, κOf p.1)) := by
        rw [hG₁, hK₁d]
        exact List.zip_map'
      have hGK' : (G₁ ++ G).length = (K₁ ++ K).length := by simp [hG₁K₁, hGK]
      have hK' : ∀ k ∈ (K₁ ++ K) ++ κs₀, k ∈ Γ.live := by
        intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · rcases List.mem_append.mp hk with hk | hk
          · exact hK₁ k hk
          · exact hK k hk
        · exact hκ₀ k hk
      have hzipT : ((G₁ ++ G) ++ fs₀).zip ((K₁ ++ K) ++ κs₀) =
          G₁.zip K₁ ++ (G.zip K ++ fs₀.zip κs₀) := by
        rw [List.append_assoc, List.append_assoc, List.zip_append hG₁K₁, List.zip_append hGK]
      obtain ⟨T, hT⟩ : ∃ T, T = Pin.aliasLft Γ ((G₁ ++ G) ++ fs₀) ((K₁ ++ K) ++ κs₀) :=
        ⟨_, rfl⟩
      have hTlive : ∀ y, y ∈ T.live ↔ y ∈ Γ.live ∨ (y ∈ G₁ ∨ y ∈ G) ∨ y ∈ fs₀ := by
        intro y
        rw [hT, Pin.aliasLft_live hK', Finset.mem_union, List.mem_toFinset, List.mem_append,
          List.mem_append]
      -- every pair is equivalent in `T`
      have hpair : ∀ p ∈ ps, BC.LftEq T (some p.1) (some p.2) := by
        intro p hp
        have hpz : p.1 ∈ zs := hpsf ▸ List.mem_map_of_mem hp
        have hpg : p.2 ∈ gs := hpss ▸ List.mem_map_of_mem hp
        have hzS : p.1 ∈ S := hXS _ (hzsX _ hpz).1
        by_cases hl : live p.1
        case pos =>
          obtain ⟨hκl, hzκ⟩ := hκOf p.1 hl
          have hgκ : BC.LftEq T (some p.2) (some (κOf p.1)) := by
            rw [hT]
            refine Pin.aliasLft_lftEq hK' ?_
            rw [hzipT, hzip₁]
            exact List.mem_append_left _ (List.mem_map_of_mem ((hqsm p).mpr ⟨hp, hl⟩))
          have hzκ' : BC.LftEq T (some p.1) (some (κOf p.1)) := by
            rcases hzκ with h | h
            · rw [← h]
              exact ⟨.refl rfl, .refl rfl⟩
            · rw [hT]
              refine Pin.aliasLft_lftEq hK' ?_
              rw [hzipT]
              exact List.mem_append_right _ (List.mem_append_right _ h)
          exact ⟨hzκ'.1.trans hgκ.2, hgκ.1.trans hzκ'.2⟩
        case neg =>
          have hzΓ : p.1 ∉ Γ.live := fun h => hl ⟨p.1, h, Or.inl rfl⟩
          have hzfs : p.1 ∉ fs₀ := by
            intro h
            obtain ⟨κ, hκm, hpk⟩ := Pin.exists_pair hlen₀ h
            exact hl ⟨κ, hκ₀ κ hκm, Or.inr hpk⟩
          have hzdead : BC.LftDead T (some p.1) := by
            refine .mem fun h => ?_
            rcases (hTlive _).mp h with h | (h | h) | h
            · exact hzΓ h
            · exact (hgs _ (hG₁gs _ h)).2.1 hzS
            · exact (hE _ (hGE _ h)).2.1 hzS
            · exact hzfs h
          have hgdead : BC.LftDead T (some p.2) := by
            refine .mem fun h => ?_
            rcases (hTlive _).mp h with h | (h | h) | h
            · exact (hgs _ hpg).2.2.1 h
            · rw [hG₁] at h
              obtain ⟨q, hq, hqe⟩ := List.mem_map.mp h
              have hqp : q = p := List.inj_on_of_nodup_map (hpss ▸ hgsnd)
                ((hqsm q).mp hq).1 hp hqe
              exact hl (hqp ▸ ((hqsm q).mp hq).2)
            · exact hEgs _ (hGE _ h) hpg
            · exact (hgs _ hpg).2.2.2.1 h
          exact ⟨.deadLe hzdead, .deadLe hgdead⟩
      have hσ : ∀ y, BC.LftEq T (some y) (some (σ y)) := hσdef ▸ Pin.swapsPerm_lftEq hpair
      -- the rebound step
      have hE' : ∀ e ∈ gs.toFinset ∪ E, e ∉ A ∧ e ∉ S ∧ e ∉ Γ.live ∧ e ∉ fs₀ := by
        intro e he
        rcases Finset.mem_union.mp he with he | he
        · obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hgs e (List.mem_toFinset.mp he)
          exact ⟨h₁, h₂, h₃, h₄⟩
        · obtain ⟨h₁, h₂⟩ := hE e he
          exact ⟨fun h => h₁ (Finset.mem_union_left _ h), h₂⟩
      have hGE' : ∀ f ∈ G₁ ++ G, f ∈ gs.toFinset ∪ E := by
        intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (hG₁gs f hf))
        · exact Finset.mem_union_right _ (hGE f hf)
      have hle' : BC.Ctx.Le ((Pin.aliasLft Γ fs₀ κs₀).extend (G₁ ++ G) []) T := hT ▸
        Pin.aliasLft_extend_le (fs := fs₀) (κs := κs₀) (fs' := (G₁ ++ G) ++ fs₀)
        (κs' := (K₁ ++ K) ++ κs₀) (ls := G₁ ++ G) hκ₀ hK'
        (fun p hp => by
          rw [List.zip_append hGK']
          exact List.mem_append_right _ hp)
        (fun f hf => (List.mem_append.mp hf).symm)
      have hσX : ∀ x ∈ X, σ x ∉ L := by
        intro x hx hxL
        rcases hσdef ▸ Pin.swapsPerm_mem ps x with h | h | h
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hpsf ▸ hXzs x hx (h ▸ hxL))
          have := Pin.swapsPerm_fst hpsnd hp
          rw [← hσdef] at this
          have hpg : p.2 ∈ gs := hpss ▸ List.mem_map_of_mem hp
          exact (hgs _ hpg).2.1 (by rw [← this, h]; exact hXS _ hx)
        · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp h
          have h₂ := Pin.swapsPerm_snd hpsnd hp
          rw [← hσdef, hpe] at h₂
          have hxg : x = p.2 := σ.injective h₂.symm
          have hpg : p.2 ∈ gs := hpss ▸ List.mem_map_of_mem hp
          exact (hgs _ hpg).2.1 (hxg ▸ hXS _ hx)
        · exact (hgs _ (hpss ▸ h)).2.2.2.2 hxL
      have hQσ : Pin.QL L (X.image σ) .sharedStrict := by
        refine ⟨fun y hy => ?_, fun _ h => by simp [BC.ExtSubtypeMode.lifetimes] at h⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact hσX x hx
      have hBσ : ∀ y ∈ X ∪ BC.ExtSubtypeMode.sharedStrict.lifetimes ∪ c.allLifetimes ∪
          d.allLifetimes, y ∈ S ∪ (gs.toFinset ∪ E) ∧ σ y ∈ S ∪ (gs.toFinset ∪ E) := by
        intro y hy
        have hyS := hBS y hy
        refine ⟨Finset.mem_union_left _ hyS, ?_⟩
        rcases hσdef ▸ Pin.swapsPerm_mem ps y with h | h | h
        · rw [h]
          exact Finset.mem_union_left _ hyS
        · exact Finset.mem_union_left _ (hXS _ (hzsX _ (hpsf ▸ h)).1)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (List.mem_toFinset.mpr (hpss ▸ h)))
      have hfirst := Pin.rebind_chain hD hsh hQok hQ0 hm (G₁ ++ G) σ
        (hlsOf (G₁ ++ G) (gs.toFinset ∪ E) (fun e he => (hE' e he).2) hGE') hle' hσ hQσ hBσ
        hwc hstep
      -- the remaining steps, lifted to `T`
      have hle'' : BC.Ctx.Le ((Pin.aliasLft Γ (G ++ fs₀) (K ++ κs₀)).extend G₁ []) T := hT ▸
        Pin.aliasLft_extend_le (fs := G ++ fs₀) (κs := K ++ κs₀) (fs' := (G₁ ++ G) ++ fs₀)
        (κs' := (K₁ ++ K) ++ κs₀) (ls := G₁) (hlive' K hK) hK'
          (fun p hp => by
            rw [hzipT]
            exact List.mem_append_right _ (by rwa [← List.zip_append hGK]))
          (fun f hf => by
            rw [List.append_assoc] at hf
            rcases List.mem_append.mp hf with h | h
            · exact Or.inr h
            · exact Or.inl h)
      have hrest' := Pin.NSteps.lift hD hsh hQok G₁ (fun f hf => by
          have hfg := hG₁gs f hf
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rw [BC.LftCtx.mem_lifetimes_iff_live, Pin.aliasLft_live (hlive' K hK),
              Finset.mem_union, List.mem_toFinset, List.mem_append] at h
            rcases h with h | h | h
            · exact (hgs f hfg).2.2.1 h
            · exact hEgs f (hGE f h) hfg
            · exact (hgs f hfg).2.2.2.1 h
          · rcases Finset.mem_union.mp h with h | h
            · exact (hgs f hfg).2.1 h
            · exact hEgs f h hfg)
        hle'' hrest
      have hrest'' := Pin.rtg_mono (fun _ _ h => Pin.NStep.mono
        (Finset.union_subset_union_right (Finset.subset_union_right (s₁ := gs.toFinset)))
        h) hrest'
      subst hT
      refine ⟨G₁ ++ G, K₁ ++ K, gs.toFinset ∪ E, hGK', ?_, hGE', hE', ?_, hfirst.trans hrest''⟩
      · refine List.nodup_append.mpr ⟨hG₁nd, hGnd, ?_⟩
        intro a ha b hb hab
        exact hEgs b (hGE b hb) (hab ▸ hG₁gs a ha)
      · intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · exact hK₁ k hk
        · exact hK k hk

/-- **Normalizing a pinned relation in `shared-strict` away from a finite set `L`**: its steps
    can be taken to bind no lifetime of `L`, with aliases outside a given set `A`. -/
theorem Pin.normalizeL (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx} {a b : BC.Value}
    (hwa : a.WellFormed D Δ.toBC) (h : Pin D Δ (.ext Γ) ∅ .sharedStrict a b)
    (L A : Finset Lifetime) :
    ∃ fs κs, Pin.Aliases (.ext Γ) fs κs a b ∧ (∀ f ∈ fs, f ∉ A) ∧
      Relation.ReflTransGen (Pin.QStep D Δ (Pin.aliasLft Γ fs κs)
        (Pin.StepMode (.ext Γ) .sharedStrict) (Pin.QL L)) a b := by
  obtain ⟨fs₀, κs₀, hA, hS, hc⟩ := Pin.rename_away h A
  obtain ⟨S₀, hS₀⟩ := Pin.StepsM.bounded hc
  have hcS := Pin.rtg_mono (fun _ _ h => Pin.BStep.mono
    (Finset.subset_union_left (s₂ := a.allLifetimes ∪ b.allLifetimes)) h) hS₀
  obtain ⟨G, K, E, hGK, hGnd, hGE, hE, hK, hn⟩ :=
    Pin.normalizeL_aux hD hA.1 hA.2.2.2 L hcS hwa A
  have hGfresh : ∀ g ∈ G, g ∉ A ∧ g ∉ Γ.lifetimes ∧ g ∉ a.allLifetimes ∧
      g ∉ b.allLifetimes ∧ g ∉ fs₀ := by
    intro g hg
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hE g (hGE g hg)
    refine ⟨h₁, fun h => h₃ ((BC.LftCtx.mem_lifetimes_iff_live _).mp h), fun h => h₂ ?_,
      fun h => h₂ ?_, h₄⟩
    · simp [h]
    · simp [h]
  refine ⟨G ++ fs₀, K ++ κs₀, ⟨by simp [hGK, hA.1], ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨hGnd, hA.2.1, ?_⟩
    intro x hx y hy hxy
    exact (hGfresh x hx).2.2.2.2 (hxy ▸ hy)
  · intro f hf
    rw [BC.ExtLftCtx.lifetimes_ext]
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨-, h₂, h₃, h₄, -⟩ := hGfresh f hf
      simp only [Finset.mem_union, not_or]
      exact ⟨⟨h₂, h₃⟩, h₄⟩
    · have := hA.2.2.1 f hf
      rwa [BC.ExtLftCtx.lifetimes_ext] at this
  · intro κ hκ
    rcases List.mem_append.mp hκ with hκ | hκ
    · exact hK κ hκ
    · exact hA.2.2.2 κ hκ
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact (hGfresh f hf).1
    · exact hS f hf
  · exact Pin.rtg_mono (fun _ _ h => by
      obtain ⟨X, m', hm, hq, -, hw, hs⟩ := h
      exact ⟨X, m', hm, hq, hw, hs⟩) hn

/-- **Congruence of a pinned relation in `shared-strict`** under a type context `F` which
    lifts the steps binding no lifetime of a finite set `L` (containing the lifetimes `F` adds):
    the relation is normalized away from `L` (`Pin.normalizeL`) and each step is lifted. -/
theorem Pin.map_strict (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (L : Finset Lifetime) (F : BC.Value → BC.Value)
    (hK : ∀ x, (F x).allLifetimes ⊆ x.allLifetimes ∪ L)
    (hF : ∀ {Θ : BC.LftCtx} {X : Finset Lifetime} {x y : BC.Value}, (∀ z ∈ X, z ∉ L) →
      x.WellFormed D Δ.toBC → BC.ExtSubtype D Δ.toBC ⟨Θ, X, ∅⟩ ∅ .sharedStrict x y →
      BC.ExtSubtype D Δ.toBC ⟨Θ, X, ∅⟩ ∅ .sharedStrict (F x) (F y))
    {a b : BC.Value} (hwa : a.WellFormed D Δ.toBC) (h : Pin D Δ (.ext Γ) ∅ .sharedStrict a b) :
    Pin D Δ (.ext Γ) ∅ .sharedStrict (F a) (F b) := by
  obtain ⟨fs, κs, hA, hfL, hc⟩ := Pin.normalizeL hD hwa h L L
  have hmap : Relation.ReflTransGen
      (Pin.Step D Δ (.ext Γ) (Pin.aliasCtx (.ext Γ) fs κs) ∅ .sharedStrict) (F a) (F b) := by
    clear h hA
    induction hc with
    | refl => exact .refl
    | tail _ hs ih =>
      obtain ⟨X, m', hm, hq, hw, hX⟩ := hs
      obtain rfl := hm.eq_sharedStrict
      exact ih.tail ⟨X, .sharedStrict, Or.inl rfl, by rw [Pin.ext_ctx]; exact hF hq.1 hw hX⟩
  refine Pin.intro ⟨hA.1, hA.2.1, fun f hf => ?_, hA.2.2.2⟩ hmap
  have h₀ := hA.2.2.1 f hf
  rw [BC.ExtLftCtx.lifetimes_ext] at h₀ ⊢
  simp only [Finset.mem_union, not_or] at h₀ ⊢
  refine ⟨⟨h₀.1.1, fun hm => ?_⟩, fun hm => ?_⟩
  · rcases Finset.mem_union.mp (hK a hm) with h' | h'
    · exact h₀.1.2 h'
    · exact hfL f hf h'
  · rcases Finset.mem_union.mp (hK b hm) with h' | h'
    · exact h₀.2 h'
    · exact hfL f hf h'

/-! ### Congruences -/

/-- A pinned relation in `shared-strict` under a box. -/
theorem Pin.box_strict (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx} {a b : BC.Value}
    (hwa : a.WellFormed D Δ.toBC) (h : Pin D Δ (.ext Γ) ∅ .sharedStrict a b) :
    Pin D Δ (.ext Γ) ∅ .sharedStrict (.box a) (.box b) :=
  Pin.map_strict hD ∅ BC.Value.box (fun x => by simp [BC.Value.allLifetimes])
    (fun _ _ hs => .box rfl rfl hs) hwa h

/-- A pinned relation in `shared-strict` on the current type of `&α^? mut (τ_p | ·)`
    (ExtSubtype-MutableBorrow with a reflexive promise). -/
theorem Pin.mutBorrow_strict (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (α : Option Lifetime) (τ_p : BC.Value) {a b : BC.Value}
    (hwa : a.WellFormed D Δ.toBC) (h : Pin D Δ (.ext Γ) ∅ .sharedStrict a b) :
    Pin D Δ (.ext Γ) ∅ .sharedStrict (.mutBorrow α τ_p a) (.mutBorrow α τ_p b) := by
  refine Pin.map_strict hD (BC.LftVar.freeLifetimes α ∪ τ_p.allLifetimes)
    (fun x => .mutBorrow α τ_p x) (fun x => ?_) (fun {Θ} {X} {_} {_} hX _ hs => ?_) hwa h
  · intro y hy
    simp only [BC.Value.allLifetimes, Finset.mem_union] at hy ⊢
    rcases hy with (hy | hy) | hy
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr hy)
    · exact Or.inl hy
  · have hnf : BC.ExtLftCtx.NotForbidden ⟨Θ, X, ∅⟩ α := by
      intro z hz hzf
      subst hz
      simp only [BC.ExtLftCtx.forbidden, Finset.union_empty] at hzf
      exact hX z hzf (Finset.mem_union_left _ (by simp [BC.LftVar.freeLifetimes,
        BC.LftVar.toFree?]))
    refine .mutBorrow rfl rfl (BC.LftLe.refl rfl) ⟨hnf, hnf⟩ ?_ ?_
    · refine .refl rfl rfl ?_
      simp only [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.seal, BC.ExtLftCtx.forbidden,
        Finset.empty_union, Finset.union_empty]
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
      exact hX z hz₂ (Finset.mem_union_right _ (BC.Value.lifetimes_subset_allLifetimes _ hz₁))
    · exact BC.ExtSubtype.shared_change_alpha (Or.inl rfl) hs _

/-- The split of `⟨Θ, X, ∅⟩` giving all of `X` to the component `k`, the others consuming it. -/
theorem Pin.split_single (Θ : BC.LftCtx) (X : Finset Lifetime) (n k : Nat) :
    (⟨Θ, X, ∅⟩ : BC.ExtLftCtx).Split
      (List.ofFn (n := n) fun i => if i.1 = k then ⟨Θ, X, ∅⟩ else ⟨Θ, ∅, X⟩) := by
  refine ⟨fun i => ?_, ?_, fun i j hij => ?_, fun i => ?_⟩
  · by_cases hik : (i : Nat) = k
    · simp [hik]
    · simp [hik]
  · intro x hx
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx
    by_cases hik : (i : Nat) = k
    · simpa [hik] using hi
    · simp [hik] at hi
  · by_cases hik : (i : Nat) = k
    · have hjk : (j : Nat) ≠ k := fun h => hij (Fin.ext (by simpa using hik.trans h.symm))
      simp [hik, hjk]
    · simp [hik]
  · by_cases hik : (i : Nat) = k
    · simp [hik]
    · simp [hik]

private theorem Pin.getElem_mid_ne {pre post : List BC.Value} {x y : BC.Value} {i : Nat}
    (hi : i < (pre ++ x :: post).length) (hne : i ≠ pre.length) :
    (pre ++ x :: post)[i] = (pre ++ y :: post)[i]'(by simpa using hi) ∧
      (pre ++ x :: post)[i] ∈ pre ++ post := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rw [List.getElem_append_left h, List.getElem_append_left h]
    exact ⟨rfl, List.mem_append_left _ (List.getElem_mem h)⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = pre.length + (j + 1) := ⟨i - pre.length - 1, by omega⟩
    have hj : j < post.length := by simp at hi; omega
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ]
    exact ⟨trivial, List.mem_append_right _ (List.getElem_mem hj)⟩

private theorem Pin.getElem_mid {pre post : List BC.Value} {x : BC.Value}
    (hi : pre.length < (pre ++ x :: post).length) : (pre ++ x :: post)[pre.length] = x := by
  rw [List.getElem_append_right (by omega)]
  simp

/-- The lifetimes of a list of types. -/
private theorem Pin.mem_foldl_of_mem {τs : List BC.Value} {τ : BC.Value} (hτ : τ ∈ τs)
    {y : Lifetime} (hy : y ∈ τ.allLifetimes) :
    y ∈ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ :=
  BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hy⟩)

/-- The components of a tuple or of a constructor type, one of them related by a step binding
    `X` and the others reflexive, in the split giving `X` to that component. -/
private theorem Pin.mid_components {Δ : TyVarCtx} {Θ : BC.LftCtx} {X : Finset Lifetime}
    {pre post : List BC.Value} {x y : BC.Value}
    (hX : ∀ z ∈ X, z ∉ (pre ++ post).foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅)
    (hs : BC.ExtSubtype D Δ.toBC ⟨Θ, X, ∅⟩ ∅ .sharedStrict x y) :
    ∀ i (hi : i < (pre ++ x :: post).length),
      BC.ExtSubtype D Δ.toBC
        ((List.ofFn (n := (pre ++ x :: post).length) fun j =>
          if j.1 = pre.length then (⟨Θ, X, ∅⟩ : BC.ExtLftCtx) else ⟨Θ, ∅, X⟩)[i]'(by
            simp only [List.length_ofFn]; exact hi))
        ∅ .sharedStrict (pre ++ x :: post)[i] ((pre ++ y :: post)[i]'(by simpa using hi)) := by
  intro i hi
  by_cases hik : i = pre.length
  · subst hik
    simp only [List.getElem_ofFn]
    rw [Pin.getElem_mid, Pin.getElem_mid (by simp)]
    exact hs
  · simp only [List.getElem_ofFn, if_neg hik]
    obtain ⟨heq, hmem⟩ := Pin.getElem_mid_ne (y := y) hi hik
    rw [← heq]
    refine .refl rfl rfl ?_
    simp only [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, Finset.empty_union]
    refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
    exact hX z hz₂ (Pin.mem_foldl_of_mem hmem (BC.Value.lifetimes_subset_allLifetimes _ hz₁))

/-- A pinned relation in `shared-strict` on one component of a tuple. -/
theorem Pin.tuple_strict (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (pre post : List BC.Value) {a b : BC.Value}
    (hwa : a.WellFormed D Δ.toBC) (h : Pin D Δ (.ext Γ) ∅ .sharedStrict a b) :
    Pin D Δ (.ext Γ) ∅ .sharedStrict (.tuple (pre ++ a :: post)) (.tuple (pre ++ b :: post)) := by
  refine Pin.map_strict hD ((pre ++ post).foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅)
    (fun x => .tuple (pre ++ x :: post)) (fun x => ?_) (fun {Θ} {X} {x} {y} hX _ hs => ?_) hwa h
  · intro z hz
    simp only [BC.Value.allLifetimes] at hz
    obtain ⟨τ, hτ, hzτ⟩ := (BC.Values.mem_foldl_allLifetimes_iff.mp hz).resolve_left
      (Finset.notMem_empty _)
    rcases List.mem_append.mp hτ with hτ | hτ
    · exact Finset.mem_union_right _ (Pin.mem_foldl_of_mem (List.mem_append_left _ hτ) hzτ)
    · rcases List.mem_cons.mp hτ with rfl | hτ
      · exact Finset.mem_union_left _ hzτ
      · exact Finset.mem_union_right _ (Pin.mem_foldl_of_mem (List.mem_append_right _ hτ) hzτ)
  · exact .tuple rfl rfl (by simp) (Pin.split_single Θ X _ pre.length) (by simp only [List.length_ofFn])
      (Pin.mid_components hX hs)

/-- A pinned relation in `shared-strict` on one field of a constructor type
    (ExtSubtype-Cons with reflexive type arguments). -/
theorem Pin.cons_strict (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (T : String) (n : Nat) (τs pre post : List BC.Value) {a b : BC.Value}
    (hwa : a.WellFormed D Δ.toBC) (h : Pin D Δ (.ext Γ) ∅ .sharedStrict a b) :
    Pin D Δ (.ext Γ) ∅ .sharedStrict (.cons T n τs (pre ++ a :: post))
      (.cons T n τs (pre ++ b :: post)) := by
  refine Pin.map_strict hD ((pre ++ post).foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∪
      τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅)
    (fun x => .cons T n τs (pre ++ x :: post)) (fun x => ?_)
    (fun {Θ} {X} {x} {y} hX _ hs => ?_) hwa h
  · intro z hz
    simp only [BC.Value.allLifetimes, Finset.mem_union] at hz
    rcases hz with hz | hz
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hz)
    · obtain ⟨τ, hτ, hzτ⟩ := (BC.Values.mem_foldl_allLifetimes_iff.mp hz).resolve_left
        (Finset.notMem_empty _)
      rcases List.mem_append.mp hτ with hτ | hτ
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Pin.mem_foldl_of_mem (List.mem_append_left _ hτ) hzτ))
      · rcases List.mem_cons.mp hτ with rfl | hτ
        · exact Finset.mem_union_left _ hzτ
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Pin.mem_foldl_of_mem (List.mem_append_right _ hτ) hzτ))
  · exact .cons rfl rfl rfl (fun _ _ => BC.Compat.refl rfl) (by simp)
      (Pin.split_single Θ X _ pre.length) (by simp only [List.length_ofFn])
      (Pin.mid_components (fun z hz h => hX z hz (Finset.mem_union_left _ h)) hs)

end BorrowCheck.LLBCA

end
