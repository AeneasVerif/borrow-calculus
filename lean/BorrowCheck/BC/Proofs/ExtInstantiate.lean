/-
  BorrowCheck.BC.Proofs.ExtInstantiate — extended subtyping and extended forgettability along an
  instantiation: a lifetime morphism `f` (possibly collapsing lifetimes) between extended
  lifetime contexts, which sends the bindable lifetimes to bindable ones and reflects the
  forbidden lifetimes (`ExtLftCtx.InstOk`). Proof-only.

  The extended counterpart of the collapse of `ExtCollapse` (`ExtLftCtx.CollapseOk`, contexts
  which bind no lifetime): the bindable lifetimes are mapped injectively to bindable lifetimes of
  the target, which are below no other lifetime there, so that killing a lifetime in the target
  kills the image of a bindable lifetime only when the source kills it.
-/
module

public import BorrowCheck.BC.Proofs.ExtCollapse

@[expose] public section

namespace BorrowCheck.BC

open Classical

/-! ### Lifetimes below nothing else -/

/-- `s` is the shorter lifetime of no stored constraint but reflexive ones. -/
def LftCtx.OnlyBelowSelf (Ξ : LftCtx) (s : Lifetime) : Prop :=
  ∀ c ∈ Ξ.constraints, c.shorter = s → c.longer = s

/-- A live lifetime which is the shorter lifetime of no stored constraint but reflexive ones is
    below no other optional lifetime. -/
theorem LftCtx.OnlyBelowSelf.le_eq {Ξ : LftCtx} {s : Lifetime} (h : Ξ.OnlyBelowSelf s)
    (hs : LftLive Ξ s) : ∀ {a b : Option Lifetime}, LftLe Ξ a b → a = some s → b = some s := by
  intro a b hle
  induction hle with
  | refl he => intro ha; rw [← he, ha]
  | @assum α β hk =>
      intro ha
      simp only [Option.some.injEq] at ha ⊢
      exact h _ hk ha
  | trans _ _ ih₁ ih₂ => intro ha; exact ih₂ (ih₁ ha)
  | deadLe hd =>
      intro ha
      subst ha
      cases hd with
      | mem hn => exact absurd hs hn

/-! ### Instantiation data between extended contexts -/

/-- An instantiation `f` from `Γ` to `Γ'`: a morphism of the lifetime contexts; the bindable
    lifetimes of `Γ` map injectively (with the other forbidden lifetimes) to bindable lifetimes
    of `Γ'`, live there and below no other lifetime; a lifetime mapped to a consumed lifetime of
    `Γ'` is consumed in `Γ`, and one mapped to a bindable lifetime of `Γ'` is forbidden in `Γ`.
    Proof-only. -/
structure ExtLftCtx.InstOk (f : Lifetime → Lifetime) (Γ Γ' : ExtLftCtx) : Prop where
  morph : LftMorph (Option.map f) Γ.ctx Γ'.ctx
  exists_map : ∀ x ∈ Γ.exists, f x ∈ Γ'.exists
  consumed_refl : ∀ x, f x ∈ Γ'.consumed → x ∈ Γ.consumed
  exists_refl : ∀ x, f x ∈ Γ'.exists → x ∈ Γ.forbidden
  inj : Set.InjOn f Γ.forbidden
  live : Γ'.exists ⊆ Γ'.ctx.live
  onlyBelow : ∀ x ∈ Γ.exists, Γ'.ctx.OnlyBelowSelf (f x)

namespace ExtLftCtx.InstOk

variable {f : Lifetime → Lifetime} {Γ Γ' : ExtLftCtx}

/-- A lifetime forbidden in the target comes from a forbidden lifetime of the source. -/
theorem forbidden_refl (h : InstOk f Γ Γ') {x : Lifetime} (hx : f x ∈ Γ'.forbidden) :
    x ∈ Γ.forbidden := by
  rcases Finset.mem_union.mp hx with hx | hx
  · exact h.exists_refl x hx
  · exact Finset.mem_union_right _ (h.consumed_refl x hx)

theorem notForbidden (h : InstOk f Γ Γ') {α : Option Lifetime} (hα : Γ.NotForbidden α) :
    Γ'.NotForbidden (α.map f) := by
  intro a ha hm
  rcases α with _ | x
  · cases ha
  · simp only [Option.map_some, Option.some.injEq] at ha
    subst ha
    exact hα x rfl (h.forbidden_refl hm)

theorem noForbidden (h : InstOk f Γ Γ') {τ : Value} (hτ : Γ.NoForbidden τ) :
    Γ'.NoForbidden (τ.substLifetimes f) := by
  unfold ExtLftCtx.NoForbidden at hτ ⊢
  rw [Value.lifetimes_substLifetimes]
  apply Finset.eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy₁
  exact Finset.notMem_empty x (hτ ▸ Finset.mem_inter.mpr ⟨hx, h.forbidden_refl hy₂⟩)

theorem sealed (h : InstOk f Γ Γ') : InstOk f Γ.seal Γ'.seal where
  morph := h.morph
  exists_map := fun x hx => absurd hx (Finset.notMem_empty x)
  consumed_refl := fun x hx => h.forbidden_refl hx
  exists_refl := fun x hx => absurd hx (Finset.notMem_empty _)
  inj := by
    simpa only [ExtLftCtx.forbidden_seal] using h.inj
  live := Finset.empty_subset _
  onlyBelow := fun x hx => absurd hx (Finset.notMem_empty x)

theorem restrict (h : InstOk f Γ Γ') (α : Option Lifetime) :
    InstOk f (Γ.restrict α) (Γ'.restrict (α.map f)) where
  morph := h.morph
  exists_map := by
    intro x hx
    simp only [ExtLftCtx.restrict, Finset.mem_filter] at hx ⊢
    exact ⟨h.exists_map x hx.1, by simpa using h.morph.lftLe hx.2⟩
  consumed_refl := by
    intro x hx
    simp only [ExtLftCtx.restrict, Finset.mem_union, Finset.mem_filter] at hx ⊢
    rcases hx with hx | ⟨hxE, hle⟩
    · exact Or.inl (h.consumed_refl x hx)
    · rcases Finset.mem_union.mp (h.exists_refl x hxE) with hx' | hx'
      · exact Or.inr ⟨hx', fun hle' => hle (by simpa using h.morph.lftLe hle')⟩
      · exact Or.inl hx'
  exists_refl := by
    intro x hx
    rw [ExtLftCtx.forbidden_restrict]
    simp only [ExtLftCtx.restrict, Finset.mem_filter] at hx
    exact h.exists_refl x hx.1
  inj := by
    rw [ExtLftCtx.forbidden_restrict]
    exact h.inj
  live := fun x hx => h.live (Finset.mem_filter.mp hx).1
  onlyBelow := fun x hx => h.onlyBelow x (Finset.mem_filter.mp hx).1

theorem withExists_diff (h : InstOk f Γ Γ') {γs : Finset Lifetime} (hγ : γs ⊆ Γ.exists) :
    InstOk f (Γ.withExists (Γ.exists \ γs)) (Γ'.withExists (Γ'.exists \ γs.image f)) where
  morph := h.morph
  exists_map := by
    intro x hx
    simp only [ExtLftCtx.withExists, Finset.mem_sdiff, Finset.mem_image] at hx ⊢
    refine ⟨h.exists_map x hx.1, fun ⟨y, hy, he⟩ => hx.2 ?_⟩
    have : y = x := h.inj (Finset.mem_union_left _ (hγ hy)) (Finset.mem_union_left _ hx.1) he
    exact this ▸ hy
  consumed_refl := fun x hx => h.consumed_refl x hx
  exists_refl := by
    intro x hx
    simp only [ExtLftCtx.withExists, Finset.mem_sdiff, Finset.mem_image] at hx
    simp only [ExtLftCtx.forbidden, ExtLftCtx.withExists, Finset.mem_union, Finset.mem_sdiff]
    rcases Finset.mem_union.mp (h.exists_refl x hx.1) with hx' | hx'
    · exact Or.inl ⟨hx', fun hm => hx.2 ⟨x, hm, rfl⟩⟩
    · exact Or.inr hx'
  inj := by
    refine h.inj.mono fun x hx => ?_
    simp only [ExtLftCtx.forbidden, ExtLftCtx.withExists, Finset.coe_union, Set.mem_union,
      Finset.mem_coe, Finset.mem_sdiff] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl hx.1
    · exact Or.inr hx
  live := fun x hx => h.live (Finset.mem_sdiff.mp hx).1
  onlyBelow := fun x hx => h.onlyBelow x (Finset.mem_sdiff.mp hx).1

theorem kill (h : InstOk f Γ Γ') (α : Option Lifetime) :
    InstOk f (Γ.kill α) (Γ'.kill (α.map f)) where
  morph := h.morph.kill α
  exists_map := by
    intro x hx
    simp only [ExtLftCtx.kill, Finset.mem_inter] at hx ⊢
    refine ⟨h.exists_map x hx.1, ?_⟩
    rcases α with _ | a
    · exact h.live (h.exists_map x hx.1)
    · have hlive := h.live (h.exists_map x hx.1)
      simp only [Option.map_some, LftCtx.kill, LftCtx.killSet, Finset.mem_filter,
        Finset.mem_singleton, exists_eq_left] at hx ⊢
      refine ⟨hlive, fun hle => hx.2.2 ?_⟩
      have he := (h.onlyBelow x hx.1).le_eq hlive hle rfl
      simp only [Option.some.injEq] at he
      have hafx : f a ∈ Γ'.exists := he ▸ h.exists_map x hx.1
      have ha : a = x := h.inj (h.exists_refl a hafx) (Finset.mem_union_left _ hx.1) he
      exact ha ▸ .refl rfl
  consumed_refl := fun x hx => h.consumed_refl x hx
  exists_refl := by
    intro x hx
    simp only [ExtLftCtx.kill, Finset.mem_inter] at hx
    simp only [ExtLftCtx.forbidden, ExtLftCtx.kill, Finset.mem_union, Finset.mem_inter]
    rcases Finset.mem_union.mp (h.exists_refl x hx.1) with hx' | hx'
    · refine Or.inl ⟨hx', ?_⟩
      by_contra hd
      have hdead := (h.morph.kill α).dead x hd
      simp only [Option.map_some] at hdead
      cases hdead with
      | mem hn => exact hn hx.2
    · exact Or.inr hx'
  inj := h.inj.mono (ExtLftCtx.forbidden_kill_subset Γ α)
  live := fun x hx => (Finset.mem_inter.mp hx).2
  onlyBelow := by
    intro x hx c hc hs
    have hx' := (Finset.mem_inter.mp hx).1
    rcases α with _ | a
    · exact h.onlyBelow x hx' c hc hs
    · exact h.onlyBelow x hx' c (Finset.mem_filter.mp hc).1 hs

end ExtLftCtx.InstOk

end BorrowCheck.BC

end
