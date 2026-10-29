/-
  BorrowCheck.BC.Proofs.ExtMonoGen — one-way weakening of extended subtyping in contexts
  which may bind lifetimes.

  `ExtSubtype.mono_all` (`ExtModeChange.lean`) weakens the lifetime context of extended
  subtyping when neither context binds nor consumes a lifetime. Here the contexts may bind
  lifetimes: `ExtLftCtx.MonoLeX Γ Γ'` (the context of `Γ'` weakens that of `Γ`, `Γ'` may bind
  more lifetimes, consumes and forbids fewer) together with, in the regular mode, the cone
  condition `ExtLftCtx.Cone Γ Γ'` (the stronger context gives the bindable lifetimes of `Γ` no
  new upper bound, in particular kills none of them). The cone is not needed in the shared
  modes, whose rules never kill nor extend a context binding lifetimes. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtEquivTypes

@[expose] public section

namespace BorrowCheck.BC

/-! ### The relations -/

/-- `Γ'` weakens `Γ` as an extended context: its lifetime context weakens that of `Γ`, it may
    bind more lifetimes, it consumes and forbids at most the lifetimes `Γ` does, and it
    consumes none of the bindable lifetimes of `Γ`. Proof-only. -/
def ExtLftCtx.MonoLeX (Γ Γ' : ExtLftCtx) : Prop :=
  Ctx.Le Γ.ctx Γ'.ctx ∧ Γ.exists ⊆ Γ'.exists ∧ Γ'.consumed ⊆ Γ.consumed ∧
    Γ'.forbidden ⊆ Γ.forbidden ∧ ∀ x ∈ Γ.exists, x ∉ Γ'.consumed

/-- The cone condition: the context of `Γ'` gives the bindable lifetimes of `Γ` no upper
    bound that the context of `Γ` does not give (with `δ = ∅`: it kills none of them).
    Proof-only. -/
def ExtLftCtx.Cone (Γ Γ' : ExtLftCtx) : Prop :=
  ∀ γ ∈ Γ.exists, ∀ δ, LftLe Γ'.ctx (some γ) δ → LftLe Γ.ctx (some γ) δ

/-- A weakening keeps no lifetime live that the weaker context does not. -/
theorem Ctx.Le.live_of {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ') {x : Lifetime}
    (hx : x ∈ Γ'.live) : x ∈ Γ.live := by
  by_contra hn
  cases h.2 x hn with
  | mem hm => exact hm hx

/-- The context targets of a split of `Γ` transported to `Γ'`: each component keeps its
    bindable lifetimes, and consumes the remaining bindable lifetimes of `Γ'`. Proof-only. -/
def ExtLftCtx.splitTarget (Γ' : ExtLftCtx) (Γs : List ExtLftCtx) : List ExtLftCtx :=
  Γs.map (fun Γk => ⟨Γ'.ctx, Γk.exists, Γ'.consumed ∪ (Γ'.exists \ Γk.exists)⟩)

@[simp] theorem ExtLftCtx.splitTarget_length (Γ' : ExtLftCtx) (Γs : List ExtLftCtx) :
    (Γ'.splitTarget Γs).length = Γs.length := by
  simp [ExtLftCtx.splitTarget]

theorem ExtLftCtx.splitTarget_getElem (Γ' : ExtLftCtx) (Γs : List ExtLftCtx) (k : Nat)
    (hk : k < (Γ'.splitTarget Γs).length) :
    (Γ'.splitTarget Γs)[k] =
      ⟨Γ'.ctx, (Γs[k]'(by simpa using hk)).exists,
        Γ'.consumed ∪ (Γ'.exists \ (Γs[k]'(by simpa using hk)).exists)⟩ := by
  simp [ExtLftCtx.splitTarget]

@[simp] theorem ExtLftCtx.splitTarget_getElem_ctx (Γ' : ExtLftCtx) (Γs : List ExtLftCtx)
    (k : Nat) (hk : k < (Γ'.splitTarget Γs).length) :
    ((Γ'.splitTarget Γs)[k]).ctx = Γ'.ctx := by
  simp [ExtLftCtx.splitTarget]

namespace ExtLftCtx.Cone

variable {Γ Γ' : ExtLftCtx}

theorem of_exists_empty (h : Γ.exists = ∅) : Γ.Cone Γ' := by
  intro γ hγ
  rw [h] at hγ
  exact absurd hγ (Finset.notMem_empty γ)

theorem sealed : Γ.seal.Cone Γ'.seal := of_exists_empty rfl

/-- A bindable lifetime live in `Γ` stays live in `Γ'` (the cone at `δ = ∅`). -/
theorem live (hc : Γ.Cone Γ') {γ : Lifetime} (hγ : γ ∈ Γ.exists) (hl : γ ∈ Γ.ctx.live) :
    γ ∈ Γ'.ctx.live := by
  by_contra hn
  have hle := hc γ hγ none (.deadLe (.mem hn))
  exact LftLiveNonempty.not_le_none (Γ := Γ.ctx) (a := some γ) hl hle

theorem mono_exists {X : Finset Lifetime} (hc : Γ.Cone Γ') (hX : X ⊆ Γ.exists)
    {Γ₁ Γ₁' : ExtLftCtx} (h₁ : Γ₁.ctx = Γ.ctx) (h₁' : Γ₁'.ctx = Γ'.ctx)
    (hex : Γ₁.exists = X) : Γ₁.Cone Γ₁' := by
  intro γ hγ δ hle
  rw [hex] at hγ
  rw [h₁'] at hle
  rw [h₁]
  exact hc γ (hX hγ) δ hle

theorem restrict (hc : Γ.Cone Γ') (α : Option Lifetime) :
    (Γ.restrict α).Cone (Γ'.restrict α) :=
  hc.mono_exists (X := (Γ.restrict α).exists)
    (by intro x hx; simp only [ExtLftCtx.restrict, Finset.mem_filter] at hx; exact hx.1)
    rfl rfl rfl

theorem withExists_diff (hc : Γ.Cone Γ') (s : Finset Lifetime) :
    (Γ.withExists (Γ.exists \ s)).Cone (Γ'.withExists (Γ'.exists \ s)) :=
  hc.mono_exists Finset.sdiff_subset rfl rfl rfl

/-- The cone is kept by killing a lifetime. -/
theorem kill_live (hc : Γ.Cone Γ') (α : Option Lifetime) {γ : Lifetime}
    (hγ : γ ∈ Γ.exists) (hl : γ ∈ (Γ.ctx.kill α).live) : γ ∈ (Γ'.ctx.kill α).live := by
  rcases α with _ | a
  · exact hc.live hγ hl
  · have hl' : LftLive Γ.ctx γ ∧ ¬ LftLe Γ.ctx (some γ) (some a) := LftLive.kill_some_iff.mp hl
    exact LftLive.kill_some_iff.mpr ⟨hc.live hγ hl'.1, fun hle => hl'.2 (hc γ hγ _ hle)⟩

theorem kill (hc : Γ.Cone Γ') (α : Option Lifetime) : (Γ.kill α).Cone (Γ'.kill α) := by
  intro γ hγ δ hle
  simp only [ExtLftCtx.kill, Finset.mem_inter] at hγ hle ⊢
  rcases α with _ | a
  · exact hc γ hγ.1 δ hle
  · have hl' := hc.kill_live (some a) hγ.1 hγ.2
    have hle' : LftLe Γ'.ctx (some γ) δ := LftLe.killSet_live_inv (Alpha := {a}) hle hl'
    exact (hc γ hγ.1 δ hle').kill_mono (some a)

end ExtLftCtx.Cone

/-! ### Extending a context by constraints `α^? ≤ γ_l` towards bindable lifetimes -/

/-- An ordering of `Γ₀` holds after adding fresh-free constraints (`extendPre` with no new
    lifetime). -/
theorem LftLe.to_extendPre_nil {Γ₀ : LftCtx} (C : List LftOptConstraint)
    {a b : Option Lifetime} (h : LftLe Γ₀ a b) : LftLe (Γ₀.extendPre [] C) a b := by
  refine (Ctx.Le.of_subset (Γ := Γ₀) (Γ' := Γ₀.extendPre [] C) ?_ ?_).lftLe h
  · intro c hc
    simp only [LftCtx.extendPre, Finset.mem_union]
    exact Or.inl hc
  · intro x hx
    refine .mem fun hm => hx ?_
    rcases LftCtx.mem_extendPre_live.mp hm with hm | hm
    · exact hm
    · exact absurd hm List.not_mem_nil

/-- **Path decomposition for the cone.** Adding the constraints `α^? ≤ γ_l` towards lifetimes
    of a set `E` on which the cone holds keeps the cone on `E`. -/
theorem LftLe.cone_extendPre {Γ₀ Γ₀' : LftCtx} {E : Finset Lifetime} {α : Option Lifetime}
    {γs : List Lifetime} (hle : Ctx.Le Γ₀ Γ₀') (hγs : ∀ γ ∈ γs, γ ∈ E)
    (hcone : ∀ γ ∈ E, ∀ δ, LftLe Γ₀' (some γ) δ → LftLe Γ₀ (some γ) δ)
    {x : Lifetime} (hx : x ∈ E) {b : Option Lifetime}
    (h : LftLe (Γ₀'.extendPre [] (LftOptConstraint.leEach α γs)) (some x) b) :
    LftLe (Γ₀.extendPre [] (LftOptConstraint.leEach α γs)) (some x) b := by
  suffices H : ∀ a b, LftLe (Γ₀'.extendPre [] (LftOptConstraint.leEach α γs)) a b →
      (∀ δ, LftLe Γ₀' a δ →
        LftLe (Γ₀.extendPre [] (LftOptConstraint.leEach α γs)) (some x) δ) →
      ∀ δ, LftLe Γ₀' b δ →
        LftLe (Γ₀.extendPre [] (LftOptConstraint.leEach α γs)) (some x) δ from
    H _ _ h (fun δ hδ => (hcone x hx δ hδ).to_extendPre_nil _) b (.refl rfl)
  intro a b hab
  induction hab with
  | refl heq =>
      intro hyp
      rw [← heq]
      exact hyp
  | @assum u v hc =>
      intro hyp δ hvδ
      rcases LftCtx.mem_extendPre_constraints hc with hc₀ | ⟨⟨c, hcC, hcs, hcl⟩, hul, hvl⟩
      · exact hyp δ (.trans (.assum hc₀) hvδ)
      · have hcC' := hcC
        simp only [LftOptConstraint.leEach, List.mem_map] at hcC'
        obtain ⟨γ, hγ, rfl⟩ := hcC'
        have hv : v = γ := (Option.some.inj hcl).symm
        subst hv
        have hul₀ : u ∈ Γ₀.live := by
          rcases LftCtx.mem_extendPre_live.mp hul with hm | hm
          · exact hle.live_of hm
          · exact absurd hm List.not_mem_nil
        have hvl₀ : v ∈ Γ₀.live := by
          rcases LftCtx.mem_extendPre_live.mp hvl with hm | hm
          · exact hle.live_of hm
          · exact absurd hm List.not_mem_nil
        have h₁ : LftLe (Γ₀.extendPre [] (LftOptConstraint.leEach α γs)) (some x) (some u) :=
          hyp (some u) (.refl rfl)
        have h₂ : LftLe (Γ₀.extendPre [] (LftOptConstraint.leEach α γs)) (some u) (some v) :=
          .assum (LftCtx.mem_extendPre_constraints_of hcC hcs rfl
            (LftCtx.mem_extendPre_live.mpr (Or.inl hul₀))
            (LftCtx.mem_extendPre_live.mpr (Or.inl hvl₀)))
        exact .trans h₁ (.trans h₂ ((hcone v (hγs v hγ) δ hvδ).to_extendPre_nil _))
  | trans _ _ ih₁ ih₂ =>
      intro hyp
      exact ih₂ (ih₁ hyp)
  | deadLe hd =>
      intro hyp δ _
      apply hyp δ
      refine .deadLe ?_
      cases hd with
      | mem hn =>
          exact .mem fun hm => hn (LftCtx.mem_extendPre_live.mpr (Or.inl hm))
      | empty => exact .empty

/-- A lifetime of the cone set live after the extension in `Γ₀` stays live after it in
    `Γ₀'`. -/
theorem LftCtx.cone_extend_live {Γ₀ Γ₀' : LftCtx} {E : Finset Lifetime} {α : Option Lifetime}
    {γs : List Lifetime} (hle : Ctx.Le Γ₀ Γ₀') (hγs : ∀ γ ∈ γs, γ ∈ E)
    (hcone : ∀ γ ∈ E, ∀ δ, LftLe Γ₀' (some γ) δ → LftLe Γ₀ (some γ) δ)
    {x : Lifetime} (hx : x ∈ E)
    (hl : x ∈ (Γ₀.extend [] (LftOptConstraint.leEach α γs)).live) :
    x ∈ (Γ₀'.extend [] (LftOptConstraint.leEach α γs)).live := by
  have hliveE : ∀ γ ∈ E, γ ∈ Γ₀.live → γ ∈ Γ₀'.live := by
    intro γ hγ hl₀
    by_contra hn
    exact LftLiveNonempty.not_le_none (Γ := Γ₀) (a := some γ) hl₀
      (hcone γ hγ none (.deadLe (.mem hn)))
  rw [LftCtx.extend_eq_killSet] at hl ⊢
  simp only [LftCtx.killSet, Finset.mem_filter] at hl ⊢
  obtain ⟨hlP, hnk⟩ := hl
  have hx₀ : x ∈ Γ₀.live := by
    rcases LftCtx.mem_extendPre_live.mp hlP with hm | hm
    · exact hm
    · exact absurd hm List.not_mem_nil
  refine ⟨LftCtx.mem_extendPre_live.mpr (Or.inl (hliveE x hx hx₀)), ?_⟩
  rintro ⟨k, hk, hxk⟩
  apply hnk
  refine ⟨k, ?_, LftLe.cone_extendPre hle hγs hcone hx hxk⟩
  obtain ⟨hkl, c, hcC, hcs, hcd⟩ := LftCtx.mem_extendKilled.mp hk
  refine LftCtx.mem_extendKilled.mpr ⟨?_, c, hcC, hcs, ?_⟩
  · rcases LftCtx.mem_extendPre_live.mp hkl with hm | hm
    · exact LftCtx.mem_extendPre_live.mpr (Or.inl (hle.live_of hm))
    · exact absurd hm List.not_mem_nil
  · have hcC' := hcC
    simp only [LftOptConstraint.leEach, List.mem_map] at hcC'
    obtain ⟨γ, hγ, rfl⟩ := hcC'
    refine .mem fun hm => ?_
    cases hcd with
    | mem hn =>
        rcases LftCtx.mem_extendPre_live.mp hm with hm | hm
        · exact hn (LftCtx.mem_extendPre_live.mpr (Or.inl (hliveE γ (hγs γ hγ) hm)))
        · exact absurd hm List.not_mem_nil

/-- The cone after the extension. -/
theorem LftLe.cone_extend {Γ₀ Γ₀' : LftCtx} {E : Finset Lifetime} {α : Option Lifetime}
    {γs : List Lifetime} (hle : Ctx.Le Γ₀ Γ₀') (hγs : ∀ γ ∈ γs, γ ∈ E)
    (hcone : ∀ γ ∈ E, ∀ δ, LftLe Γ₀' (some γ) δ → LftLe Γ₀ (some γ) δ)
    {x : Lifetime} (hx : x ∈ E)
    (hl : x ∈ (Γ₀.extend [] (LftOptConstraint.leEach α γs)).live) {δ : Option Lifetime}
    (h : LftLe (Γ₀'.extend [] (LftOptConstraint.leEach α γs)) (some x) δ) :
    LftLe (Γ₀.extend [] (LftOptConstraint.leEach α γs)) (some x) δ := by
  have hl' := LftCtx.cone_extend_live hle hγs hcone hx hl
  rw [LftCtx.extend_eq_killSet] at h hl' ⊢
  exact (LftLe.cone_extendPre hle hγs hcone hx (LftLe.killSet_live_inv h hl')).killSet_mono _

namespace ExtLftCtx.MonoLeX

variable {Γ Γ' : ExtLftCtx}

theorem notForbidden (h : Γ.MonoLeX Γ') {α : Option Lifetime} (hα : Γ.NotForbidden α) :
    Γ'.NotForbidden α :=
  hα.mono h.2.2.2.1

theorem noForbidden (h : Γ.MonoLeX Γ') {τ : Value} (hτ : Γ.NoForbidden τ) :
    Γ'.NoForbidden τ := by
  unfold ExtLftCtx.NoForbidden at hτ ⊢
  apply Finset.subset_empty.mp
  intro x hx
  rw [← hτ]
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨h₁, h.2.2.2.1 h₂⟩

theorem sealed (h : Γ.MonoLeX Γ') : Γ.seal.MonoLeX Γ'.seal := by
  refine ⟨h.1, Finset.empty_subset _, h.2.2.2.1, ?_, ?_⟩
  · rw [ExtLftCtx.forbidden_seal, ExtLftCtx.forbidden_seal]
    exact h.2.2.2.1
  · intro x hx
    exact absurd hx (Finset.notMem_empty x)

theorem restrict (h : Γ.MonoLeX Γ') (α : Option Lifetime) :
    (Γ.restrict α).MonoLeX (Γ'.restrict α) := by
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [ExtLftCtx.restrict, Finset.mem_filter] at hx ⊢
    exact ⟨h.2.1 hx.1, h.1.lftLe hx.2⟩
  · intro x hx
    simp only [ExtLftCtx.restrict, Finset.mem_union, Finset.mem_filter] at hx ⊢
    rcases hx with hx | ⟨hx, hnle⟩
    · exact Or.inl (h.2.2.1 hx)
    · have hf : x ∈ Γ.forbidden :=
        h.2.2.2.1 (Finset.mem_union_left _ hx)
      rcases Finset.mem_union.mp hf with hf | hf
      · exact Or.inr ⟨hf, fun hle => hnle (h.1.lftLe hle)⟩
      · exact Or.inl hf
  · rw [ExtLftCtx.forbidden_restrict, ExtLftCtx.forbidden_restrict]
    exact h.2.2.2.1
  · intro x hx hc
    simp only [ExtLftCtx.restrict, Finset.mem_union, Finset.mem_filter] at hx hc
    rcases hc with hc | ⟨-, hnle⟩
    · exact h.2.2.2.2 x hx.1 hc
    · exact hnle (h.1.lftLe hx.2)

theorem withExists_diff (h : Γ.MonoLeX Γ') (s : Finset Lifetime) :
    (Γ.withExists (Γ.exists \ s)).MonoLeX (Γ'.withExists (Γ'.exists \ s)) := by
  refine ⟨h.1, Finset.sdiff_subset_sdiff h.2.1 subset_rfl, h.2.2.1, ?_, ?_⟩
  · intro x hx
    simp only [ExtLftCtx.forbidden, ExtLftCtx.withExists, Finset.mem_union, Finset.mem_sdiff]
      at hx ⊢
    rcases hx with ⟨hx, hs⟩ | hx
    · rcases Finset.mem_union.mp (h.2.2.2.1 (Finset.mem_union_left _ hx)) with hf | hf
      · exact Or.inl ⟨hf, hs⟩
      · exact Or.inr hf
    · exact Or.inr (h.2.2.1 hx)
  · intro x hx
    exact h.2.2.2.2 x (Finset.mem_sdiff.mp hx).1

theorem kill (h : Γ.MonoLeX Γ') (hc : Γ.Cone Γ') (α : Option Lifetime) :
    (Γ.kill α).MonoLeX (Γ'.kill α) := by
  refine ⟨h.1.kill α, ?_, h.2.2.1, ?_, ?_⟩
  · intro x hx
    simp only [ExtLftCtx.kill, Finset.mem_inter] at hx ⊢
    exact ⟨h.2.1 hx.1, hc.kill_live α hx.1 hx.2⟩
  · intro x hx
    simp only [ExtLftCtx.forbidden, ExtLftCtx.kill, Finset.mem_union, Finset.mem_inter]
      at hx ⊢
    rcases hx with ⟨hx, hl⟩ | hx
    · rcases Finset.mem_union.mp (h.2.2.2.1 (Finset.mem_union_left _ hx)) with hf | hf
      · exact Or.inl ⟨hf, (h.1.kill α).live_of hl⟩
      · exact Or.inr hf
    · exact Or.inr (h.2.2.1 hx)
  · intro x hx
    simp only [ExtLftCtx.kill, Finset.mem_inter] at hx
    exact h.2.2.2.2 x hx.1

/-- Extending the context by the constraints of ExtForgettable-Cons-Exists. -/
theorem extendC_diff (h : Γ.MonoLeX Γ') (hc : Γ.Cone Γ') {α : Option Lifetime}
    {γs : List Lifetime} (hγs : γs.toFinset ⊆ Γ.exists) :
    ((Γ.withExists (Γ.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach α γs)).MonoLeX
      ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach α γs)) ∧
    ((Γ.withExists (Γ.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach α γs)).Cone
      ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach α γs)) := by
  have hγ : ∀ γ ∈ γs, γ ∈ Γ.exists := fun γ hγ' => hγs (List.mem_toFinset.mpr hγ')
  have hle : Ctx.Le (Γ.ctx.extend [] (LftOptConstraint.leEach α γs))
      (Γ'.ctx.extend [] (LftOptConstraint.leEach α γs)) :=
    Ctx.Le.extend h.1 (fun _ hβ => absurd hβ List.not_mem_nil) _
  refine ⟨⟨hle, ?_, h.2.2.1, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists, Finset.mem_inter,
      Finset.mem_sdiff] at hx ⊢
    exact ⟨⟨h.2.1 hx.1.1, hx.1.2⟩, LftCtx.cone_extend_live h.1 hγ hc hx.1.1 hx.2⟩
  · intro x hx
    simp only [ExtLftCtx.forbidden, ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists,
      Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx ⊢
    rcases hx with ⟨⟨hx, hs⟩, hl⟩ | hx
    · rcases Finset.mem_union.mp (h.2.2.2.1 (Finset.mem_union_left _ hx)) with hf | hf
      · exact Or.inl ⟨⟨hf, hs⟩, hle.live_of hl⟩
      · exact Or.inr hf
    · exact Or.inr (h.2.2.1 hx)
  · intro x hx
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists, Finset.mem_inter,
      Finset.mem_sdiff] at hx
    exact h.2.2.2.2 x hx.1.1
  · intro x hx δ hδ
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists, Finset.mem_inter,
      Finset.mem_sdiff] at hx hδ ⊢
    exact LftLe.cone_extend h.1 hγ hc hx.1.1 hx.2 hδ

/-- The split of `Γ` transported to `Γ'` (`ExtLftCtx.splitTarget`). -/
theorem split (h : Γ.MonoLeX Γ') {Γs : List ExtLftCtx} (hs : Γ.Split Γs) :
    Γ'.Split (Γ'.splitTarget Γs) ∧
      ∀ k (hk : k < Γs.length),
        Γs[k].MonoLeX ((Γ'.splitTarget Γs)[k]'(by simpa using hk)) ∧
        (Γ.Cone Γ' → Γs[k].Cone ((Γ'.splitTarget Γs)[k]'(by simpa using hk))) := by
  have hsub : ∀ j : Fin Γs.length, Γs[j].exists ⊆ Γ.exists := by
    intro j y hy
    exact hs.2.1 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩)
  refine ⟨⟨fun k => ?_, ?_, fun k j hkj => ?_, fun k => ?_⟩, fun k hk => ⟨?_, fun hc => ?_⟩⟩
  · rw [Fin.getElem_fin, ExtLftCtx.splitTarget_getElem]
  · intro y hy
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hy
    rw [Fin.getElem_fin, ExtLftCtx.splitTarget_getElem] at hj
    exact h.2.1 (hsub ⟨j, by simpa using j.2⟩ hj)
  · have := hs.2.2.1 ⟨k, by simpa using k.2⟩ ⟨j, by simpa using j.2⟩
      (fun he => hkj (Fin.ext (by simpa using congrArg Fin.val he)))
    rw [Fin.getElem_fin, Fin.getElem_fin, ExtLftCtx.splitTarget_getElem,
      ExtLftCtx.splitTarget_getElem]
    simpa using this
  · rw [Fin.getElem_fin, ExtLftCtx.splitTarget_getElem]
  · have hc₀ := hs.1 ⟨k, hk⟩
    have hcons := hs.2.2.2 ⟨k, hk⟩
    simp only [Fin.getElem_fin] at hc₀ hcons
    rw [ExtLftCtx.splitTarget_getElem]
    refine ⟨by rw [hc₀]; exact h.1, subset_rfl, ?_, ?_, ?_⟩
    · intro x hx
      rw [hcons]
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (h.2.2.1 hx)
      · obtain ⟨hx, hnk⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp (h.2.2.2.1 (Finset.mem_union_left _ hx)) with hf | hf
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hf, hnk⟩)
        · exact Finset.mem_union_left _ hf
    · intro x hx
      simp only [ExtLftCtx.forbidden, Finset.mem_union, Finset.mem_sdiff] at hx
      have hx' : x ∈ Γ'.forbidden := by
        rcases hx with hx | hx | ⟨hx, -⟩
        · exact Finset.mem_union_left _ (h.2.1 (hsub ⟨k, hk⟩ hx))
        · exact Finset.mem_union_right _ hx
        · exact Finset.mem_union_left _ hx
      have hf := h.2.2.2.1 hx'
      simp only [ExtLftCtx.forbidden, Finset.mem_union, hcons, Finset.mem_sdiff] at hf ⊢
      by_cases hk' : x ∈ Γs[k].exists
      · exact Or.inl hk'
      · rcases hf with hf | hf
        · exact Or.inr (Or.inr ⟨hf, hk'⟩)
        · exact Or.inr (Or.inl hf)
    · intro x hx hc
      rcases Finset.mem_union.mp hc with hc | hc
      · exact h.2.2.2.2 x (hsub ⟨k, hk⟩ hx) hc
      · exact (Finset.mem_sdiff.mp hc).2 hx
  · have hc₀ := hs.1 ⟨k, hk⟩
    simp only [Fin.getElem_fin] at hc₀
    rw [ExtLftCtx.splitTarget_getElem]
    exact hc.mono_exists (hsub ⟨k, hk⟩) hc₀ rfl rfl

end ExtLftCtx.MonoLeX

/-! ### Re-targeting the enclosing set up to equivalent lifetimes -/

/-- Every member of `Α` is in `Α'`, dead in `Γ`, or equivalent in `Γ` to a member of `Α'` that
    is not forbidden: `LftSet.Retarget` up to equivalent lifetimes. Proof-only. -/
def LftSet.RetargetEq (Γ : ExtLftCtx) (Α Α' : LftSet) : Prop :=
  ∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ.ctx β ∨ ∃ β' ∈ Α', LftEq Γ.ctx β β' ∧ Γ.NotForbidden β'

namespace LftSet.RetargetEq

variable {Γ : ExtLftCtx} {Α Α' : LftSet}

theorem of_retarget (h : LftSet.Retarget Γ.ctx Α Α') : LftSet.RetargetEq Γ Α Α' :=
  fun β hβ => (h β hβ).imp_right Or.inl

theorem empty : LftSet.RetargetEq Γ ∅ Α' := fun β hβ => absurd hβ (Finset.notMem_empty β)

theorem mono (h : LftSet.RetargetEq Γ Α Α') {Γ₂ : ExtLftCtx} (hle : Ctx.Le Γ.ctx Γ₂.ctx)
    (hF : Γ₂.forbidden ⊆ Γ.forbidden) : LftSet.RetargetEq Γ₂ Α Α' := by
  intro β hβ
  rcases h β hβ with h | h | ⟨β', hβ', heq, hnf⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (hle.lftDead h))
  · exact Or.inr (Or.inr ⟨β', hβ', ⟨hle.lftLe heq.1, hle.lftLe heq.2⟩, hnf.mono hF⟩)

theorem congr (h : LftSet.RetargetEq Γ Α Α') {Γ₂ : ExtLftCtx} (hctx : Γ₂.ctx = Γ.ctx)
    (hF : Γ₂.forbidden ⊆ Γ.forbidden) : LftSet.RetargetEq Γ₂ Α Α' :=
  h.mono (by rw [hctx]; exact Ctx.Le.refl _) hF

theorem sealed (h : LftSet.RetargetEq Γ Α Α') : LftSet.RetargetEq Γ.seal Α Α' :=
  h.congr rfl (ExtLftCtx.forbidden_seal Γ).le

theorem restrict (h : LftSet.RetargetEq Γ Α Α') (α : Option Lifetime) :
    LftSet.RetargetEq (Γ.restrict α) Α Α' :=
  h.congr rfl (ExtLftCtx.forbidden_restrict Γ α).le

theorem sealKill (h : LftSet.RetargetEq Γ Α Α') (α : Option Lifetime) :
    LftSet.RetargetEq (Γ.seal.kill α) Α Α' :=
  h.sealed.mono (Ctx.Le.kill_self Γ.ctx α) (ExtLftCtx.forbidden_kill_subset Γ.seal α)

theorem insert (h : LftSet.RetargetEq Γ Α Α') (β : Option Lifetime) :
    LftSet.RetargetEq Γ (Insert.insert β Α) (Insert.insert β Α') := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inl (Finset.mem_insert_self _ _)
  · rcases h x hx with h | h | ⟨β', hβ', heq, hnf⟩
    · exact Or.inl (Finset.mem_insert_of_mem h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨β', Finset.mem_insert_of_mem hβ', heq, hnf⟩)

/-- The innermost element is re-targeted to an equivalent, non-forbidden lifetime. -/
theorem insert_equiv (h : LftSet.RetargetEq Γ Α Α') {β β' : Option Lifetime}
    (heq : LftEq Γ.ctx β β') (hnf : Γ.NotForbidden β') :
    LftSet.RetargetEq Γ (Insert.insert β Α) (Insert.insert β' Α') := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inr (Or.inr ⟨β', Finset.mem_insert_self _ _, heq, hnf⟩)
  · rcases h x hx with h | h | ⟨β'', hβ'', heq', hnf'⟩
    · exact Or.inl (Finset.mem_insert_of_mem h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨β'', Finset.mem_insert_of_mem hβ'', heq', hnf'⟩)

/-- The filter absorbs the equivalences. -/
theorem filterLe {Γ₀ : LftCtx} (hle : Ctx.Le Γ₀ Γ.ctx) (h : LftSet.RetargetEq Γ Α Α')
    (μ : Option Lifetime) :
    LftSet.RetargetEq Γ (LftSet.filterLe Γ₀ μ Α) (LftSet.filterLe Γ.ctx μ Α') := by
  intro β hβ
  rcases LftSet.filterLe_ctxLe hle β hβ with h1 | h1
  · obtain ⟨hv, hle', γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp h1
    rcases h γ hγ with hm | hd | ⟨γ', hγ', heq, -⟩
    · exact Or.inl (LftSet.mem_filterLe.mpr ⟨hv, hle', γ, hm, hβγ⟩)
    · exact Or.inr (Or.inl (hd.leDead hβγ))
    · exact Or.inl (LftSet.mem_filterLe.mpr ⟨hv, hle', γ', hγ', .trans hβγ heq.1⟩)
  · exact Or.inr (Or.inl h1)

end LftSet.RetargetEq

/-! ### Relaxing modes at equivalent lifetimes -/

/-- `cross` at equivalent lifetimes. -/
theorem ExtSubtypeMode.Relax.cross_equiv {Γ : LftCtx} (m : ExtSubtypeMode)
    {β β' : Option Lifetime} (heq : LftEq Γ β β') :
    ExtSubtypeMode.Relax Γ (m.cross Γ β) (m.cross Γ β') := by
  cases m with
  | regular => exact Or.inl rfl
  | fnptr => exact Or.inl rfl
  | sharedStrict => exact Or.inl rfl
  | sharedExists ρ =>
      simp only [ExtSubtypeMode.cross]
      by_cases h₁ : LftLe Γ ρ β
      · have h₁' : LftLe Γ ρ β' := h₁.trans heq.1
        rw [if_pos h₁, if_pos h₁']
        exact Or.inl rfl
      · have h₁' : ¬ LftLe Γ ρ β' := fun h => h₁ (h.trans heq.2)
        rw [if_neg h₁, if_neg h₁']
        by_cases h₂ : LftLe Γ β ρ
        · have h₂' : LftLe Γ β' ρ := heq.2.trans h₂
          rw [if_pos h₂, if_pos h₂']
          exact Or.inr (Or.inr ⟨β, β', rfl, rfl, heq⟩)
        · have h₂' : ¬ LftLe Γ β' ρ := fun h => h₂ (heq.1.trans h)
          rw [if_neg h₂, if_neg h₂']
          exact Or.inl rfl

/-- `share` of a relaxed shared mode at an equivalent lifetime. -/
theorem ExtSubtypeMode.Relax.share_equiv {Γ : LftCtx} {m m' : ExtSubtypeMode}
    (hrel : ExtSubtypeMode.Relax Γ m m') (hsh : m'.IsShared) {β β' : Option Lifetime}
    (heq : LftEq Γ β β') : ExtSubtypeMode.Relax Γ (m.share β) (m'.share β') := by
  rw [← hrel.share_eq β, hsh.share_eq, hsh.share_eq]
  exact Or.inr (Or.inr ⟨β, β', rfl, rfl, heq⟩)

open Classical in
/-- Restricting at equivalent lifetimes gives the same context. -/
theorem ExtLftCtx.restrict_congr (Γ : ExtLftCtx) {α α' : Option Lifetime}
    (heq : LftEq Γ.ctx α α') : Γ.restrict α = Γ.restrict α' := by
  have h : ∀ γ : Lifetime, LftLe Γ.ctx α (some γ) ↔ LftLe Γ.ctx α' (some γ) :=
    fun γ => ⟨fun h => heq.2.trans h, fun h => heq.1.trans h⟩
  unfold ExtLftCtx.restrict
  rw [Finset.filter_congr (fun γ _ => h γ), Finset.filter_congr (fun γ _ => not_congr (h γ))]

/-! ### Re-pointing a target -/

/-- The graph of `Value.mapOptLifetimes g`, one constructor per equation (used for inversion).
    Proof-only. -/
inductive Value.MapOptRel (g : Option Lifetime → Option Lifetime) : Value → Value → Prop
  | lit (l : Literal.Ty) : MapOptRel g (.lit l) (.lit l)
  | var (a : String) : MapOptRel g (.var a) (.var a)
  | tuple (ts : List Value) :
      MapOptRel g (.tuple ts) (.tuple (ts.map (Value.mapOptLifetimes g)))
  | mutBorrow (a : Option LftVar) (tp tc : Value) :
      MapOptRel g (.mutBorrow a tp tc)
        (.mutBorrow (LftVar.mapFree g a) (tp.mapOptLifetimes g) (tc.mapOptLifetimes g))
  | shrBorrow (a : Option LftVar) (t : Value) :
      MapOptRel g (.shrBorrow a t) (.shrBorrow (LftVar.mapFree g a) (t.mapOptLifetimes g))
  | mutLoan (a : Option LftVar) (t : Value) :
      MapOptRel g (.mutLoan a t) (.mutLoan (LftVar.mapFree g a) (t.mapOptLifetimes g))
  | shrLoan (a : Option LftVar) (t : Value) :
      MapOptRel g (.shrLoan a t) (.shrLoan (LftVar.mapFree g a) (t.mapOptLifetimes g))
  | resBorrow (a : Option LftVar) (tp : Value) (b : Option LftVar) (tf : Value) :
      MapOptRel g (.resBorrow a tp b tf)
        (.resBorrow (LftVar.mapFree g a) (tp.mapOptLifetimes g) (LftVar.mapFree g b)
          (tf.mapOptLifetimes g))
  | resLoan (a : Option LftVar) (tp tc : Value) (b : Option LftVar) (tf : Value) :
      MapOptRel g (.resLoan a tp tc b tf)
        (.resLoan (LftVar.mapFree g a) (tp.mapOptLifetimes g) (tc.mapOptLifetimes g)
          (LftVar.mapFree g b) (tf.mapOptLifetimes g))
  | box (t : Value) : MapOptRel g (.box t) (.box (t.mapOptLifetimes g))
  | adt (T : String) (as : List (Option LftVar)) (ts : List Value) :
      MapOptRel g (.adt T as ts)
        (.adt T (as.map (LftVar.mapFree g)) (ts.map (Value.mapOptLifetimes g)))
  | cons (T : String) (n : Nat) (ts us : List Value) :
      MapOptRel g (.cons T n ts us)
        (.cons T n (ts.map (Value.mapOptLifetimes g)) (us.map (Value.mapOptLifetimes g)))
  | bot (t : Value) : MapOptRel g (.bot t) (.bot (t.mapOptLifetimes g))
  | fnPtr (n : Nat) (C : List LftVarConstraint) (ts : List Value) (t : Value) :
      MapOptRel g (.fnPtr n C ts t)
        (.fnPtr n (LftVarConstraint.mapFree g C) (ts.map (Value.mapOptLifetimes g))
          (t.mapOptLifetimes g))
  | symbolic (s : SymbolId) (l : Literal.Ty) : MapOptRel g (.symbolic s l) (.symbolic s l)
  | ifThenElse (s : SymbolId) (t₀ t₁ : Value) :
      MapOptRel g (.ifThenElse s t₀ t₁)
        (.ifThenElse s (t₀.mapOptLifetimes g) (t₁.mapOptLifetimes g))

theorem Value.MapOptRel.of (g : Option Lifetime → Option Lifetime) (t : Value) :
    Value.MapOptRel g t (t.mapOptLifetimes g) := by
  cases t with
  | lit l =>
      simp only [Value.mapOptLifetimes]
      exact .lit l
  | var a =>
      simp only [Value.mapOptLifetimes]
      exact .var a
  | tuple ts =>
      simp only [Value.mapOptLifetimes]
      exact .tuple ts
  | mutBorrow a tp tc =>
      simp only [Value.mapOptLifetimes]
      exact .mutBorrow a tp tc
  | shrBorrow a t =>
      simp only [Value.mapOptLifetimes]
      exact .shrBorrow a t
  | mutLoan a t =>
      simp only [Value.mapOptLifetimes]
      exact .mutLoan a t
  | shrLoan a t =>
      simp only [Value.mapOptLifetimes]
      exact .shrLoan a t
  | resBorrow a tp b tf =>
      simp only [Value.mapOptLifetimes]
      exact .resBorrow a tp b tf
  | resLoan a tp tc b tf =>
      simp only [Value.mapOptLifetimes]
      exact .resLoan a tp tc b tf
  | box t =>
      simp only [Value.mapOptLifetimes]
      exact .box t
  | adt T as ts =>
      simp only [Value.mapOptLifetimes]
      exact .adt T as ts
  | cons T n ts us =>
      simp only [Value.mapOptLifetimes]
      exact .cons T n ts us
  | bot t =>
      simp only [Value.mapOptLifetimes]
      exact .bot t
  | fnPtr n C ts t =>
      simp only [Value.mapOptLifetimes]
      exact .fnPtr n C ts t
  | symbolic s l =>
      simp only [Value.mapOptLifetimes]
      exact .symbolic s l
  | ifThenElse s t₀ t₁ =>
      simp only [Value.mapOptLifetimes]
      exact .ifThenElse s t₀ t₁

/-- An optional lifetime of a re-pointed type: its image is equivalent to the original one. -/
theorem ExtLftCtx.EquivOn.mapFree_inv {Γ : ExtLftCtx} {S : Finset Lifetime}
    {g₁ g₂ : Option Lifetime → Option Lifetime} (h : Γ.EquivOn S g₁ g₂) {x : Option LftVar}
    (hx : LftVar.freeLifetimes x ⊆ S) {β : Option Lifetime}
    (hβ : LftVar.ofOpt β = LftVar.mapFree g₁ x) :
    ∃ β'', LftVar.mapFree g₂ x = LftVar.ofOpt β'' ∧ LftEq Γ.ctx β β'' ∧ Γ.NotForbidden β ∧
      Γ.NotForbidden β'' := by
  rcases x with _ | ⟨b⟩ | b
  · have hb : β = g₁ none := LftVar.ofOpt_inj.mp hβ
    subst hb
    exact ⟨g₂ none, rfl, h none (.inl rfl)⟩
  · have hb : β = g₁ (some b) := LftVar.ofOpt_inj.mp hβ
    subst hb
    exact ⟨g₂ (some b), rfl, h (some b) (.inr ⟨b, hx (by
      simp [LftVar.freeLifetimes, LftVar.toFree?]), rfl⟩)⟩
  · rcases β with _ | β
    · cases hβ
    · cases hβ

/-- `τ''` re-points `τ`: both are images of one well-formed template under maps sending its
    lifetimes (and `∅`) to equivalent, non-forbidden lifetimes of `Γ`. Proof-only. -/
def ExtLftCtx.Repoint (D : DeclCtx) (Δ : TyVarCtx) (Γ : ExtLftCtx) (τ τ'' : Value) : Prop :=
  ∃ (t : Value) (g₁ g₂ : Option Lifetime → Option Lifetime), t.WellFormed D Δ ∧
    Γ.EquivOn t.lifetimes g₁ g₂ ∧ τ = t.mapOptLifetimes g₁ ∧ τ'' = t.mapOptLifetimes g₂

namespace ExtLftCtx.Repoint

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {τ τ'' : Value}

theorem mono (h : Γ.Repoint D Δ τ τ'') {Γ₂ : ExtLftCtx} (hle : Ctx.Le Γ.ctx Γ₂.ctx)
    (hF : Γ₂.forbidden ⊆ Γ.forbidden) : Γ₂.Repoint D Δ τ τ'' := by
  obtain ⟨t, g₁, g₂, hw, heq, rfl, rfl⟩ := h
  exact ⟨t, g₁, g₂, hw, fun x hx => ⟨⟨hle.lftLe (heq x hx).1.1, hle.lftLe (heq x hx).1.2⟩,
    (heq x hx).2.1.mono hF, (heq x hx).2.2.mono hF⟩, rfl, rfl⟩

theorem congr (h : Γ.Repoint D Δ τ τ'') {Γ₂ : ExtLftCtx} (hctx : Γ₂.ctx = Γ.ctx)
    (hF : Γ₂.forbidden ⊆ Γ.forbidden) : Γ₂.Repoint D Δ τ τ'' :=
  h.mono (by rw [hctx]; exact Ctx.Le.refl _) hF

theorem sealed (h : Γ.Repoint D Δ τ τ'') : Γ.seal.Repoint D Δ τ τ'' :=
  h.congr rfl (ExtLftCtx.forbidden_seal Γ).le

theorem restrict (h : Γ.Repoint D Δ τ τ'') (α : Option Lifetime) :
    (Γ.restrict α).Repoint D Δ τ τ'' :=
  h.congr rfl (ExtLftCtx.forbidden_restrict Γ α).le

theorem compat (hD : D.WellFormed) (h : Γ.Repoint D Δ τ τ'') : Compat D τ τ'' := by
  obtain ⟨t, g₁, g₂, hw, -, rfl, rfl⟩ := h
  exact Compat.mapOpt_pair hD hw g₁ g₂

theorem noForbidden (h : Γ.Repoint D Δ τ τ'') : Γ.NoForbidden τ'' := by
  obtain ⟨t, g₁, g₂, -, heq, -, rfl⟩ := h
  exact (heq.noForbidden subset_rfl).2

/-- A type without forbidden lifetimes re-points to itself. -/
theorem refl (hw : τ.WellFormed D Δ) (hnf : Γ.NoForbidden τ) : Γ.Repoint D Δ τ τ := by
  have hnf' : ∀ x, (x = none ∨ ∃ a ∈ τ.lifetimes, x = some a) → Γ.NotForbidden x := by
    intro x hx b hb hbF
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · cases hb
    · have hab : a = b := Option.some.inj hb
      subst hab
      unfold ExtLftCtx.NoForbidden at hnf
      exact Finset.notMem_empty a (hnf ▸ Finset.mem_inter.mpr ⟨ha, hbF⟩)
  exact ⟨τ, fun a => a, fun a => a, hw,
    fun x hx => ⟨⟨.refl rfl, .refl rfl⟩, hnf' x hx, hnf' x hx⟩,
    (Value.mapOptLifetimes_id' τ).symm, (Value.mapOptLifetimes_id' τ).symm⟩

end ExtLftCtx.Repoint

/-- A lifetime of a type whose image is an optional free lifetime is not bound. -/
theorem LftVar.eq_ofOpt_of_mapFree {g : Option Lifetime → Option Lifetime} {a : Option LftVar}
    {b : Option Lifetime} (h : LftVar.mapFree g a = LftVar.ofOpt b) :
    a = LftVar.ofOpt (LftVar.toFree? a) := by
  rcases a with _ | ⟨c⟩ | c
  · rfl
  · rfl
  · rcases b with _ | b
    · cases h
    · cases h

/-- The coercion of an optional free lifetime to a lifetime of a type. -/
theorem LftVar.bindFree_eq (β : Option Lifetime) :
    (do let a ← β; pure (LftVar.free a) : Option LftVar) = LftVar.ofOpt β := by
  rcases β with _ | b
  · rfl
  · rfl

namespace ExtLftCtx.Repoint

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}

/-- A sub-template of a re-pointing template re-points. -/
theorem of_template {S : Finset Lifetime} {g₁ g₂ : Option Lifetime → Option Lifetime}
    (heq : Γ.EquivOn S g₁ g₂) {t : Value} (hsub : t.lifetimes ⊆ S) (hw : t.WellFormed D Δ) :
    Γ.Repoint D Δ (t.mapOptLifetimes g₁) (t.mapOptLifetimes g₂) :=
  ⟨t, g₁, g₂, hw, heq.mono hsub, rfl, rfl⟩

theorem mutBorrow_inv {β : Option Lifetime} {p c τ'' : Value}
    (h : Γ.Repoint D Δ (.mutBorrow β p c) τ'') :
    ∃ (β'' : Option Lifetime) (p'' c'' : Value), τ'' = .mutBorrow β'' p'' c'' ∧ LftEq Γ.ctx β β'' ∧
      Γ.NotForbidden β'' ∧ Γ.Repoint D Δ p p'' ∧ Γ.Repoint D Δ c c'' := by
  obtain ⟨t, g₁, g₂, hw, heq, ht, rfl⟩ := h
  simp only [LftVar.bindFree_eq] at ht
  generalize hx : LftVar.ofOpt β = x at ht
  have hm : Value.MapOptRel g₁ t (.mutBorrow x p c) := ht ▸ Value.MapOptRel.of g₁ t
  cases hm with
  | mutBorrow a tp tc =>
      rw [Value.WellFormed.mutBorrow_iff] at hw
      obtain ⟨β'', hβ'', hle, -, hnf⟩ :=
        heq.mapFree_inv (fun y hy => by simp [Value.lifetimes, hy]) hx
      refine ⟨β'', tp.mapOptLifetimes g₂, tc.mapOptLifetimes g₂, ?_, hle, hnf,
        of_template heq (fun y hy => by simp [Value.lifetimes, hy]) hw.2.1,
        of_template heq (fun y hy => by simp [Value.lifetimes, hy]) hw.2.2.1⟩
      simp only [Value.mapOptLifetimes, hβ'', LftVar.bindFree_eq]

theorem shrBorrow_inv {β : Option Lifetime} {u τ'' : Value}
    (h : Γ.Repoint D Δ (.shrBorrow β u) τ'') :
    ∃ (β'' : Option Lifetime) (u'' : Value), τ'' = .shrBorrow β'' u'' ∧ LftEq Γ.ctx β β'' ∧
      Γ.NotForbidden β'' ∧ Γ.Repoint D Δ u u'' := by
  obtain ⟨t, g₁, g₂, hw, heq, ht, rfl⟩ := h
  simp only [LftVar.bindFree_eq] at ht
  generalize hx : LftVar.ofOpt β = x at ht
  have hm : Value.MapOptRel g₁ t (.shrBorrow x u) := ht ▸ Value.MapOptRel.of g₁ t
  cases hm with
  | shrBorrow a tu =>
      rw [Value.WellFormed.shrBorrow_iff] at hw
      obtain ⟨β'', hβ'', hle, -, hnf⟩ :=
        heq.mapFree_inv (fun y hy => by simp [Value.lifetimes, hy]) hx
      refine ⟨β'', tu.mapOptLifetimes g₂, ?_, hle, hnf,
        of_template heq (fun y hy => by simp [Value.lifetimes, hy]) hw.1⟩
      simp only [Value.mapOptLifetimes, hβ'', LftVar.bindFree_eq]

theorem mutLoan_inv {β : Option Lifetime} {u τ'' : Value}
    (h : Γ.Repoint D Δ (.mutLoan β u) τ'') :
    ∃ (β'' : Option Lifetime) (u'' : Value), τ'' = .mutLoan β'' u'' ∧ LftEq Γ.ctx β β'' ∧
      Γ.NotForbidden β'' ∧ Γ.Repoint D Δ u u'' := by
  obtain ⟨t, g₁, g₂, hw, heq, ht, rfl⟩ := h
  simp only [LftVar.bindFree_eq] at ht
  generalize hx : LftVar.ofOpt β = x at ht
  have hm : Value.MapOptRel g₁ t (.mutLoan x u) := ht ▸ Value.MapOptRel.of g₁ t
  cases hm with
  | mutLoan a tu =>
      rw [Value.WellFormed.mutLoan_iff] at hw
      obtain ⟨β'', hβ'', hle, -, hnf⟩ :=
        heq.mapFree_inv (fun y hy => by simp [Value.lifetimes, hy]) hx
      refine ⟨β'', tu.mapOptLifetimes g₂, ?_, hle, hnf,
        of_template heq (fun y hy => by simp [Value.lifetimes, hy]) hw.1⟩
      simp only [Value.mapOptLifetimes, hβ'', LftVar.bindFree_eq]

theorem shrLoan_inv {β : Option Lifetime} {u τ'' : Value}
    (h : Γ.Repoint D Δ (.shrLoan β u) τ'') :
    ∃ (β'' : Option Lifetime) (u'' : Value), τ'' = .shrLoan β'' u'' ∧ LftEq Γ.ctx β β'' ∧
      Γ.NotForbidden β'' ∧ Γ.Repoint D Δ u u'' := by
  obtain ⟨t, g₁, g₂, hw, heq, ht, rfl⟩ := h
  simp only [LftVar.bindFree_eq] at ht
  generalize hx : LftVar.ofOpt β = x at ht
  have hm : Value.MapOptRel g₁ t (.shrLoan x u) := ht ▸ Value.MapOptRel.of g₁ t
  cases hm with
  | shrLoan a tu =>
      rw [Value.WellFormed.shrLoan_iff] at hw
      obtain ⟨β'', hβ'', hle, -, hnf⟩ :=
        heq.mapFree_inv (fun y hy => by simp [Value.lifetimes, hy]) hx
      refine ⟨β'', tu.mapOptLifetimes g₂, ?_, hle, hnf,
        of_template heq (fun y hy => by simp [Value.lifetimes, hy]) hw.1⟩
      simp only [Value.mapOptLifetimes, hβ'', LftVar.bindFree_eq]

theorem resBorrow_inv {α β : Option Lifetime} {p f τ'' : Value}
    (h : Γ.Repoint D Δ (.resBorrow α p β f) τ'') :
    ∃ (α'' : Option Lifetime) (p'' : Value) (β'' : Option Lifetime) (f'' : Value), τ'' = .resBorrow α'' p'' β'' f'' ∧
      LftEq Γ.ctx α α'' ∧ Γ.NotForbidden α'' ∧ LftEq Γ.ctx β β'' ∧ Γ.NotForbidden β'' ∧
      Γ.Repoint D Δ p p'' ∧ Γ.Repoint D Δ f f'' := by
  obtain ⟨t, g₁, g₂, hw, heq, ht, rfl⟩ := h
  simp only [LftVar.bindFree_eq] at ht
  generalize hx : LftVar.ofOpt α = x at ht
  generalize hy : LftVar.ofOpt β = y at ht
  have hm : Value.MapOptRel g₁ t (.resBorrow x p y f) := ht ▸ Value.MapOptRel.of g₁ t
  cases hm with
  | resBorrow a tp b tf =>
      rw [Value.WellFormed.resBorrow_iff] at hw
      obtain ⟨α'', hα'', hleα, -, hnfα⟩ :=
        heq.mapFree_inv (fun z hz => by simp [Value.lifetimes, hz]) hx
      obtain ⟨β'', hβ'', hleβ, -, hnfβ⟩ :=
        heq.mapFree_inv (fun z hz => by simp [Value.lifetimes, hz]) hy
      refine ⟨α'', tp.mapOptLifetimes g₂, β'', tf.mapOptLifetimes g₂, ?_, hleα, hnfα, hleβ,
        hnfβ, of_template heq (fun z hz => by simp [Value.lifetimes, hz]) hw.2.1,
        of_template heq (fun z hz => by simp [Value.lifetimes, hz]) hw.2.2.1⟩
      simp only [Value.mapOptLifetimes, hα'', hβ'', LftVar.bindFree_eq]

theorem resLoan_inv {α β : Option Lifetime} {p c f τ'' : Value}
    (h : Γ.Repoint D Δ (.resLoan α p c β f) τ'') :
    ∃ (α'' : Option Lifetime) (p'' c'' : Value) (β'' : Option Lifetime) (f'' : Value), τ'' = .resLoan α'' p'' c'' β'' f'' ∧
      LftEq Γ.ctx α α'' ∧ Γ.NotForbidden α'' ∧ LftEq Γ.ctx β β'' ∧ Γ.NotForbidden β'' ∧
      Γ.Repoint D Δ p p'' ∧ Γ.Repoint D Δ c c'' ∧ Γ.Repoint D Δ f f'' := by
  obtain ⟨t, g₁, g₂, hw, heq, ht, rfl⟩ := h
  simp only [LftVar.bindFree_eq] at ht
  generalize hx : LftVar.ofOpt α = x at ht
  generalize hy : LftVar.ofOpt β = y at ht
  have hm : Value.MapOptRel g₁ t (.resLoan x p c y f) := ht ▸ Value.MapOptRel.of g₁ t
  cases hm with
  | resLoan a tp tc b tf =>
      rw [Value.WellFormed.resLoan_iff] at hw
      obtain ⟨α'', hα'', hleα, -, hnfα⟩ :=
        heq.mapFree_inv (fun z hz => by simp [Value.lifetimes, hz]) hx
      obtain ⟨β'', hβ'', hleβ, -, hnfβ⟩ :=
        heq.mapFree_inv (fun z hz => by simp [Value.lifetimes, hz]) hy
      refine ⟨α'', tp.mapOptLifetimes g₂, tc.mapOptLifetimes g₂, β'', tf.mapOptLifetimes g₂, ?_,
        hleα, hnfα, hleβ, hnfβ,
        of_template heq (fun z hz => by simp [Value.lifetimes, hz]) hw.2.2.1,
        of_template heq (fun z hz => by simp [Value.lifetimes, hz]) hw.2.2.2.1,
        of_template heq (fun z hz => by simp [Value.lifetimes, hz]) hw.2.2.2.2.1⟩
      simp only [Value.mapOptLifetimes, hα'', hβ'', LftVar.bindFree_eq]

theorem box_inv {u τ'' : Value} (h : Γ.Repoint D Δ (.box u) τ'') :
    ∃ u'', τ'' = .box u'' ∧ Γ.Repoint D Δ u u'' := by
  obtain ⟨t, g₁, g₂, hw, heq, ht, rfl⟩ := h
  have hm : Value.MapOptRel g₁ t (.box u) := ht ▸ Value.MapOptRel.of g₁ t
  cases hm with
  | box tu =>
      rw [Value.WellFormed.box_iff] at hw
      exact ⟨tu.mapOptLifetimes g₂, by simp only [Value.mapOptLifetimes],
        of_template heq (fun z hz => by simpa [Value.lifetimes] using hz) hw⟩

theorem ifThenElse_inv {s : SymbolId} {u₀ u₁ τ'' : Value}
    (h : Γ.Repoint D Δ (.ifThenElse s u₀ u₁) τ'') :
    ∃ u₀'' u₁'', τ'' = .ifThenElse s u₀'' u₁'' ∧ Γ.Repoint D Δ u₀ u₀'' ∧
      Γ.Repoint D Δ u₁ u₁'' := by
  obtain ⟨t, g₁, g₂, hw, heq, ht, rfl⟩ := h
  have hm : Value.MapOptRel g₁ t (.ifThenElse s u₀ u₁) := ht ▸ Value.MapOptRel.of g₁ t
  cases hm with
  | ifThenElse _ t₀ t₁ =>
      rw [Value.WellFormed.ifThenElse_iff] at hw
      exact ⟨t₀.mapOptLifetimes g₂, t₁.mapOptLifetimes g₂, by simp only [Value.mapOptLifetimes],
        of_template heq (fun z hz => by simp [Value.lifetimes, hz]) hw.2.1,
        of_template heq (fun z hz => by simp [Value.lifetimes, hz]) hw.2.2⟩

theorem symbolic_eq {s : SymbolId} {l : Literal.Ty} {τ'' : Value}
    (h : Γ.Repoint D Δ (.symbolic s l) τ'') : τ'' = .symbolic s l := by
  obtain ⟨t, g₁, g₂, -, -, ht, rfl⟩ := h
  have hm : Value.MapOptRel g₁ t (.symbolic s l) := ht ▸ Value.MapOptRel.of g₁ t
  cases hm with
  | symbolic _ _ => simp only [Value.mapOptLifetimes]

theorem tuple_inv {τs : List Value} {τ'' : Value} (h : Γ.Repoint D Δ (.tuple τs) τ'') :
    ∃ τs'', τ'' = .tuple τs'' ∧ ∃ hlen : τs.length = τs''.length,
      ∀ i (hi : i < τs.length), Γ.Repoint D Δ τs[i] (τs''[i]'(hlen ▸ hi)) := by
  obtain ⟨t, g₁, g₂, hw, heq, ht, rfl⟩ := h
  have hm : Value.MapOptRel g₁ t (.tuple τs) := ht ▸ Value.MapOptRel.of g₁ t
  cases hm with
  | tuple ts =>
      rw [Value.WellFormed.tuple_iff] at hw
      refine ⟨ts.map (Value.mapOptLifetimes g₂), by simp only [Value.mapOptLifetimes],
        by simp, fun i hi => ?_⟩
      have hi' : i < ts.length := by simpa using hi
      simp only [List.getElem_map]
      exact of_template heq
        (fun z hz => by
          simp only [Value.lifetimes]
          exact Values.lifetimes_subset_foldl (List.getElem_mem hi') hz)
        (hw _ (List.getElem_mem hi'))

theorem cons_inv (hD : D.WellFormed) {T : String} {n : Nat} {τs υs : List Value} {τ'' : Value}
    (h : Γ.Repoint D Δ (.cons T n τs υs) τ'') :
    ∃ τs'' υs'', τ'' = .cons T n τs'' υs'' ∧ ∃ hlenτ : τs.length = τs''.length,
      (∀ j (hj : j < τs.length), Compat D τs[j] (τs''[j]'(hlenτ ▸ hj))) ∧
      ∃ hlenυ : υs.length = υs''.length,
        ∀ k (hk : k < υs.length), Γ.Repoint D Δ υs[k] (υs''[k]'(hlenυ ▸ hk)) := by
  obtain ⟨t, g₁, g₂, hw, heq, ht, rfl⟩ := h
  have hm : Value.MapOptRel g₁ t (.cons T n τs υs) := ht ▸ Value.MapOptRel.of g₁ t
  cases hm with
  | cons _ _ ts us =>
      rw [Value.WellFormed.cons_iff] at hw
      refine ⟨ts.map (Value.mapOptLifetimes g₂), us.map (Value.mapOptLifetimes g₂),
        by simp only [Value.mapOptLifetimes], by simp, fun j hj => ?_, by simp, fun k hk => ?_⟩
      · have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        exact Compat.mapOpt_pair hD (hw.1 _ (List.getElem_mem hj')) g₁ g₂
      · have hk' : k < us.length := by simpa using hk
        simp only [List.getElem_map]
        exact of_template heq
          (fun z hz => by
            simp only [Value.lifetimes]
            exact Values.lifetimes_subset_foldl (List.getElem_mem hk') hz)
          (hw.2.2 _ (List.getElem_mem hk'))

/-- Inversion at an ADT: the template is an ADT, whose lifetime arguments are free. -/
theorem adt_inv {T : String} {αs : List (Option Lifetime)} {τs : List Value} {τ'' : Value}
    (h : Γ.Repoint D Δ (.adt T (αs.map LftVar.ofOpt) τs) τ'') :
    ∃ (ta : List (Option Lifetime)) (tτ : List Value) (g₁ g₂ : Option Lifetime → Option Lifetime),
      (Value.adt T (ta.map LftVar.ofOpt) tτ).WellFormed D Δ ∧
      Γ.EquivOn (Value.adt T (ta.map LftVar.ofOpt) tτ).lifetimes g₁ g₂ ∧
      αs = ta.map g₁ ∧ τs = tτ.map (Value.mapOptLifetimes g₁) ∧
      τ'' = .adt T ((ta.map g₂).map LftVar.ofOpt) (tτ.map (Value.mapOptLifetimes g₂)) := by
  obtain ⟨t, g₁, g₂, hw, heq, ht, rfl⟩ := h
  generalize hx : αs.map LftVar.ofOpt = x at ht
  have hm : Value.MapOptRel g₁ t (.adt T x τs) := ht ▸ Value.MapOptRel.of g₁ t
  cases hm with
  | adt _ as ts =>
      have hfree : as = (as.map LftVar.toFree?).map LftVar.ofOpt := by
        conv_lhs => rw [← List.map_id as]
        rw [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        have hmem : LftVar.mapFree g₁ a ∈ αs.map LftVar.ofOpt :=
          hx ▸ List.mem_map_of_mem ha
        obtain ⟨b, -, hb⟩ := List.mem_map.mp hmem
        exact LftVar.eq_ofOpt_of_mapFree hb.symm
      rw [hfree] at hw heq hx ⊢
      refine ⟨as.map LftVar.toFree?, ts, g₁, g₂, hw, heq, ?_, rfl, ?_⟩
      · rw [List.map_map] at hx
        have hx' : αs.map LftVar.ofOpt = ((as.map LftVar.toFree?).map g₁).map LftVar.ofOpt := by
          rw [hx]
          simp only [List.map_map]
          refine List.map_congr_left fun a _ => ?_
          simp only [Function.comp_apply, LftVar.mapFree_ofOpt]
        exact List.map_injective_iff.mpr (fun a b h => LftVar.ofOpt_inj.mp h) hx'
      · simp only [Value.mapOptLifetimes, List.map_map]
        congr 1
        refine List.map_congr_left fun a _ => ?_
        simp only [Function.comp_apply, LftVar.mapFree_ofOpt]

end ExtLftCtx.Repoint

/-- An ADT whose arguments are not forbidden has no forbidden lifetime. -/
theorem ExtLftCtx.noForbidden_adt {Γ : ExtLftCtx} {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} (hα : ∀ i (hi : i < αs.length), Γ.NotForbidden αs[i])
    (hτ : ∀ j (hj : j < τs.length), Γ.NoForbidden τs[j]) :
    Γ.NoForbidden (.adt T (αs.map LftVar.ofOpt) τs) := by
  unfold ExtLftCtx.NoForbidden
  refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
  simp only [Value.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
    List.mem_map] at hy₁
  rcases hy₁ with ⟨_, ⟨a, ha, rfl⟩, hya⟩ | hy₁
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rcases hai : αs[i] with _ | c
    · rw [hai] at hya
      simp [LftVar.ofOpt, LftVar.toFree?] at hya
    · rw [hai] at hya
      have hyc : y = c := by simpa [LftVar.ofOpt, LftVar.toFree?] using hya
      subst hyc
      exact hα i hi y hai hy₂
  · rcases Values.mem_foldl_lifetimes_iff.mp hy₁ with h | ⟨v, hv, hyv⟩
    · exact Finset.notMem_empty y h
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have := hτ j hj
      unfold ExtLftCtx.NoForbidden at this
      exact Finset.notMem_empty y (this ▸ Finset.mem_inter.mpr ⟨hyv, hy₂⟩)

/-- **Re-pointing the field types of a constructor**: the field types of an ADT template under
    two re-pointing maps, with the existential lifetimes instantiated at pointwise equivalent,
    non-forbidden lifetimes, re-point. -/
theorem TypeDecl.fieldTypes_repoint {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat)
    {ta : List (Option Lifetime)} {tτ : List Value} (hlenα : ta.length = T_d.lifetimes.length)
    (hw : (Value.adt T (ta.map LftVar.ofOpt) tτ).WellFormed D Δ)
    {g₁ g₂ : Option Lifetime → Option Lifetime}
    (heq : Γ.EquivOn (Value.adt T (ta.map LftVar.ofOpt) tτ).lifetimes g₁ g₂)
    {e₁ e₂ : List (Option Lifetime)} (hlen₁ : e₁.length = (T_d.ctorExists n).length)
    (hlen₂ : e₂.length = e₁.length)
    (he : ∀ i (hi : i < e₁.length), LftEq Γ.ctx e₁[i] (e₂[i]'(hlen₂ ▸ hi)) ∧
      Γ.NotForbidden e₁[i] ∧ Γ.NotForbidden (e₂[i]'(hlen₂ ▸ hi))) :
    ∀ k (hk : k < (T_d.fieldTypes n (ta.map g₁) (tτ.map (Value.mapOptLifetimes g₁)) e₁).length),
      Γ.Repoint D Δ (T_d.fieldTypes n (ta.map g₁) (tτ.map (Value.mapOptLifetimes g₁)) e₁)[k]
        ((T_d.fieldTypes n (ta.map g₂) (tτ.map (Value.mapOptLifetimes g₂)) e₂)[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  classical
  obtain ⟨εs, hεlen, hεnd, hεfr⟩ := Fresh.exists
    (tτ.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∪ (ta.filterMap id).toFinset) e₁.length
  have hεout : ∀ b ∈ εs,
      b ∉ tτ.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∧ some b ∉ ta := by
    intro b hb
    have hn : b ∉ tτ.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∪ (ta.filterMap id).toFinset :=
      fun hm => Finset.notMem_empty b (hεfr ▸ Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hb, hm⟩)
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_filterMap, id, not_or] at hn
    exact ⟨hn.1, fun h => hn.2 ⟨some b, h, rfl⟩⟩
  let ĝ : List (Option Lifetime) → (Option Lifetime → Option Lifetime) →
      Option Lifetime → Option Lifetime := fun e g x =>
    match x with
    | none => g none
    | some a => if a ∈ εs then e.getD (εs.idxOf a) none else g (some a)
  have hĝε : ∀ e g i (hi : i < εs.length), ĝ e g (some εs[i]) = e.getD i none := by
    intro e g i hi
    simp only [ĝ, if_pos (List.getElem_mem hi), hεnd.idxOf_getElem i hi]
  have hĝne : ∀ e g x, (∀ a, x = some a → a ∉ εs) → ĝ e g x = g x := by
    intro e g x hx
    rcases x with _ | a
    · rfl
    · simp only [ĝ, if_neg (hx a rfl)]
  have hfix : ∀ (e : List (Option Lifetime)) (g : Option Lifetime → Option Lifetime),
      e.length = εs.length →
      (T_d.fieldTypes n ta tτ (εs.map some)).map (Value.mapOptLifetimes (ĝ e g)) =
        T_d.fieldTypes n (ta.map g) (tτ.map (Value.mapOptLifetimes g)) e := by
    intro e g hel
    rw [TypeDecl.fieldTypes_mapOpt hD hd hlenα (by simp [hεlen, hlen₁])]
    have hα' : ta.map (ĝ e g) = ta.map g := by
      refine List.map_congr_left fun a ha => hĝne e g a fun b hb hbε => ?_
      subst hb
      exact (hεout b hbε).2 ha
    have hτ' : tτ.map (Value.mapOptLifetimes (ĝ e g)) = tτ.map (Value.mapOptLifetimes g) := by
      refine List.map_congr_left fun v hv => ?_
      refine Value.mapOptLifetimes_congr (f := ĝ e g) (g := g) rfl v
        fun x hx => hĝne e g (some x) fun b hb hbε => ?_
      cases hb
      exact (hεout x hbε).1 (Values.mem_foldl_allLifetimes hv hx)
    have hγ' : (εs.map some).map (ĝ e g) = e := by
      refine List.ext_getElem (by simp [hel]) fun i h₁ h₂ => ?_
      have hi : i < εs.length := by simpa using h₁
      simp only [List.getElem_map, hĝε e g i hi]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
    rw [hα', hτ', hγ']
  intro k hk
  have hk₀ : k < (T_d.fieldTypes n ta tτ (εs.map some)).length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hk
  have e : ∀ (e : List (Option Lifetime)) (g : Option Lifetime → Option Lifetime)
      (hel : e.length = εs.length)
      (hr : k < (T_d.fieldTypes n (ta.map g) (tτ.map (Value.mapOptLifetimes g)) e).length),
      (T_d.fieldTypes n (ta.map g) (tτ.map (Value.mapOptLifetimes g)) e)[k] =
        (T_d.fieldTypes n ta tτ (εs.map some))[k].mapOptLifetimes (ĝ e g) := by
    intro e g hel hr
    have h1 := List.getElem_map (Value.mapOptLifetimes (ĝ e g))
      (l := T_d.fieldTypes n ta tτ (εs.map some)) (i := k)
      (h := by simpa only [List.length_map] using hk₀)
    exact (List.getElem_of_eq (hfix e g hel) (by simpa only [List.length_map] using hk₀)).symm.trans
      h1
  refine ⟨(T_d.fieldTypes n ta tτ (εs.map some))[k], ĝ e₁ g₁, ĝ e₂ g₂,
    TypeDecl.fieldTypes_wellFormed hD hd hw k hk₀, ?_, e e₁ g₁ hεlen.symm hk,
    e e₂ g₂ (hlen₂.trans hεlen.symm) _⟩
  intro x hx
  rcases hx with rfl | ⟨b, hb, rfl⟩
  · exact heq none (.inl rfl)
  · rcases TypeDecl.mem_lifetimes_fieldTypes hk₀ hb with h | h | ⟨v, hv, hbv⟩
    · have hbε : b ∉ εs := fun hbε => (hεout b hbε).2 h
      rw [hĝne e₁ g₁ (some b) (fun a ha => by cases ha; exact hbε),
        hĝne e₂ g₂ (some b) (fun a ha => by cases ha; exact hbε)]
      refine heq (some b) (.inr ⟨b, ?_, rfl⟩)
      simp only [Value.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
        List.mem_map]
      exact Or.inl ⟨LftVar.ofOpt (some b), ⟨some b, h, rfl⟩, by
        simp [LftVar.ofOpt, LftVar.toFree?]⟩
    · obtain ⟨c, hc, hcb⟩ := List.mem_map.mp h
      cases hcb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      rw [hĝε e₁ g₁ i hi, hĝε e₂ g₂ i hi]
      have hi₁ : i < e₁.length := by omega
      have hi₂ : i < e₂.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
      exact he i hi₁
    · have hbε : b ∉ εs := fun hbε =>
        (hεout b hbε).1 (Values.mem_foldl_allLifetimes hv (Value.lifetimes_subset_allLifetimes v hbv))
      rw [hĝne e₁ g₁ (some b) (fun a ha => by cases ha; exact hbε),
        hĝne e₂ g₂ (some b) (fun a ha => by cases ha; exact hbε)]
      refine heq (some b) (.inr ⟨b, ?_, rfl⟩)
      simp only [Value.lifetimes, Finset.mem_union]
      exact Or.inr (Values.lifetimes_subset_foldl hv hbv)

/-- **Re-pointing on the right through a sealed context**: compose with the relation between
    the two images (`ExtSubtype.of_mapOpt_equiv`). -/
theorem ExtSubtype.repoint_right_seal {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' τ'' : Value}
    (h : ExtSubtype D Δ Γ.seal Α m τ τ') (hr : Γ.Repoint D Δ τ' τ'') :
    ExtSubtype D Δ Γ Α m τ τ'' := by
  obtain ⟨t, g₁, g₂, hw, heq, rfl, rfl⟩ := hr
  exact .transRule h (ExtSubtype.of_mapOpt_equiv hD t hw Γ.seal Α m g₁ g₂ rfl
    (heq.congr (Γ' := Γ.seal) rfl (ExtLftCtx.forbidden_seal Γ).le))

/-- **Re-pointing on the left in a sealed context.** -/
theorem ExtSubtype.repoint_left_seal {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' τ'' : Value}
    (h : ExtSubtype D Δ Γ.seal Α m τ' τ) (hr : Γ.Repoint D Δ τ' τ'') :
    ExtSubtype D Δ Γ.seal Α m τ'' τ := by
  obtain ⟨t, g₁, g₂, hw, heq, rfl, rfl⟩ := hr
  refine .transRule (v₁ := t.mapOptLifetimes g₁) ?_ ?_
  · rw [ExtLftCtx.seal_seal]
    exact ExtSubtype.of_mapOpt_equiv hD t hw Γ.seal Α m g₂ g₁ rfl
      (heq.congr (Γ' := Γ.seal) rfl (ExtLftCtx.forbidden_seal Γ).le).symm
  · rw [ExtLftCtx.seal_seal]
    exact h


/-- A lifetime argument of an ADT template. -/
theorem ExtLftCtx.EquivOn.adt_arg {Γ : ExtLftCtx} {T : String} {ta : List (Option Lifetime)}
    {tτ : List Value} {g₁ g₂ : Option Lifetime → Option Lifetime}
    (h : Γ.EquivOn (Value.adt T (ta.map LftVar.ofOpt) tτ).lifetimes g₁ g₂) {a : Option Lifetime}
    (ha : a ∈ ta) :
    LftEq Γ.ctx (g₁ a) (g₂ a) ∧ Γ.NotForbidden (g₁ a) ∧ Γ.NotForbidden (g₂ a) := by
  rcases a with _ | b
  · exact h none (.inl rfl)
  · refine h (some b) (.inr ⟨b, ?_, rfl⟩)
    simp only [Value.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
      List.mem_map]
    exact Or.inl ⟨LftVar.ofOpt (some b), ⟨some b, ha, rfl⟩, by
      simp [LftVar.ofOpt, LftVar.toFree?]⟩

/-- A type argument of an ADT template. -/
theorem ExtLftCtx.EquivOn.adt_ty {Γ : ExtLftCtx} {T : String} {ta : List (Option Lifetime)}
    {tτ : List Value} {g₁ g₂ : Option Lifetime → Option Lifetime}
    (h : Γ.EquivOn (Value.adt T (ta.map LftVar.ofOpt) tτ).lifetimes g₁ g₂) {v : Value}
    (hv : v ∈ tτ) : Γ.EquivOn v.lifetimes g₁ g₂ :=
  h.mono fun z hz => by
    simp only [Value.lifetimes, Finset.mem_union]
    exact Or.inr (Values.lifetimes_subset_foldl hv hz)

/-! ### One-way weakening -/

/-- `NoForbidden` is antitone in the forbidden lifetimes. -/
theorem ExtLftCtx.noForbidden_mono {Γ₁ Γ₂ : ExtLftCtx} (hF : Γ₂.forbidden ⊆ Γ₁.forbidden)
    {τ : Value} (hτ : Γ₁.NoForbidden τ) : Γ₂.NoForbidden τ := by
  unfold ExtLftCtx.NoForbidden at hτ ⊢
  apply Finset.subset_empty.mp
  intro x hx
  rw [← hτ]
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨h₁, hF h₂⟩

theorem ExtLftCtx.noForbidden_seal {Γ : ExtLftCtx} {τ : Value} (h : Γ.NoForbidden τ) :
    Γ.seal.NoForbidden τ :=
  ExtLftCtx.noForbidden_mono (ExtLftCtx.forbidden_seal Γ).le h

theorem ExtLftCtx.notForbidden_seal {Γ : ExtLftCtx} {α : Option Lifetime}
    (h : Γ.NotForbidden α) : Γ.seal.NotForbidden α :=
  h.mono (ExtLftCtx.forbidden_seal Γ).le

/-- Two contexts with the same lifetime context and forbidden lifetimes have the same sealed
    context. -/
theorem ExtLftCtx.seal_congr {Γ₁ Γ₂ : ExtLftCtx} (hctx : Γ₂.ctx = Γ₁.ctx)
    (hF : Γ₂.forbidden = Γ₁.forbidden) : Γ₂.seal = Γ₁.seal := by
  unfold ExtLftCtx.seal
  rw [hctx, hF]

/-- **One-way context weakening for extended subtyping and forgettability in contexts which may
    bind lifetimes, with re-pointed targets.** The context `Γ'` weakens `Γ`
    (`ExtLftCtx.MonoLeX`); in a regular (or `fnptr`) mode and for forgettability the cone
    condition `ExtLftCtx.Cone Γ Γ'` is also needed (the rules ExtForgettable-MutableBorrow and
    ExtForgettable-Cons-Exists kill and extend a context which may bind lifetimes); in a shared
    mode it is not (the shared rules Shared-Bot, Shared-MutableLoan-Right and
    Shared-ReservedLoan-Activate replace the rules reading forgettability, and every other
    premise context is the conclusion context, a restriction, a split, or a sealed context). The
    enclosing shared-loan set may be re-targeted up to equivalent lifetimes
    (`LftSet.RetargetEq`) and the mode relaxed; in a shared mode, the target may moreover be
    re-pointed (`ExtLftCtx.Repoint`): the rules whose premises relate the target covariantly
    re-point those premises, the others compose in the sealed context with
    `ExtSubtype.of_mapOpt_equiv`. -/
theorem ExtSubtype.mono_gen_rp {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
      (_ : ExtSubtype D Δ Γ Α m τ τ'), D.WellFormed → τ.WellFormed D Δ → τ'.WellFormed D Δ →
      ∀ (Γ' : ExtLftCtx) (Α' : LftSet) (m' : ExtSubtypeMode),
      Γ.MonoLeX Γ' → (m'.IsShared ∨ Γ.Cone Γ') → LftSet.RetargetEq Γ' Α Α' →
      ExtSubtypeMode.Relax Γ'.ctx m m' → ExtSubtypeMode.ModeOk Γ' m' →
      ExtSubtype D Δ Γ' Α' m' τ τ' ∧
        (m'.IsShared → ∀ τ'', Γ'.Repoint D Δ τ' τ'' → ExtSubtype D Δ Γ' Α' m' τ τ'')) ∧
    (∀ {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
      (_ : ExtForgettable D Δ Γ α Α inside τ), D.WellFormed → τ.WellFormed D Δ →
      ∀ (Γ' : ExtLftCtx) (Α' : LftSet),
      Γ.MonoLeX Γ' → Γ.Cone Γ' → LftSet.RetargetEq Γ' Α Α' →
      ExtForgettable D Δ Γ' α Α' inside τ) := by
  refine ⟨@ExtSubtype.recAll D Δ
      (fun Γ Α m τ τ' _ => D.WellFormed → τ.WellFormed D Δ → τ'.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (Α' : LftSet) (m' : ExtSubtypeMode),
        Γ.MonoLeX Γ' → (m'.IsShared ∨ Γ.Cone Γ') → LftSet.RetargetEq Γ' Α Α' →
        ExtSubtypeMode.Relax Γ'.ctx m m' → ExtSubtypeMode.ModeOk Γ' m' →
        ExtSubtype D Δ Γ' Α' m' τ τ' ∧
          (m'.IsShared → ∀ τ'', Γ'.Repoint D Δ τ' τ'' → ExtSubtype D Δ Γ' Α' m' τ τ''))
      (fun Γ m p τ τ' _ => D.WellFormed → τ.WellFormed D Δ → τ'.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (m' : ExtSubtypeMode),
        Γ.MonoLeX Γ' → (m'.IsShared ∨ Γ.Cone Γ') → ExtSubtypeMode.Relax Γ'.ctx m m' →
        ExtSubtypeMode.ModeOk Γ' m' → ExtSubtypeV D Δ Γ' m' p τ τ')
      (fun Γ α Α inside τ _ => D.WellFormed → τ.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (Α' : LftSet),
        Γ.MonoLeX Γ' → Γ.Cone Γ' → LftSet.RetargetEq Γ' Α Α' →
        ExtForgettable D Δ Γ' α Α' inside τ)
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse,
    @ExtForgettable.recAll D Δ
      (fun Γ Α m τ τ' _ => D.WellFormed → τ.WellFormed D Δ → τ'.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (Α' : LftSet) (m' : ExtSubtypeMode),
        Γ.MonoLeX Γ' → (m'.IsShared ∨ Γ.Cone Γ') → LftSet.RetargetEq Γ' Α Α' →
        ExtSubtypeMode.Relax Γ'.ctx m m' → ExtSubtypeMode.ModeOk Γ' m' →
        ExtSubtype D Δ Γ' Α' m' τ τ' ∧
          (m'.IsShared → ∀ τ'', Γ'.Repoint D Δ τ' τ'' → ExtSubtype D Δ Γ' Α' m' τ τ''))
      (fun Γ m p τ τ' _ => D.WellFormed → τ.WellFormed D Δ → τ'.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (m' : ExtSubtypeMode),
        Γ.MonoLeX Γ' → (m'.IsShared ∨ Γ.Cone Γ') → ExtSubtypeMode.Relax Γ'.ctx m m' →
        ExtSubtypeMode.ModeOk Γ' m' → ExtSubtypeV D Δ Γ' m' p τ τ')
      (fun Γ α Α inside τ _ => D.WellFormed → τ.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (Α' : LftSet),
        Γ.MonoLeX Γ' → Γ.Cone Γ' → LftSet.RetargetEq Γ' Α Α' →
        ExtForgettable D Δ Γ' α Α' inside τ)
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ hnf hD _ _ Γ' Α' m' hle _ _ _ _
    refine ⟨.refl he₀ he₁ (hle.noForbidden hnf), fun _ τ'' hrp => ?_⟩
    exact ExtSubtype.repoint_right_seal hD
      (.refl he₀ he₁ (ExtLftCtx.noForbidden_seal (hle.noForbidden hnf))) hrp
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ hD _ _ Γ' Α' m' _ _ _ _ _
    exact ⟨.literalValue he₀ he₁, fun _ τ'' hrp =>
      ExtSubtype.repoint_right_seal hD (.literalValue he₀ he₁) hrp⟩
  case transRule =>
    intro _ _ _ _ _ _ h₀ _ ih₀ ih₁ hD hw hw' Γ' Α' m' hle _ hA hrel hok
    have hok' := hok.mono (ExtLftCtx.forbidden_seal Γ').le
    have hw₁ := h₀.wf_fwd hD hw
    have h₀' := (ih₀ hD hw hw₁ _ _ _ hle.sealed (Or.inr .sealed) hA.sealed hrel hok').1
    have ih₁' := ih₁ hD hw₁ hw' _ _ _ hle.sealed (Or.inr .sealed) hA.sealed hrel hok'
    exact ⟨.transRule h₀' ih₁'.1, fun hsh τ'' hrp => .transRule h₀' (ih₁'.2 hsh τ'' hrp.sealed)⟩
  case mutBorrow =>
    intro _ _ _ _ _ α _ _ _ _ _ he₀ he₁ hge hnf _ _ ihp ihc hD hw hw' Γ' Α' m' hle hc hA hrel _
    rw [he₀, Value.WellFormed.mutBorrow_iff] at hw
    rw [he₁, Value.WellFormed.mutBorrow_iff] at hw'
    rw [← hrel.strict_eq] at ihp ihc
    have hp := (ihp hD hw'.2.1 hw.2.1 _ ∅ _ hle.sealed (Or.inr .sealed) .empty (.refl _)
      (.strict _ _)).1
    have ihc' := ihc hD hw.2.2.1 hw'.2.2.1 _ _ _ hle (hc.imp (·.strict_isShared) id)
      (hA.filterLe hle.1 α) (.refl _) (.strict _ _)
    refine ⟨.mutBorrow he₀ he₁ (hle.1.lftLe hge)
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩ hp ihc'.1, fun hsh τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨β'', p'', c'', rfl, heqβ, hnfβ, hrpp, hrpc⟩ := hrp.mutBorrow_inv
    exact .mutBorrow he₀ rfl (heqβ.2.trans (hle.1.lftLe hge)) ⟨hle.notForbidden hnf.1, hnfβ⟩
      (ExtSubtype.repoint_left_seal hD hp hrpp) (ihc'.2 hsh.strict_isShared c'' hrpc)
  case shrBorrow =>
    intro _ _ _ _ _ _ β _ _ he₀ he₁ hge hnf _ ih hD hw hw' Γ' Α' m' hle _ _ hrel _
    rw [he₀, Value.WellFormed.shrBorrow_iff] at hw
    rw [he₁, Value.WellFormed.shrBorrow_iff] at hw'
    have hnfβ := ExtLftCtx.notForbidden_seal (hle.notForbidden hnf.2)
    refine ⟨.shrBorrow he₀ he₁ (hle.1.lftLe hge)
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩ ?_, fun hsh τ'' hrp => ?_⟩
    · rw [hrel.share_eq β]
      exact (ih hD hw.1 hw'.1 _ _ _ hle.sealed (Or.inr .sealed) .empty (.refl _)
        (.share hnfβ _)).1
    · rw [he₁] at hrp
      obtain ⟨β'', u'', rfl, heqβ, hnfβ'', hrpu⟩ := hrp.shrBorrow_inv
      have hsh' : (m'.share β'').IsShared := by
        rw [hsh.share_eq]
        exact ExtSubtypeMode.isShared_sharedExists β''
      exact .shrBorrow he₀ rfl (heqβ.2.trans (hle.1.lftLe hge))
        ⟨hle.notForbidden hnf.1, hnfβ''⟩
        ((ih hD hw.1 hw'.1 _ _ _ hle.sealed (Or.inr .sealed) .empty
          (hrel.share_equiv hsh heqβ) (.share (ExtLftCtx.notForbidden_seal hnfβ'') _)).2
          hsh' u'' hrpu.sealed)
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle' hnf _ ih hD hw hw' Γ' Α' m' hle _ hA hrel _
    rw [he₀, Value.WellFormed.mutLoan_iff] at hw
    rw [he₁, Value.WellFormed.mutLoan_iff] at hw'
    rw [← hrel.strict_eq] at ih
    have ih' := ih hD hw.1 hw'.1 _ _ _ hle.sealed (Or.inr .sealed) hA.sealed (.refl _)
      (.strict _ _)
    refine ⟨.mutLoan he₀ he₁ (hle.1.lftLe hle') ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩
      ih'.1, fun hsh τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨β'', u'', rfl, heqβ, hnfβ'', hrpu⟩ := hrp.mutLoan_inv
    exact .mutLoan he₀ rfl ((hle.1.lftLe hle').trans heqβ.1) ⟨hle.notForbidden hnf.1, hnfβ''⟩
      (ih'.2 hsh.strict_isShared u'' hrpu.sealed)
  case resBorrow =>
    intro _ _ _ _ _ _ _ β _ _ _ _ _ he₀ he₁ hle' hge hnf _ _ ihp ihf hD hw hw' Γ' Α' m' hle _ hA
      hrel _
    rw [he₀, Value.WellFormed.resBorrow_iff] at hw
    rw [he₁, Value.WellFormed.resBorrow_iff] at hw'
    rw [← hrel.strict_eq] at ihp ihf
    have ihp' := ihp hD hw.2.1 hw'.2.1 _ _ _ hle.sealed (Or.inr .sealed)
      (hA.filterLe hle.1 β).sealed (.refl _) (.strict _ _)
    have hf := (ihf hD hw'.2.2.1 hw.2.2.1 _ ∅ _ hle.sealed (Or.inr .sealed) .empty (.refl _)
      (.strict _ _)).1
    refine ⟨.resBorrow he₀ he₁ (hle.1.lftLe hle') (hle.1.lftLe hge)
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2.1, hle.notForbidden hnf.2.2.1,
        hle.notForbidden hnf.2.2.2⟩ ihp'.1 hf, fun hsh τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨α'', p'', β'', f'', rfl, heqα, hnfα'', heqβ, hnfβ'', hrpp, hrpf⟩ := hrp.resBorrow_inv
    exact .resBorrow he₀ rfl ((hle.1.lftLe hle').trans heqα.1) (heqβ.2.trans (hle.1.lftLe hge))
      ⟨hle.notForbidden hnf.1, hnfα'', hle.notForbidden hnf.2.2.1, hnfβ''⟩
      (ihp'.2 hsh.strict_isShared p'' hrpp.sealed) (ExtSubtype.repoint_left_seal hD hf hrpf)
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hD _ _ Γ' Α' m' hle _ _ hrel _
    exact ⟨.resBorrowActivate he₀ he₁ (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
      (hle.notForbidden hnf), fun _ τ'' hrp => ExtSubtype.repoint_right_seal hD
        (.resBorrowActivate he₀ he₁ (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
          (ExtLftCtx.notForbidden_seal (hle.notForbidden hnf))) hrp⟩
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf hD _ _ Γ' Α' m' hle _ _ _ _
    exact ⟨.resBorrowRight he₀ he₁ ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩,
      fun _ τ'' hrp => ExtSubtype.repoint_right_seal hD
        (.resBorrowRight he₀ he₁ ⟨ExtLftCtx.notForbidden_seal (hle.notForbidden hnf.1),
          ExtLftCtx.notForbidden_seal (hle.notForbidden hnf.2)⟩) hrp⟩
  case resLoan =>
    intro _ _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle' hnf _ _ _ ihp ihc ihf hD hw hw' Γ' Α' m'
      hle hc hA hrel _
    rw [he₀, Value.WellFormed.resLoan_iff] at hw
    rw [he₁, Value.WellFormed.resLoan_iff] at hw'
    rw [← hrel.strict_eq] at ihp ihc ihf
    have hp := (ihp hD hw'.2.2.1 hw.2.2.1 _ ∅ _ hle.sealed (Or.inr .sealed) .empty (.refl _)
      (.strict _ _)).1
    have ihc' := ihc hD hw.2.2.2.1 hw'.2.2.2.1 _ _ _ hle (hc.imp (·.strict_isShared) id)
      (hA.filterLe hle.1 α) (.refl _) (.strict _ _)
    have ihf' := ihf hD hw.2.2.2.2.1 hw'.2.2.2.2.1 _ _ _ hle.sealed (Or.inr .sealed) hA.sealed
      (.refl _) (.strict _ _)
    refine ⟨.resLoan he₀ he₁ (hle.1.lftLe hge) (hle.1.lftLe hle')
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2.1, hle.notForbidden hnf.2.2.1,
        hle.notForbidden hnf.2.2.2⟩ hp ihc'.1 ihf'.1, fun hsh τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨α'', p'', c'', β'', f'', rfl, heqα, hnfα'', heqβ, hnfβ'', hrpp, hrpc, hrpf⟩ :=
      hrp.resLoan_inv
    exact .resLoan he₀ rfl (heqα.2.trans (hle.1.lftLe hge)) ((hle.1.lftLe hle').trans heqβ.1)
      ⟨hle.notForbidden hnf.1, hnfα'', hle.notForbidden hnf.2.2.1, hnfβ''⟩
      (ExtSubtype.repoint_left_seal hD hp hrpp) (ihc'.2 hsh.strict_isShared c'' hrpc)
      (ihf'.2 hsh.strict_isShared f'' hrpf.sealed)
  case resLoanActivate =>
    intro _ _ _ _ _ _ β _ _ _ τ_f _ he₀ he₁ hne hdead hle' hnf hcf _ _ ihF ihf hD hw hw' Γ' Α' m'
      hle hc hA hrel _
    subst he₀ he₁
    rw [Value.WellFormed.resLoan_iff] at hw
    rw [Value.WellFormed.mutLoan_iff] at hw'
    rw [← hrel.strict_eq] at ihf
    have ihf' := ihf hD hw.2.2.2.2.1 hw'.1 _ _ _ hle.sealed (Or.inr .sealed) hA.sealed (.refl _)
      (.strict _ _)
    -- In the shared modes: Shared-ReservedLoan-Activate, then MutableLoan, both sealed.
    have hstep : ExtSubtype D Δ Γ'.seal Α' m' (.mutLoan β τ_f) _ :=
      .mutLoan rfl rfl (hle.1.lftLe hle') ⟨ExtLftCtx.notForbidden_seal (hle.notForbidden hnf.1),
        ExtLftCtx.notForbidden_seal (hle.notForbidden hnf.2)⟩
        (by rw [ExtLftCtx.seal_seal]; exact ihf'.1)
    have hact : m'.IsShared → ExtSubtype D Δ Γ'.seal Α' m' _ (.mutLoan β τ_f) := fun hsh =>
      .sharedResLoanActivate rfl rfl hsh (hle.1.lftDead hdead)
        (ExtLftCtx.notForbidden_seal (hle.notForbidden hnf.1)) hw.1 hcf
    refine ⟨?_, fun hsh τ'' hrp => ExtSubtype.repoint_right_seal hD
      (ExtSubtype.trans_seal (hact hsh) hstep) hrp⟩
    rcases hc with hsh | hcone
    · exact .transRule (hact hsh) hstep
    · exact .resLoanActivate rfl rfl (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
        (hle.1.lftLe hle') ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩ hcf
        (ihF hD (Value.WellFormed.mutBorrow_iff.mpr
          ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1⟩) _ _ hle hcone .empty) ihf'.1
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf hD _ _ Γ' Α' m' hle _ _
      hrel _
    exact ⟨.resLoanDeadRight he₀ he₁ (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
      (hle.notForbidden hnf) (hle.noForbidden hnfp) (hle.noForbidden hnfc) hpc hcf,
      fun _ τ'' hrp => ExtSubtype.repoint_right_seal hD
        (.resLoanDeadRight he₀ he₁ (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
          (ExtLftCtx.notForbidden_seal (hle.notForbidden hnf))
          (ExtLftCtx.noForbidden_seal (hle.noForbidden hnfp))
          (ExtLftCtx.noForbidden_seal (hle.noForbidden hnfc)) hpc hcf) hrp⟩
  case shrLoan =>
    intro _ _ _ _ _ α β _ _ he₀ he₁ hle' hnf _ ih hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀, Value.WellFormed.shrLoan_iff] at hw
    rw [he₁, Value.WellFormed.shrLoan_iff] at hw'
    have hok' := hok.mono (ExtLftCtx.forbidden_restrict Γ' α).le
    refine ⟨.shrLoan he₀ he₁ (hle.1.lftLe hle') ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩
      (ih hD hw.1 hw'.1 _ _ _ (hle.restrict α) (hc.imp_right (·.restrict α))
        ((hA.restrict α).insert β) hrel hok').1, fun hsh τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨β'', u'', rfl, heqβ, hnfβ'', hrpu⟩ := hrp.shrLoan_inv
    exact .shrLoan he₀ rfl ((hle.1.lftLe hle').trans heqβ.1) ⟨hle.notForbidden hnf.1, hnfβ''⟩
      ((ih hD hw.1 hw'.1 _ _ _ (hle.restrict α) (Or.inl hsh)
        ((hA.restrict α).insert_equiv heqβ (hnfβ''.mono (ExtLftCtx.forbidden_restrict Γ' α).le))
        hrel hok').2 hsh u'' (hrpu.restrict α))
  case shrLoanSubsumed =>
    intro _ _ _ v₀ _ α β τ₀ _ he₀ he₁ hne hβ hle' hnf _ ih hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀, Value.WellFormed.shrLoan_iff] at hw
    subst he₁
    have ih' := ih hD hw.1 hw' _ _ _ (hle.restrict α) (hc.imp_right (·.restrict α))
      (hA.restrict α) hrel (hok.mono (ExtLftCtx.forbidden_restrict Γ' α).le)
    have fin : ∀ τ'', ExtSubtype D Δ (Γ'.restrict α) Α' m' τ₀ τ'' →
        ExtSubtype D Δ Γ' Α' m' v₀ τ'' := by
      intro τ'' h
      rcases hA β hβ with hβ' | hdead | ⟨β', hβ', heqβ, hnfβ'⟩
      · exact .shrLoanSubsumed he₀ rfl (hrel.ne_fnptr hne) hβ' (hle.1.lftLe hle')
          ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩ h
      · exact .shrLoanDeadLeft he₀ rfl (hrel.ne_fnptr hne) (hdead.leDead (hle.1.lftLe hle')) h
      · exact .shrLoanSubsumed he₀ rfl (hrel.ne_fnptr hne) hβ' ((hle.1.lftLe hle').trans heqβ.1)
          ⟨hle.notForbidden hnf.1, hnfβ'⟩ h
    exact ⟨fin _ ih'.1, fun hsh τ'' hrp => fin τ'' (ih'.2 hsh τ'' (hrp.restrict α))⟩
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀, Value.WellFormed.box_iff] at hw
    rw [he₁, Value.WellFormed.box_iff] at hw'
    have ih' := ih hD hw hw' _ _ _ hle hc hA hrel hok
    refine ⟨.box he₀ he₁ ih'.1, fun hsh τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨u'', rfl, hrpu⟩ := hrp.box_inv
    exact .box he₀ rfl (ih'.2 hsh u'' hrpu)
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hcp hfn ihF hD hw _ Γ' Α' m' hle hc hA hrel _
    rw [he₀] at hw
    refine ⟨?_, fun hsh τ'' hrp => ExtSubtype.repoint_right_seal hD
      (.sharedBot he₀ he₁ hsh (Compat.symm hcp)) hrp⟩
    rcases hc with hsh | hcone
    · exact .sharedBot he₀ he₁ hsh (Compat.symm hcp)
    · exact .bot he₀ he₁ (ihF hD hw _ _ hle hcone hA) hcp (fun h => hfn (hrel.eq_fnptr h))
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hdead _ ih hD hw hw' Γ' Α' m' hle hc hA hrel _
    rw [he₀, Value.WellFormed.mutLoan_iff] at hw
    subst he₁
    rw [← hrel.strict_eq] at ih
    have ih' := ih hD hw.1 hw' _ _ _ hle (hc.imp (·.strict_isShared) id) hA (.refl _)
      (.strict _ _)
    exact ⟨.mutLoanDeadLeft he₀ rfl (hrel.ne_fnptr hne) (hle.1.lftDead hdead) ih'.1,
      fun hsh τ'' hrp => .mutLoanDeadLeft he₀ rfl (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
        (ih'.2 hsh.strict_isShared τ'' hrp)⟩
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hne hdead _ ih hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀, Value.WellFormed.shrLoan_iff] at hw
    subst he₁
    have ih' := ih hD hw.1 hw' _ _ _ (hle.restrict α) (hc.imp_right (·.restrict α))
      (hA.restrict α) hrel (hok.mono (ExtLftCtx.forbidden_restrict Γ' α).le)
    exact ⟨.shrLoanDeadLeft he₀ rfl (hrel.ne_fnptr hne) (hle.1.lftDead hdead) ih'.1,
      fun hsh τ'' hrp => .shrLoanDeadLeft he₀ rfl (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
        (ih'.2 hsh τ'' (hrp.restrict α))⟩
  case mutLoanRight =>
    intro _ _ _ _ _ α τ₀ τ₁ he₀ he₁ hne hnf _ _ ih ihF hD hw hw' Γ' Α' m' hle hc hA hrel _
    rw [he₀] at hw
    rw [he₁, Value.WellFormed.mutLoan_iff] at hw'
    rw [← hrel.strict_eq] at ih
    have hk := (ih hD hw hw'.1 _ _ _ (hle.sealed.kill .sealed α)
      (Or.inr (ExtLftCtx.Cone.sealed.kill α)) (hA.sealKill α) (.refl _) (.strict _ _)).1
    have hk' : m'.IsShared → ExtSubtype D Δ (Γ'.seal.kill α) Α' .sharedStrict τ₀ τ₁ :=
      fun hsh => by
        rw [← hsh.strict_eq]
        exact hk
    refine ⟨?_, fun hsh τ'' hrp => ExtSubtype.repoint_right_seal hD
      (.sharedMutLoanRight he₀ he₁ hsh (ExtLftCtx.notForbidden_seal (hle.notForbidden hnf))
        (by rw [ExtLftCtx.seal_seal]; exact hk' hsh)) hrp⟩
    rcases hc with hsh | hcone
    · exact .sharedMutLoanRight he₀ he₁ hsh (hle.notForbidden hnf) (hk' hsh)
    · exact .mutLoanRight he₀ he₁ (hrel.ne_fnptr hne) (hle.notForbidden hnf) hk
        (ihF hD hw _ _ hle hcone hA)
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih hD hw hw' Γ' Α' m' hle _ hA hrel _
    rw [he₀] at hw
    rw [he₁, Value.WellFormed.mutLoan_iff] at hw'
    rw [← hrel.strict_eq] at ih
    have ih' := ih hD hw hw'.1 _ _ _ hle.sealed (Or.inr .sealed) hA.sealed (.refl _)
      (.strict _ _)
    refine ⟨.mutLoanSame he₀ he₁ (hle.notForbidden hnf) ih'.1, fun hsh τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨α'', u'', rfl, -, hnfα'', hrpu⟩ := hrp.mutLoan_inv
    exact .mutLoanSame he₀ rfl hnfα'' (ih'.2 hsh.strict_isShared u'' hrpu.sealed)
  case shrLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hnf _ ih hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀] at hw
    rw [he₁, Value.WellFormed.shrLoan_iff] at hw'
    have hok' := hok.mono (ExtLftCtx.forbidden_restrict Γ' α).le
    refine ⟨.shrLoanRight he₀ he₁ (hle.notForbidden hnf)
      (ih hD hw hw'.1 _ _ _ (hle.restrict α) (hc.imp_right (·.restrict α))
        ((hA.restrict α).insert α) hrel hok').1, fun hsh τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨α'', u'', rfl, heqα, hnfα'', hrpu⟩ := hrp.shrLoan_inv
    have h := (ih hD hw hw'.1 _ _ _ (hle.restrict α) (Or.inl hsh)
      ((hA.restrict α).insert_equiv heqα (hnfα''.mono (ExtLftCtx.forbidden_restrict Γ' α).le))
      hrel hok').2 hsh u'' (hrpu.restrict α)
    rw [ExtLftCtx.restrict_congr Γ' heqα] at h
    exact .shrLoanRight he₀ rfl hnfα'' h
  case tuple =>
    intro _ _ _ _ _ τs τs' Γs he₀ he₁ hlen hsplit hlenΓ _ ih hD hw hw' Γ' Α' m' hle hc hA hrel
      hok
    rw [he₀, Value.WellFormed.tuple_iff] at hw
    rw [he₁, Value.WellFormed.tuple_iff] at hw'
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    have hk : ∀ i, i < τs.length → i < (Γ'.splitTarget Γs).length := fun i hi => by
      simp only [ExtLftCtx.splitTarget_length]
      omega
    have ih' := fun i (hi : i < τs.length) =>
      ih i hi hD (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem _)) _ _ _
        (hmono i (by omega)).1 (hc.imp_right (hmono i (by omega)).2)
        (hA.congr (ExtLftCtx.splitTarget_getElem_ctx Γ' Γs i (hk i hi))
          (hsplit'.forbidden_subset i (hk i hi)))
        (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hrel)
        (hok.mono (hsplit'.forbidden_subset i (hk i hi)))
    refine ⟨.tuple he₀ he₁ hlen hsplit' (by simp only [ExtLftCtx.splitTarget_length]; omega)
      (fun i hi => (ih' i hi).1), fun hsh τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨τs'', rfl, hlen'', hrpk⟩ := hrp.tuple_inv
    refine .tuple he₀ rfl (hlen.trans hlen'') hsplit'
      (by simp only [ExtLftCtx.splitTarget_length]; omega) (fun i hi => ?_)
    exact (ih' i hi).2 hsh _ ((hrpk i (by omega)).congr
      (ExtLftCtx.splitTarget_getElem_ctx Γ' Γs i (hk i hi)) (hsplit'.forbidden_subset i (hk i hi)))
  case adt =>
    intro _ _ _ v₀ v₁ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ _ ih hD hw hw' Γ' Α' m'
      hle _ _ hrel _
    rw [he₀, Value.WellFormed.adt_iff] at hw
    rw [he₁, Value.WellFormed.adt_iff] at hw'
    have key : ∀ Γ₂ : ExtLftCtx, Γ₂.ctx = Γ'.ctx → Γ₂.forbidden = Γ'.forbidden →
        ExtSubtype D Δ Γ₂ Α' m' v₀ v₁ := by
      intro Γ₂ hctx hF
      refine .adt he₀ he₁ hd hlenα hlenτ (fun i hi => by rw [hctx]; exact (hcomp i hi).mono hle.1)
        (fun i hi => ⟨(hle.notForbidden (hnfα i hi).1).mono hF.le,
          (hle.notForbidden (hnfα i hi).2).mono hF.le⟩)
        (fun j hj => ⟨ExtLftCtx.noForbidden_mono hF.le (hle.noForbidden (hnfτ j hj).1),
          ExtLftCtx.noForbidden_mono hF.le (hle.noForbidden (hnfτ j hj).2)⟩)
        (fun j hj => ?_)
      rw [ExtLftCtx.seal_congr hctx hF, hrel.strict_eq]
      exact ih j hj hD (hw.2.1 _ (List.getElem_mem hj)) (hw'.2.1 _ (List.getElem_mem _)) _ _
        hle.sealed (Or.inr .sealed) (.refl _) (.extAdtMode _ _ _ _)
    exact ⟨key Γ' rfl rfl, fun _ τ'' hrp => ExtSubtype.repoint_right_seal hD
      (key Γ'.seal rfl (ExtLftCtx.forbidden_seal Γ')) hrp⟩
  case cons =>
    intro _ _ _ _ _ _ _ τs τs' υs υs' Γs he₀ he₁ hlenτ hcp hlenυ hsplit hlenΓ _ ih hD hw hw' Γ'
      Α' m' hle hc hA hrel hok
    rw [he₀, Value.WellFormed.cons_iff] at hw
    rw [he₁, Value.WellFormed.cons_iff] at hw'
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    have hk : ∀ k, k < υs.length → k < (Γ'.splitTarget Γs).length := fun k hk => by
      simp only [ExtLftCtx.splitTarget_length]
      omega
    have ih' := fun k (hk' : k < υs.length) =>
      ih k hk' hD (hw.2.2 _ (List.getElem_mem hk')) (hw'.2.2 _ (List.getElem_mem _)) _ _ _
        (hmono k (by omega)).1 (hc.imp_right (hmono k (by omega)).2)
        (hA.congr (ExtLftCtx.splitTarget_getElem_ctx Γ' Γs k (hk k hk'))
          (hsplit'.forbidden_subset k (hk k hk')))
        (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hrel)
        (hok.mono (hsplit'.forbidden_subset k (hk k hk')))
    refine ⟨.cons he₀ he₁ hlenτ hcp hlenυ hsplit'
      (by simp only [ExtLftCtx.splitTarget_length]; omega) (fun k hk' => (ih' k hk').1),
      fun hsh τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨τs'', υs'', rfl, hlenτ'', hcp'', hlenυ'', hrpk⟩ := hrp.cons_inv hD
    refine .cons he₀ rfl (hlenτ.trans hlenτ'') (fun j hj => .trans (hcp j hj) (hcp'' j (by omega)))
      (hlenυ.trans hlenυ'') hsplit' (by simp only [ExtLftCtx.splitTarget_length]; omega)
      (fun k hk' => ?_)
    exact (ih' k hk').2 hsh _ ((hrpk k (by omega)).congr
      (ExtLftCtx.splitTarget_getElem_ctx Γ' Γs k (hk k hk')) (hsplit'.forbidden_subset k (hk k hk')))
  case consAdt =>
    intro Γ _ _ _ _ _ T_d n _ τs _ υs τf γs Γs he₀ he₁ hd hlenα hlenτ hcp hn hlenγ hsub hnodup
      hnfα hnfτ hf hlenυ hsplit hlenΓ _ ih hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀, Value.WellFormed.cons_iff] at hw
    rw [he₁] at hw'
    have hτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ := by
      subst hf
      exact TypeDecl.fieldTypes_wellFormed hD hd hw'
    obtain ⟨hsplit', hmono⟩ := (hle.withExists_diff γs.toFinset).split hsplit
    have hk : ∀ k, k < υs.length →
        k < ((Γ'.withExists (Γ'.exists \ γs.toFinset)).splitTarget Γs).length := fun k hk => by
      simp only [ExtLftCtx.splitTarget_length]
      omega
    have hFk : ∀ k (h : k < υs.length),
        (((Γ'.withExists (Γ'.exists \ γs.toFinset)).splitTarget Γs)[k]'(hk k h)).forbidden ⊆
          Γ'.forbidden := fun k h =>
      (hsplit'.forbidden_subset k (hk k h)).trans (ExtLftCtx.forbidden_withExists_diff_subset Γ' _)
    have hctxk : ∀ k (h : k < υs.length),
        (((Γ'.withExists (Γ'.exists \ γs.toFinset)).splitTarget Γs)[k]'(hk k h)).ctx = Γ'.ctx :=
      fun k h => ExtLftCtx.splitTarget_getElem_ctx _ _ _ _
    have ih' := fun k (hk₁ : k < υs.length) (hk₂ : k < τf.length) =>
      ih k hk₁ hk₂ hD (hw.2.2 _ (List.getElem_mem hk₁)) (hτf k hk₂) _ _ _ (hmono k (by omega)).1
        (hc.imp_right (fun h => (hmono k (by omega)).2 (h.withExists_diff _)))
        (hA.congr (hctxk k hk₁) (hFk k hk₁))
        (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hrel)
        (hok.mono (hFk k hk₁))
    refine ⟨.consAdt he₀ he₁ hd hlenα hlenτ hcp hn hlenγ (hsub.trans hle.2.1) hnodup
      (fun i hi => hle.notForbidden (hnfα i hi)) (fun j hj => hle.noForbidden (hnfτ j hj)) hf
      hlenυ hsplit' (by simp only [ExtLftCtx.splitTarget_length]; omega)
      (fun k hk₁ hk₂ => (ih' k hk₁ hk₂).1), fun hsh τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨ta, tτ, g₁, g₂, hwt, heqt, rfl, rfl, rfl⟩ := hrp.adt_inv
    subst hf
    have hwt' := Value.WellFormed.adt_iff.mp hwt
    have hlenta : ta.length = T_d.lifetimes.length := by simpa using hlenα
    refine .consAdt he₀ rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun j hj => ?_) hn
      hlenγ (hsub.trans hle.2.1) hnodup (fun i hi => ?_) (fun j hj => ?_) rfl hlenυ hsplit'
      (by simp only [ExtLftCtx.splitTarget_length]; omega) (fun k hk₁ hk₂ => ?_)
    · have hj' : j < tτ.length := by
        rw [hlenτ] at hj
        simpa using hj
      refine .trans (hcp j hj) ?_
      simp only [List.getElem_map]
      exact Compat.mapOpt_pair hD (hwt'.2.1 _ (List.getElem_mem hj')) g₁ g₂
    · have hi' : i < ta.length := by simpa using hi
      simp only [List.getElem_map]
      exact (heqt.adt_arg (List.getElem_mem hi')).2.2
    · have hj' : j < tτ.length := by simpa using hj
      simp only [List.getElem_map]
      exact ((heqt.adt_ty (List.getElem_mem hj')).noForbidden subset_rfl).2
    · have hdisj : ∀ γ ∈ γs,
          (((Γ'.withExists (Γ'.exists \ γs.toFinset)).splitTarget Γs)[k]'(hk k hk₁)).NotForbidden
            (some γ) := by
        intro γ hγ c hc hcF
        cases hc
        have hγΓs : γ ∉ (Γs[k]'(by omega)).exists := fun h => by
          have h' := hsplit.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, h⟩)
          simp only [ExtLftCtx.withExists, Finset.mem_sdiff, List.mem_toFinset] at h'
          exact h'.2 hγ
        rw [ExtLftCtx.splitTarget_getElem] at hcF
        simp only [ExtLftCtx.forbidden, ExtLftCtx.withExists, Finset.mem_union, Finset.mem_sdiff,
          List.mem_toFinset] at hcF
        rcases hcF with h | h | h
        · exact hγΓs h
        · exact hle.2.2.2.2 γ (hsub (List.mem_toFinset.mpr hγ)) h
        · exact h.1.2 hγ
      exact (ih' k hk₁ (by simpa [TypeDecl.fieldTypes] using hk₂)).2 hsh _
        (TypeDecl.fieldTypes_repoint hD hd n hlenta hwt (heqt.congr (hctxk k hk₁) (hFk k hk₁))
          (e₁ := γs.map some) (e₂ := γs.map some) (by simpa using hlenγ) rfl
          (fun i hi => ⟨⟨.refl rfl, .refl rfl⟩,
            by simp only [List.getElem_map]; exact hdisj _ (List.getElem_mem _),
            by simp only [List.getElem_map]; exact hdisj _ (List.getElem_mem _)⟩) k _)
  case adtStruct =>
    intro _ _ _ _ _ _ T_d _ τs τs' υs τf γs Γs he₀ he₁ hd hlenα hctor hlenτ hcp hlenγ hsub hnodup
      hnfα hnfτ hf hlenυ hsplit hlenΓ _ ih hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀] at hw
    rw [he₁, Value.WellFormed.cons_iff] at hw'
    have hτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ := by
      subst hf
      exact TypeDecl.fieldTypes_wellFormed hD hd hw
    obtain ⟨hsplit', hmono⟩ := (hle.withExists_diff γs.toFinset).split hsplit
    have hk : ∀ k, k < υs.length →
        k < ((Γ'.withExists (Γ'.exists \ γs.toFinset)).splitTarget Γs).length := fun k hk => by
      simp only [ExtLftCtx.splitTarget_length]
      omega
    have hFk : ∀ k (h : k < υs.length),
        (((Γ'.withExists (Γ'.exists \ γs.toFinset)).splitTarget Γs)[k]'(hk k h)).forbidden ⊆
          Γ'.forbidden := fun k h =>
      (hsplit'.forbidden_subset k (hk k h)).trans (ExtLftCtx.forbidden_withExists_diff_subset Γ' _)
    have hctxk : ∀ k (h : k < υs.length),
        (((Γ'.withExists (Γ'.exists \ γs.toFinset)).splitTarget Γs)[k]'(hk k h)).ctx = Γ'.ctx :=
      fun k h => ExtLftCtx.splitTarget_getElem_ctx _ _ _ _
    have ih' := fun k (hk₁ : k < υs.length) (hk₂ : k < τf.length) =>
      ih k hk₁ hk₂ hD (hτf k hk₂) (hw'.2.2 _ (List.getElem_mem hk₁)) _ _ _ (hmono k (by omega)).1
        (hc.imp_right (fun h => (hmono k (by omega)).2 (h.withExists_diff _)))
        (hA.congr (hctxk k hk₁) (hFk k hk₁))
        (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hrel)
        (hok.mono (hFk k hk₁))
    refine ⟨.adtStruct he₀ he₁ hd hlenα hctor hlenτ hcp hlenγ (hsub.trans hle.2.1) hnodup
      (fun i hi => hle.notForbidden (hnfα i hi)) (fun j hj => hle.noForbidden (hnfτ j hj)) hf
      hlenυ hsplit' (by simp only [ExtLftCtx.splitTarget_length]; omega)
      (fun k hk₁ hk₂ => (ih' k hk₁ hk₂).1), fun hsh τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨τs'', υs'', rfl, hlenτ'', hcp'', hlenυ'', hrpk⟩ := hrp.cons_inv hD
    refine .adtStruct he₀ rfl hd hlenα hctor (hlenτ.trans hlenτ'')
      (fun j hj => .trans (hcp j hj) (hcp'' j (by omega))) hlenγ (hsub.trans hle.2.1) hnodup
      (fun i hi => hle.notForbidden (hnfα i hi)) (fun j hj => hle.noForbidden (hnfτ j hj)) hf
      (hlenυ''.symm.trans hlenυ) hsplit' (by simp only [ExtLftCtx.splitTarget_length]; omega)
      (fun k hk₁ hk₂ => ?_)
    exact (ih' k (by omega) hk₂).2 hsh _ ((hrpk k (by omega)).congr (hctxk k (by omega))
      (hFk k (by omega)))
  case fnPtr =>
    -- the premises collapse (`ExtSubtype.collapse_fnptr`) along the morphism of
    -- `LftMorph.fnPtr_inst_step`, for the weakening composed with a redirection of `γ` (which
    -- may be a bindable lifetime of `Γ`) to a fresh `γ₁`; the forbidden lifetimes of `Γ` other
    -- than `γ` are fixed, and the fresh choices avoid all of them
    intro Γ _ _ _ _ _ τ_fn τ'_fn γ δ n n' _ C' τs τs' _ _ βs ιs hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen
      hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _ hD _ _ Γ' Α' m' hle _ _ _ _
    suffices key : ∀ Γx : ExtLftCtx, Ctx.Le Γ.ctx Γx.ctx → Γx.forbidden ⊆ Γ.forbidden →
        ExtSubtype D Δ Γx Α' m' τ_fn τ'_fn by
      refine ⟨key Γ' hle.1 hle.2.2.2.1, fun _ τ'' hrp => ?_⟩
      exact ExtSubtype.repoint_right_seal hD
        (key Γ'.seal hle.1 (by rw [ExtLftCtx.forbidden_seal]; exact hle.2.2.2.1)) hrp
    intro Γx hlex hFx
    subst hΓ₁ hΓ₂ hΓ₃
    unfold Value.replaceDead at hv₀ hv₁
    have hsub₃ : ∀ {A A' : Finset Lifetime} (B C : Finset Lifetime), A ⊆ A' →
        A ∪ B ∪ C ⊆ A' ∪ B ∪ C := fun B C hA =>
      Finset.union_subset_union (Finset.union_subset_union hA subset_rfl) subset_rfl
    have hγ₀ : γ ∉ Γ.ctx.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes := fun h =>
      hγ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.consumed)) h)
    set F := Γ.forbidden with hFdef
    have hfr₀ : Fresh n' βs ((Γ.ctx.freshBelow γ).lifetimes ∪ τ_fn.allLifetimes ∪
        τ'_fn.allLifetimes) := Fresh.of_forall hfr.1 hfr.2.1 fun β hβ hmem =>
      hfr.not_mem hβ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.forbidden)) hmem)
    have hβF : ∀ β ∈ βs, β ∉ F := fun β hβ hmem => hfr.not_mem hβ
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right ((Γ.ctx.freshBelow γ).lifetimes) hmem)))
    have hδ₀ : δ ∉ ((Γ.ctx.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪ τ_fn.allLifetimes ∪
        τ'_fn.allLifetimes := fun hmem =>
      hδ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.forbidden)) hmem)
    have hδF : δ ∉ F := fun hmem => hδ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right (((Γ.ctx.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).lifetimes) hmem)))
    -- the redirection `γ ↦ γ₁`
    obtain ⟨γ₁, hγ₁⟩ := Infinite.exists_notMem_finset (Γx.ctx.lifetimes ∪ F ∪ {γ})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hγ₁
    obtain ⟨⟨hγ₁Γ', hγ₁F⟩, hγ₁γ⟩ := hγ₁
    set σ : Lifetime → Lifetime := fun x => if x = γ then γ₁ else x with hσ
    have hm₀ : LftMorph (Option.map σ) Γ.ctx Γx.ctx :=
      LftMorph.redirect hlex (fun h => hγ₀ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
        hγ₁Γ'
    have hστ : ∀ v : Value, γ ∉ v.allLifetimes → v.substLifetimes σ = v := fun v hv =>
      Value.substLifetimes_eq_self (fun x hx => if_neg (fun (he : x = γ) => hv (he ▸ hx)))
    have hστ₀ := hστ τ_fn (fun h => hγ₀ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have hστ₁ := hστ τ'_fn (fun h => hγ₀ (Finset.mem_union_right _ h))
    obtain ⟨γ', δ', βs', σ₂, C₂, C₂', τs₂, τs₂', τ₂, τ₂', hγ', hw₀, hw₁, hfr', hcl', hδ', hm₂,
      hlive', hclι, hsat', hlen₀, hlen₁, hτs', hτs, hτ', hτ, hγ'W, hδ'W, hβ'W, hσ₂Z⟩ :=
      hm₀.fnPtr_inst_step hγ₀ hv₀ hv₁ hfr₀ hC' hδ₀ hιlive hsat (Z := F.erase γ)
        (Finset.notMem_erase γ F) (fun β hβ h => hβF β hβ (Finset.mem_of_mem_erase h))
        (fun h => hδF (Finset.mem_of_mem_erase h)) F
    rw [hστ₀, hστ₁] at hγ' hfr' hδ'
    rw [hστ₀] at hw₀
    rw [hστ₁] at hw₁
    have hγ'F : γ' ∉ F := fun h => hγ'W (Finset.mem_union_right _ h)
    have hδ'F : δ' ∉ F := fun h => hδ'W (Finset.mem_union_right _ h)
    have hβ'F : ∀ β ∈ βs', β ∉ F := fun β hβ h => hβ'W β hβ (Finset.mem_union_right _ h)
    have hsplit₃ : ∀ {x : Lifetime} {A Y B C : Finset Lifetime}, x ∈ A ∪ Y ∪ B ∪ C →
        x ∈ A ∪ B ∪ C ∨ x ∈ Y := fun hmem => by
      rcases Finset.mem_union.mp hmem with h | h
      · rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          · exact Or.inr h
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      · exact Or.inl (Finset.mem_union_right _ h)
    have hY' : Γx.consumed ⊆ F := fun x hx => hFx (Finset.mem_union_right _ hx)
    have hγ'' : γ' ∉ Γx.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes := fun hmem => by
      rcases hsplit₃ (A := Γx.ctx.lifetimes) (Y := Γx.consumed) hmem with h | h
      · exact hγ' h
      · exact hγ'F (hY' h)
    have hfr'' : Fresh n' βs' ((Γx.seal.freshBelow γ').lifetimes ∪ τ_fn.allLifetimes ∪
        τ'_fn.allLifetimes) :=
      Fresh.of_forall hfr'.1 hfr'.2.1 fun β hβ hmem => by
        rcases hsplit₃ (A := (Γx.ctx.freshBelow γ').lifetimes) (Y := Γx.forbidden) hmem with h | h
        · exact hfr'.not_mem hβ h
        · exact hβ'F β hβ (hFx h)
    have hδ'' : δ' ∉ ((Γx.seal.freshBelow γ').extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪ τ_fn.allLifetimes ∪
        τ'_fn.allLifetimes := fun hmem => by
      rcases hsplit₃ (A := ((Γx.ctx.freshBelow γ').extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes) (Y := Γx.forbidden) hmem
        with h | h
      · exact hδ' h
      · exact hδ'F (hFx h)
    have hX₃ : (((Γ.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).exists = ∅ := by
      simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
    have hok₃ : ExtLftCtx.CollapseOk σ₂ (((Γ.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
        (((Γx.seal.freshBelow γ').extend βs'
          (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') := by
      refine ⟨hm₂, by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal], ?_, ?_⟩
      · simp only [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
        exact hFx
      · simp only [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
        intro x hx
        have hxZ : x ∉ F.erase γ := fun h => hx (Finset.mem_of_mem_erase h)
        rcases hσ₂Z x hxZ with h | ⟨y, hy, h⟩
        · rw [h]
          exact fun hmem => hγ'F (hFx hmem)
        · rw [h]
          by_cases hyγ : y = γ
          · simp only [hσ, if_pos hyγ]
            exact fun hmem => hγ₁F (hFx hmem)
          · simp only [hσ, if_neg hyγ]
            exact fun hmem => hy (Finset.mem_erase.mpr ⟨hyγ, hFx hmem⟩)
    refine .fnPtr (ιs := ιs.map σ₂) (ExtLftCtx.noForbidden_mono hFx hnf₀)
      (ExtLftCtx.noForbidden_mono hFx hnf₁) hγ'' rfl hw₀
      hw₁ (by omega) hfr'' hcl' rfl hδ'' rfl (by simp only [List.length_map, hιlen]) hlive'
      (hclι hC) hsat' ?_ ?_
    · intro k hk
      have hk₀ : k < τs.length := by omega
      have hk₁ : k < τs'.length := by omega
      have ih := (hargs k hk₀).collapse_fnptr hX₃ rfl hok₃ ∅
      rw [hτs' k hk₁ (by omega), hτs k hk₀ hk] at ih
      exact ih
    · have ih := hret.collapse_fnptr hX₃ rfl hok₃ ∅
      rw [hτ, hτ'] at ih
      exact ih
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ hne hD _ _ Γ' Α' m' _ _ _ hrel _
    exact ⟨.symbolicElim he₀ he₁ (hrel.ne_fnptr hne), fun _ τ'' hrp =>
      ExtSubtype.repoint_right_seal hD (.symbolicElim he₀ he₁ (hrel.ne_fnptr hne)) hrp⟩
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne _ ih hD _ _ Γ' Α' m' hle hc hA hrel hok
    have h := ExtSubtype.symbolicSubtype he₀ he₁ (hrel.ne_fnptr hne)
      (ih hD (.lit rfl) (.lit rfl) _ _ _ hle hc hA hrel hok).1
    refine ⟨h, fun _ τ'' hrp => ?_⟩
    rw [he₁] at hrp
    rw [hrp.symbolic_eq, ← he₁]
    exact h
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀, Value.WellFormed.ifThenElse_iff] at hw
    rw [he₁, Value.WellFormed.ifThenElse_iff] at hw'
    have ih₀' := ih₀ hD hw.2.1 hw'.2.1 _ _ _ hle hc hA hrel hok
    have ih₁' := ih₁ hD hw.2.2 hw'.2.2 _ _ _ hle hc hA hrel hok
    refine ⟨.ifThenElse he₀ he₁ ih₀'.1 ih₁'.1, fun hsh τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨u₀, u₁, rfl, hr₀, hr₁⟩ := hrp.ifThenElse_inv
    exact .ifThenElse he₀ rfl (ih₀'.2 hsh u₀ hr₀) (ih₁'.2 hsh u₁ hr₁)
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hsh₀ _ ih hD hw hw' Γ' Α' m' hle _ hA hrel hok
    rw [he₀, Value.WellFormed.shrLoan_iff] at hw
    subst he₁
    have ih' := ih hD hw.1 hw' _ _ _ (hle.restrict α) (Or.inl (hrel.isShared hsh₀))
      (hA.restrict α) hrel (hok.mono (ExtLftCtx.forbidden_restrict Γ' α).le)
    exact ⟨.sharedShrLoanLeft he₀ rfl (hrel.isShared hsh₀) ih'.1, fun hsh τ'' hrp =>
      .sharedShrLoanLeft he₀ rfl (hrel.isShared hsh₀) (ih'.2 hsh τ'' (hrp.restrict α))⟩
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hsh₀ hcp hD _ _ Γ' Α' m' _ _ _ hrel _
    exact ⟨.sharedBot he₀ he₁ (hrel.isShared hsh₀) hcp, fun _ τ'' hrp =>
      ExtSubtype.repoint_right_seal hD (.sharedBot he₀ he₁ (hrel.isShared hsh₀) hcp) hrp⟩
  case sharedMutLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hsh₀ hnf _ ih hD hw hw' Γ' Α' m' hle _ hA hrel _
    rw [he₀] at hw
    rw [he₁, Value.WellFormed.mutLoan_iff] at hw'
    have hk := (ih hD hw hw'.1 _ _ _ (hle.sealed.kill .sealed α)
      (Or.inr (ExtLftCtx.Cone.sealed.kill α)) (hA.sealKill α) (.refl _)
      (.strict _ .sharedStrict)).1
    exact ⟨.sharedMutLoanRight he₀ he₁ (hrel.isShared hsh₀) (hle.notForbidden hnf) hk,
      fun _ τ'' hrp => ExtSubtype.repoint_right_seal hD
        (.sharedMutLoanRight he₀ he₁ (hrel.isShared hsh₀)
          (ExtLftCtx.notForbidden_seal (hle.notForbidden hnf))
          (by rw [ExtLftCtx.seal_seal]; exact hk)) hrp⟩
  case sharedResLoan =>
    intro _ _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hsh₀ hge hle' hnf hp _ _ ihc ihf hD hw hw' Γ' Α'
      m' hle _ hA hrel _
    rw [he₀, Value.WellFormed.resLoan_iff] at hw
    rw [he₁, Value.WellFormed.resLoan_iff] at hw'
    have ihc' := ihc hD hw.2.2.2.1 hw'.2.2.2.1 _ _ _ hle
      (Or.inl ExtSubtypeMode.isShared_sharedStrict) (hA.filterLe hle.1 α) (.refl _)
      (.strict _ .sharedStrict)
    have ihf' := ihf hD hw.2.2.2.2.1 hw'.2.2.2.2.1 _ _ _ hle.sealed (Or.inr .sealed) hA.sealed
      (.refl _) (.strict _ .sharedStrict)
    refine ⟨.sharedResLoan he₀ he₁ (hrel.isShared hsh₀) (hle.1.lftLe hge) (hle.1.lftLe hle')
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2.1, hle.notForbidden hnf.2.2.1,
        hle.notForbidden hnf.2.2.2⟩ hp ihc'.1 ihf'.1, fun _ τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨α'', p'', c'', β'', f'', rfl, heqα, hnfα'', heqβ, hnfβ'', hrpp, hrpc, hrpf⟩ :=
      hrp.resLoan_inv
    exact .sharedResLoan he₀ rfl (hrel.isShared hsh₀) (heqα.2.trans (hle.1.lftLe hge))
      ((hle.1.lftLe hle').trans heqβ.1)
      ⟨hle.notForbidden hnf.1, hnfα'', hle.notForbidden hnf.2.2.1, hnfβ''⟩
      (.trans hp (hrpp.compat hD)) (ihc'.2 ExtSubtypeMode.isShared_sharedStrict c'' hrpc)
      (ihf'.2 ExtSubtypeMode.isShared_sharedStrict f'' hrpf.sealed)
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh₀ hdead hnf hpc hcf hD _ _ Γ' Α' m' hle _ _ hrel _
    exact ⟨.sharedResLoanActivate he₀ he₁ (hrel.isShared hsh₀) (hle.1.lftDead hdead)
      (hle.notForbidden hnf) hpc hcf, fun _ τ'' hrp => ExtSubtype.repoint_right_seal hD
        (.sharedResLoanActivate he₀ he₁ (hrel.isShared hsh₀) (hle.1.lftDead hdead)
          (ExtLftCtx.notForbidden_seal (hle.notForbidden hnf)) hpc hcf) hrp⟩
  case mutBorrowExists =>
    intro Γ _ _ _ _ _ α β _ _ _ _ he₀ he₁ hmρ hge hnf hcp _ ihc hD hw hw' Γ' Α' m' hle _ hA hrel
      hok
    rw [he₀, Value.WellFormed.mutBorrow_iff] at hw
    rw [he₁, Value.WellFormed.mutBorrow_iff] at hw'
    subst hmρ
    obtain ⟨ρ', rfl, -⟩ := hrel.of_sharedExists
    have hshc : ∀ b, ((ExtSubtypeMode.sharedExists ρ').cross Γ'.ctx b).IsShared := fun b =>
      (ExtSubtypeMode.isShared_sharedExists ρ').cross_isShared Γ'.ctx b
    refine ⟨.mutBorrowExists he₀ he₁ rfl (hle.1.lftLe hge)
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩ hcp
      (ihc hD hw.2.2.1 hw'.2.2.1 _ _ _ hle (Or.inl (hshc β)) (hA.filterLe hle.1 α)
        (hrel.cross_mono hle.1 β) (hok.cross (hle.notForbidden hnf.2) _)).1,
      fun _ τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨β'', p'', c'', rfl, heqβ, hnfβ'', hrpp, hrpc⟩ := hrp.mutBorrow_inv
    exact .mutBorrowExists he₀ rfl rfl (heqβ.2.trans (hle.1.lftLe hge))
      ⟨hle.notForbidden hnf.1, hnfβ''⟩ (.trans hcp (hrpp.compat hD))
      ((ihc hD hw.2.2.1 hw'.2.2.1 _ _ _ hle (Or.inl (hshc β'')) (hA.filterLe hle.1 α)
        ((hrel.cross_mono hle.1 β).trans (ExtSubtypeMode.Relax.cross_equiv _ heqβ))
        (hok.cross hnfβ'' _)).2 (hshc β'') c'' hrpc)
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle' hnf _ ih hD hw hw' Γ' Α' m' hle _ hA hrel hok
    rw [he₀, Value.WellFormed.mutLoan_iff] at hw
    rw [he₁, Value.WellFormed.mutLoan_iff] at hw'
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    have ih' := ih hD hw.1 hw'.1 _ _ _ hle.sealed (Or.inr .sealed) hA.sealed (.refl _)
      (.strict _ .sharedStrict)
    refine ⟨.sharedMutLoanExists he₀ he₁ rfl (.trans heq.2 (hle.1.lftLe hle'))
      ⟨hle.notForbidden hnf.1, hok ρ' rfl, hle.notForbidden hnf.2.2⟩ ih'.1, fun _ τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨β'', u'', rfl, heqβ, hnfβ'', hrpu⟩ := hrp.mutLoan_inv
    exact .sharedMutLoanExists he₀ rfl rfl ((heq.2.trans (hle.1.lftLe hle')).trans heqβ.1)
      ⟨hle.notForbidden hnf.1, hok ρ' rfl, hnfβ''⟩
      (ih'.2 ExtSubtypeMode.isShared_sharedStrict u'' hrpu.sealed)
  case sharedResLoanExists =>
    intro Γ _ _ _ _ _ α α' _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hle' hnf hcp _ _ ihc ihf hD hw hw' Γ'
      Α' m' hle _ hA hrel hok
    rw [he₀, Value.WellFormed.resLoan_iff] at hw
    rw [he₁, Value.WellFormed.resLoan_iff] at hw'
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    have hshc : ∀ b, ((ExtSubtypeMode.sharedExists ρ').cross Γ'.ctx b).IsShared := fun b =>
      (ExtSubtypeMode.isShared_sharedExists ρ').cross_isShared Γ'.ctx b
    have ihf' := ihf hD hw.2.2.2.2.1 hw'.2.2.2.2.1 _ _ _ hle.sealed (Or.inr .sealed) hA.sealed
      (.refl _) (.strict _ .sharedStrict)
    refine ⟨.sharedResLoanExists he₀ he₁ rfl (hle.1.lftLe hge) (.trans heq.2 (hle.1.lftLe hle'))
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2.1, hok ρ' rfl,
        hle.notForbidden hnf.2.2.2.1, hle.notForbidden hnf.2.2.2.2⟩ hcp
      (ihc hD hw.2.2.2.1 hw'.2.2.2.1 _ _ _ hle (Or.inl (hshc α')) (hA.filterLe hle.1 α)
        (hrel.cross_mono hle.1 α') (hok.cross (hle.notForbidden hnf.2.1) _)).1 ihf'.1,
      fun _ τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨α'', p'', c'', β'', f'', rfl, heqα, hnfα'', heqβ, hnfβ'', hrpp, hrpc, hrpf⟩ :=
      hrp.resLoan_inv
    exact .sharedResLoanExists he₀ rfl rfl (heqα.2.trans (hle.1.lftLe hge))
      ((heq.2.trans (hle.1.lftLe hle')).trans heqβ.1)
      ⟨hle.notForbidden hnf.1, hnfα'', hok ρ' rfl, hle.notForbidden hnf.2.2.2.1, hnfβ''⟩
      (.trans hcp (hrpp.compat hD))
      ((ihc hD hw.2.2.2.1 hw'.2.2.2.1 _ _ _ hle (Or.inl (hshc α'')) (hA.filterLe hle.1 α)
        ((hrel.cross_mono hle.1 α').trans (ExtSubtypeMode.Relax.cross_equiv _ heqα))
        (hok.cross hnfα'' _)).2 (hshc α'') c'' hrpc)
      (ihf'.2 ExtSubtypeMode.isShared_sharedStrict f'' hrpf.sealed)
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle' hge hnf hcp hcf hD _ _ Γ' Α' m' hle _ _
      hrel hok
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    refine ⟨.sharedResBorrowExists he₀ he₁ rfl (.trans heq.2 (hle.1.lftLe hle')) (hle.1.lftLe hge)
      ⟨hle.notForbidden hnf.1, hok ρ' rfl, hle.notForbidden hnf.2.2.1,
        hle.notForbidden hnf.2.2.2.1, hle.notForbidden hnf.2.2.2.2⟩ hcp hcf, fun _ τ'' hrp => ?_⟩
    rw [he₁] at hrp
    obtain ⟨α'', p'', β'', f'', rfl, heqα, hnfα'', heqβ, hnfβ'', hrpp, hrpf⟩ := hrp.resBorrow_inv
    exact .sharedResBorrowExists he₀ rfl rfl ((heq.2.trans (hle.1.lftLe hle')).trans heqα.1)
      (heqβ.2.trans (hle.1.lftLe hge))
      ⟨hle.notForbidden hnf.1, hok ρ' rfl, hnfα'', hle.notForbidden hnf.2.2.2.1, hnfβ''⟩
      (.trans hcp (hrpp.compat hD)) (.trans hcf (hrpf.compat hD))
  case sharedAdtStructView =>
    intro Γ _ _ v₀ v₁ ρ T T_d αs τs _ he₀ he₁ hmρ hd hctor hsv hlenα hlenτ hnfα hnfτ hnfρ hf hD hw _
      Γ' Α' m' hle _ _ hrel hok
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    have key : ∀ Γ₂ : ExtLftCtx, Γ₂.ctx = Γ'.ctx → Γ₂.forbidden = Γ'.forbidden →
        ExtSubtype D Δ Γ₂ Α' (.sharedExists ρ') v₀ v₁ := by
      intro Γ₂ hctx hF
      have hnf₂ : ∀ {a : Option Lifetime}, Γ.NotForbidden a → Γ₂.NotForbidden a :=
        fun h => (hle.notForbidden h).mono hF.le
      have hno₂ : ∀ {v : Value}, Γ.NoForbidden v → Γ₂.NoForbidden v :=
        fun h => ExtLftCtx.noForbidden_mono hF.le (hle.noForbidden h)
      have hρ' : Γ₂.NotForbidden ρ' := (hok ρ' rfl).mono hF.le
      by_cases hρ : ρ' = ρ
      · subst hρ
        exact .sharedAdtStructView he₀ he₁ rfl hd hctor hsv hlenα hlenτ
          (fun i hi => hnf₂ (hnfα i hi)) (fun j hj => hno₂ (hnfτ j hj)) (hnf₂ hnfρ) hf
      · -- relaxed mode: the view at `ρ'^?`, then the field types re-anchored at `ρ^?`
        -- (`TypeDecl.fieldTypes_extSubtype_reanchor`), composed in the sealed context
        subst he₀ he₁ hf
        have hFs : Γ₂.seal.forbidden ⊆ Γ₂.forbidden := (ExtLftCtx.forbidden_seal Γ₂).le
        have hnfτ' : ∀ j (hj : j < τs.length), Γ₂.seal.NoForbidden τs[j] :=
          fun j hj => ExtLftCtx.noForbidden_seal (hno₂ (hnfτ j hj))
        refine .transRule (v₁ := .cons T 0 τs (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ')))
          ?_ ?_
        · exact .sharedAdtStructView rfl rfl rfl hd hctor hsv hlenα hlenτ
            (fun i hi => (hnf₂ (hnfα i hi)).mono hFs) hnfτ' (hρ'.mono hFs) rfl
        · refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
            (by simp only [TypeDecl.fieldTypes, List.length_map])
            (ExtLftCtx.split_replicate (Γ := Γ₂.seal) rfl
              (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ')).length) (by simp) (fun k hk => ?_)
          simp only [List.getElem_replicate]
          exact TypeDecl.fieldTypes_extSubtype_reanchor (Γ := Γ₂.seal) hD rfl Α' _ hd 0 hlenα hw
            ⟨by rw [ExtLftCtx.seal, hctx]; exact heq.2, by rw [ExtLftCtx.seal, hctx]; exact heq.1⟩
            (fun a ha => by
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
              exact (hnf₂ (hnfα i hi)).mono hFs)
            (fun v hv => by
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
              exact hnfτ' j hj)
            ((hnf₂ hnfρ).mono hFs) (hρ'.mono hFs) k hk
    exact ⟨key Γ' rfl rfl, fun _ τ'' hrp => ExtSubtype.repoint_right_seal hD
      (key Γ'.seal rfl (ExtLftCtx.forbidden_seal Γ')) hrp⟩
  case sharedConsAdtView =>
    intro _ _ _ _ v₁ ρ T T_d n αs' τs τs' υs τf Γs he₀ he₁ hmρ hd hn hlenα hlenτ hcp hnfα hnfτ
      hnfρ hf hlenυ hsplit hlenΓ _ ih hD hw hw' Γ' Α' m' hle _ hA hrel hok
    rw [he₀, Value.WellFormed.cons_iff] at hw
    have hw'₀ := hw'
    rw [he₁] at hw'
    have hτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ := by
      subst hf
      exact TypeDecl.fieldTypes_wellFormed hD hd hw'
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    have hsh : (ExtSubtypeMode.sharedExists ρ').IsShared := ExtSubtypeMode.isShared_sharedExists ρ'
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    have hk : ∀ k, k < υs.length → k < (Γ'.splitTarget Γs).length := fun k hk => by
      simp only [ExtLftCtx.splitTarget_length]
      omega
    have ih' := fun k (hk₁ : k < υs.length) (hk₂ : k < τf.length) =>
      ih k hk₁ hk₂ hD (hw.2.2 _ (List.getElem_mem hk₁)) (hτf k hk₂) _ _ _ (hmono k (by omega)).1
        (Or.inl hsh)
        (hA.congr (ExtLftCtx.splitTarget_getElem_ctx Γ' Γs k (hk k hk₁))
          (hsplit'.forbidden_subset k (hk k hk₁)))
        (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hrel)
        (hok.mono (hsplit'.forbidden_subset k (hk k hk₁)))
    -- the target re-pointed (in particular, the relaxed mode re-anchors the existential
    -- lifetimes of the fields at `ρ'^?`): each field is re-pointed in its split component
    have gen : ∀ τ'', Γ'.Repoint D Δ v₁ τ'' →
        ExtSubtype D Δ Γ' Α' (.sharedExists ρ') (.cons T n τs υs) τ'' := by
      intro τ'' hrp
      rw [he₁] at hrp
      obtain ⟨ta, tτ, g₁, g₂, hwt, heqt, rfl, rfl, rfl⟩ := hrp.adt_inv
      subst hf
      have hwt' := Value.WellFormed.adt_iff.mp hwt
      have hlenta : ta.length = T_d.lifetimes.length := by simpa using hlenα
      refine .sharedConsAdtView rfl rfl rfl hd hn (by simpa using hlenα) (by simpa using hlenτ)
        (fun j hj => ?_) (fun i hi => ?_) (fun j hj => ?_) (hok ρ' rfl) rfl hlenυ hsplit'
        (by simp only [ExtLftCtx.splitTarget_length]; omega) (fun k hk₁ hk₂ => ?_)
      · have hj' : j < tτ.length := by
          rw [hlenτ] at hj
          simpa using hj
        refine .trans (hcp j hj) ?_
        simp only [List.getElem_map]
        exact Compat.mapOpt_pair hD (hwt'.2.1 _ (List.getElem_mem hj')) g₁ g₂
      · have hi' : i < ta.length := by simpa using hi
        simp only [List.getElem_map]
        exact (heqt.adt_arg (List.getElem_mem hi')).2.2
      · have hj' : j < tτ.length := by simpa using hj
        simp only [List.getElem_map]
        exact ((heqt.adt_ty (List.getElem_mem hj')).noForbidden subset_rfl).2
      · have hctx := ExtLftCtx.splitTarget_getElem_ctx Γ' Γs k (hk k hk₁)
        have hF := hsplit'.forbidden_subset k (hk k hk₁)
        exact (ih' k hk₁ (by simpa [TypeDecl.fieldTypes] using hk₂)).2 hsh _
          (TypeDecl.fieldTypes_repoint hD hd n hlenta hwt (heqt.congr hctx hF)
            (e₁ := T_d.existsArgs n ρ) (e₂ := T_d.existsArgs n ρ')
            (by simp [TypeDecl.existsArgs]) (by simp [TypeDecl.existsArgs])
            (fun i hi => by
              simp only [TypeDecl.existsArgs, List.getElem_replicate]
              exact ⟨by rw [hctx]; exact heq, (hle.notForbidden hnfρ).mono hF,
                (hok ρ' rfl).mono hF⟩) k _)
    have hnfadt : Γ'.NoForbidden v₁ := by
      rw [he₁]
      exact ExtLftCtx.noForbidden_adt (fun i hi => hle.notForbidden (hnfα i hi))
        (fun j hj => hle.noForbidden (hnfτ j hj))
    rw [he₀]
    exact ⟨gen v₁ (ExtLftCtx.Repoint.refl hw'₀ hnfadt), fun _ τ'' hrp => gen τ'' hrp⟩
  case covariant =>
    intro _ _ _ _ _ ih hD hw hw' Γ' m' hle hc hrel hok
    exact .covariant (ih hD hw hw' _ _ _ hle hc .empty hrel hok).1
  case contravariant =>
    intro _ _ _ _ _ ih hD hw hw' Γ' m' hle hc hrel hok
    exact .contravariant (ih hD hw' hw _ _ _ hle hc .empty hrel hok).1
  case invariant =>
    intro _ _ _ _ _ _ ih₁ ih₂ hD hw hw' Γ' m' hle hc hrel hok
    exact .invariant (ih₁ hD hw hw' _ _ _ hle hc .empty hrel hok).1
      (ih₂ hD hw' hw _ _ _ hle hc .empty hrel hok).1
  case fVar =>
    intro _ _ _ _ _ _ hv htv _ _ Γ' Α' _ _ _
    exact .var hv htv
  case fBox =>
    intro _ _ _ _ _ _ hv _ ih hD hw Γ' Α' hle hc hA
    rw [hv, Value.WellFormed.box_iff] at hw
    exact .box hv (ih hD hw _ _ hle hc hA)
  case fLit =>
    intro _ _ _ _ _ _ hv _ _ Γ' Α' _ _ _
    exact .lit hv
  case fShrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf _ _ Γ' Α' hle _ _
    exact .shrBorrow hv (hle.noForbidden hnf)
  case fBot =>
    intro _ _ _ _ _ _ hv _ _ Γ' Α' _ _ _
    exact .bot hv
  case fFnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf _ _ Γ' Α' hle _ _
    exact .fnPtr hv (hle.noForbidden hnf)
  case fTuple =>
    intro _ _ _ _ _ _ Γs hv hsplit hlenΓ _ ih hD hw Γ' Α' hle hc hA
    rw [hv, Value.WellFormed.tuple_iff] at hw
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    refine .tuple hv hsplit' (by simp only [ExtLftCtx.splitTarget_length]; omega)
      (fun i hi => ?_)
    exact ih i hi hD (hw _ (List.getElem_mem hi)) _ _ (hmono i (by omega)).1
      ((hmono i (by omega)).2 hc)
      (hA.congr (ExtLftCtx.splitTarget_getElem_ctx _ _ _ _) (hsplit'.forbidden_subset i _))
  case fMutLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih hD hw Γ' Α' hle _ hA
    rw [hv, Value.WellFormed.mutLoan_iff] at hw
    exact .mutLoan hv (hle.notForbidden hnf) (ih hD hw.1 _ _ hle.sealed .sealed hA.sealed)
      (hor.imp_right (fun hd => hle.1.lftDead hd))
  case fShrLoan =>
    intro _ _ _ _ _ β _ hv hnf _ hor ih hD hw Γ' Α' hle hc hA
    rw [hv, Value.WellFormed.shrLoan_iff] at hw
    refine .shrLoan hv (hle.notForbidden hnf)
      (ih hD hw.1 _ _ (hle.restrict β) (hc.restrict β) ((hA.restrict β).insert β)) ?_
    rcases hor with h | h | ⟨γ, hγ, hnfγ, hβγ⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (hle.1.lftDead h))
    · rcases hA γ hγ with hγ' | hdead | ⟨γ', hγ', heqγ, hnfγ'⟩
      · exact Or.inr (Or.inr ⟨γ, hγ', hle.notForbidden hnfγ, hle.1.lftLe hβγ⟩)
      · exact Or.inr (Or.inl (hdead.leDead (hle.1.lftLe hβγ)))
      · exact Or.inr (Or.inr ⟨γ', hγ', hnfγ', (hle.1.lftLe hβγ).trans heqγ.1⟩)
  case fMutBorrow =>
    intro _ _ _ _ _ β _ _ hv hnf _ _ ihs ihf hD hw Γ' Α' hle hc hA
    rw [hv, Value.WellFormed.mutBorrow_iff] at hw
    exact .mutBorrow hv (hle.notForbidden hnf)
      (ihs hD hw.2.2.1 hw.2.1 _ _ _ (hle.kill hc β) (Or.inr (hc.kill β)) .empty (.refl _)
        (.regular _)).1
      (ihf hD hw.2.2.1 _ _ hle hc (hA.filterLe hle.1 β))
  case fResBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih hD hw Γ' Α' hle hc hA
    rw [hv, Value.WellFormed.resBorrow_iff] at hw
    exact .resBorrow hv (ih hD (Value.WellFormed.mutBorrow_iff.mpr
      ⟨Compat.symm hw.1, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩) _ _ hle hc hA)
  case fResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ih₁ ih₂ hD hw Γ' Α' hle hc hA
    rw [hv, Value.WellFormed.resLoan_iff] at hw
    exact .resLoan hv
      (ih₁ hD (Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1⟩)
        _ _ hle hc hA)
      (ih₂ hD (Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩) _ _ hle hc hA)
  case fAdt =>
    intro _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hnfα hnfτ hlft _ ih hD hw Γ' Α' hle _ _
    rw [hv, Value.WellFormed.adt_iff] at hw
    obtain ⟨T_d', hd', αs'', hlen, hcomp, hnf', hcons⟩ := hlft
    exact .adt hv hd hlenα hlenτ (fun i hi => hle.notForbidden (hnfα i hi))
      (fun j hj => hle.noForbidden (hnfτ j hj))
      ⟨T_d', hd', αs'', hlen, fun i hi => (hcomp i hi).mono hle.1,
        fun i hi => hle.notForbidden (hnf' i hi), fun c hc => hle.1.lftLe (hcons c hc)⟩
      (fun j hj hf => ih j hj hf hD (hw.2.1 _ (List.getElem_mem hj)) _ _ hle.sealed .sealed
        .empty)
  case fCons =>
    intro _ _ _ _ _ _ _ _ _ _ Γs hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih hD hw Γ' Α' hle hc hA
    rw [hv, Value.WellFormed.cons_iff] at hw
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    refine .cons hv hd hlenτ hn hlenυ hsplit' (by simp only [ExtLftCtx.splitTarget_length]; omega)
      (fun k hk => ?_)
    exact ih k hk hD (hw.2.2 _ (List.getElem_mem hk)) _ _ (hmono k (by omega)).1
      ((hmono k (by omega)).2 hc)
      (hA.congr (ExtLftCtx.splitTarget_getElem_ctx _ _ _ _) (hsplit'.forbidden_subset k _))
  case fConsExists =>
    intro _ _ α _ _ _ _ _ _ _ _ γs Γs hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ hsplit hlenΓ _ ih
      hD hw Γ' Α' hle hc hA
    rw [hv, Value.WellFormed.cons_iff] at hw
    subst hΓ
    obtain ⟨hle₁, hc₁⟩ := hle.extendC_diff (α := α) hc hsub
    obtain ⟨hsplit', hmono⟩ := hle₁.split hsplit
    refine .consExists hv hd hlenτ hn hlenυ hlenγ (hsub.trans hle.2.1) hnodup rfl hsplit'
      (by simp only [ExtLftCtx.splitTarget_length]; omega) (fun k hk => ?_)
    have hk' : k < (((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC
        (LftOptConstraint.leEach α γs)).splitTarget Γs).length := by
      simp only [ExtLftCtx.splitTarget_length]
      omega
    exact ih k hk hD (hw.2.2 _ (List.getElem_mem hk)) _ _ (hmono k (by omega)).1
      ((hmono k (by omega)).2 hc₁)
      (hA.mono (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact Ctx.Le.self_extend_nil _ _)
        ((hsplit'.forbidden_subset k hk').trans ((ExtLftCtx.forbidden_extendC_subset _ _).trans
          (ExtLftCtx.forbidden_withExists_diff_subset Γ' _))))
  case fStruct =>
    intro _ _ _ _ _ _ _ _ _ τf Γs hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ _ ih hD hw
      Γ' Α' hle hc hA
    rw [hv] at hw
    have hτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ := by
      subst hf
      exact TypeDecl.fieldTypes_wellFormed hD hd hw
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    refine .struct hv hd hlenα hlenτ hone hnoex (fun i hi => hle.notForbidden (hnfα i hi))
      (fun j hj => hle.noForbidden (hnfτ j hj)) hf hsplit'
      (by simp only [ExtLftCtx.splitTarget_length]; omega) (fun k hk hk' => ?_)
    have hk₀ : k < Γs.length := by simpa using hk
    exact ih k hk₀ hk' hD (hτf k hk') _ _ (hmono k hk₀).1 ((hmono k hk₀).2 hc)
      (hA.congr (ExtLftCtx.splitTarget_getElem_ctx _ _ _ _) (hsplit'.forbidden_subset k hk))
  case fSymbolic =>
    intro _ _ _ _ _ _ _ hv _ _ Γ' Α' _ _ _
    exact .symbolic hv
  case fIfThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ hD hw Γ' Α' hle hc hA
    rw [hv, Value.WellFormed.ifThenElse_iff] at hw
    exact .ifThenElse hv (ih₀ hD hw.2.1 _ _ hle hc hA) (ih₁ hD hw.2.2 _ _ hle hc hA)

/-- **One-way context weakening for extended subtyping and forgettability in contexts which may
    bind lifetimes** (`ExtSubtype.mono_gen_rp` without re-pointing). The context `Γ'` weakens
    `Γ` (`ExtLftCtx.MonoLeX`); in a regular (or `fnptr`) mode and for forgettability the cone
    condition `ExtLftCtx.Cone Γ Γ'` is also needed. As for `ExtSubtype.mono_all`, the enclosing
    shared-loan set may be retargeted and the mode relaxed. -/
theorem ExtSubtype.mono_gen {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
      (_ : ExtSubtype D Δ Γ Α m τ τ'), D.WellFormed → τ.WellFormed D Δ → τ'.WellFormed D Δ →
      ∀ (Γ' : ExtLftCtx) (Α' : LftSet) (m' : ExtSubtypeMode),
      Γ.MonoLeX Γ' → (m'.IsShared ∨ Γ.Cone Γ') → LftSet.Retarget Γ'.ctx Α Α' →
      ExtSubtypeMode.Relax Γ'.ctx m m' → ExtSubtypeMode.ModeOk Γ' m' →
      ExtSubtype D Δ Γ' Α' m' τ τ') ∧
    (∀ {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
      (_ : ExtForgettable D Δ Γ α Α inside τ), D.WellFormed → τ.WellFormed D Δ →
      ∀ (Γ' : ExtLftCtx) (Α' : LftSet),
      Γ.MonoLeX Γ' → Γ.Cone Γ' → LftSet.Retarget Γ'.ctx Α Α' →
      ExtForgettable D Δ Γ' α Α' inside τ) :=
  ⟨fun h hD hw hw' Γ' Α' m' hle hc hA hrel hok =>
    (ExtSubtype.mono_gen_rp.1 h hD hw hw' Γ' Α' m' hle hc (.of_retarget hA) hrel hok).1,
   fun h hD hw Γ' Α' hle hc hA =>
    ExtSubtype.mono_gen_rp.2 h hD hw Γ' Α' hle hc (.of_retarget hA)⟩

end BorrowCheck.BC

end
