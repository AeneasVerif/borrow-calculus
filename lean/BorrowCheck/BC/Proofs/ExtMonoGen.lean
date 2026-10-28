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
    bind more lifetimes, and it consumes and forbids at most the lifetimes `Γ` does.
    Proof-only. -/
def ExtLftCtx.MonoLeX (Γ Γ' : ExtLftCtx) : Prop :=
  Ctx.Le Γ.ctx Γ'.ctx ∧ Γ.exists ⊆ Γ'.exists ∧ Γ'.consumed ⊆ Γ.consumed ∧
    Γ'.forbidden ⊆ Γ.forbidden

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
  hα.mono h.2.2.2

theorem noForbidden (h : Γ.MonoLeX Γ') {τ : Value} (hτ : Γ.NoForbidden τ) :
    Γ'.NoForbidden τ := by
  unfold ExtLftCtx.NoForbidden at hτ ⊢
  apply Finset.subset_empty.mp
  intro x hx
  rw [← hτ]
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨h₁, h.2.2.2 h₂⟩

theorem sealed (h : Γ.MonoLeX Γ') : Γ.seal.MonoLeX Γ'.seal := by
  refine ⟨h.1, Finset.empty_subset _, h.2.2.2, ?_⟩
  rw [ExtLftCtx.forbidden_seal, ExtLftCtx.forbidden_seal]
  exact h.2.2.2

theorem restrict (h : Γ.MonoLeX Γ') (α : Option Lifetime) :
    (Γ.restrict α).MonoLeX (Γ'.restrict α) := by
  refine ⟨h.1, ?_, ?_, ?_⟩
  · intro x hx
    simp only [ExtLftCtx.restrict, Finset.mem_filter] at hx ⊢
    exact ⟨h.2.1 hx.1, h.1.lftLe hx.2⟩
  · intro x hx
    simp only [ExtLftCtx.restrict, Finset.mem_union, Finset.mem_filter] at hx ⊢
    rcases hx with hx | ⟨hx, hnle⟩
    · exact Or.inl (h.2.2.1 hx)
    · have hf : x ∈ Γ.forbidden :=
        h.2.2.2 (Finset.mem_union_left _ hx)
      rcases Finset.mem_union.mp hf with hf | hf
      · exact Or.inr ⟨hf, fun hle => hnle (h.1.lftLe hle)⟩
      · exact Or.inl hf
  · rw [ExtLftCtx.forbidden_restrict, ExtLftCtx.forbidden_restrict]
    exact h.2.2.2

theorem withExists_diff (h : Γ.MonoLeX Γ') (s : Finset Lifetime) :
    (Γ.withExists (Γ.exists \ s)).MonoLeX (Γ'.withExists (Γ'.exists \ s)) := by
  refine ⟨h.1, Finset.sdiff_subset_sdiff h.2.1 subset_rfl, h.2.2.1, ?_⟩
  intro x hx
  simp only [ExtLftCtx.forbidden, ExtLftCtx.withExists, Finset.mem_union, Finset.mem_sdiff]
    at hx ⊢
  rcases hx with ⟨hx, hs⟩ | hx
  · rcases Finset.mem_union.mp (h.2.2.2 (Finset.mem_union_left _ hx)) with hf | hf
    · exact Or.inl ⟨hf, hs⟩
    · exact Or.inr hf
  · exact Or.inr (h.2.2.1 hx)

theorem kill (h : Γ.MonoLeX Γ') (hc : Γ.Cone Γ') (α : Option Lifetime) :
    (Γ.kill α).MonoLeX (Γ'.kill α) := by
  refine ⟨h.1.kill α, ?_, h.2.2.1, ?_⟩
  · intro x hx
    simp only [ExtLftCtx.kill, Finset.mem_inter] at hx ⊢
    exact ⟨h.2.1 hx.1, hc.kill_live α hx.1 hx.2⟩
  · intro x hx
    simp only [ExtLftCtx.forbidden, ExtLftCtx.kill, Finset.mem_union, Finset.mem_inter]
      at hx ⊢
    rcases hx with ⟨hx, hl⟩ | hx
    · rcases Finset.mem_union.mp (h.2.2.2 (Finset.mem_union_left _ hx)) with hf | hf
      · exact Or.inl ⟨hf, (h.1.kill α).live_of hl⟩
      · exact Or.inr hf
    · exact Or.inr (h.2.2.1 hx)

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
  refine ⟨⟨hle, ?_, h.2.2.1, ?_⟩, ?_⟩
  · intro x hx
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists, Finset.mem_inter,
      Finset.mem_sdiff] at hx ⊢
    exact ⟨⟨h.2.1 hx.1.1, hx.1.2⟩, LftCtx.cone_extend_live h.1 hγ hc hx.1.1 hx.2⟩
  · intro x hx
    simp only [ExtLftCtx.forbidden, ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists,
      Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx ⊢
    rcases hx with ⟨⟨hx, hs⟩, hl⟩ | hx
    · rcases Finset.mem_union.mp (h.2.2.2 (Finset.mem_union_left _ hx)) with hf | hf
      · exact Or.inl ⟨⟨hf, hs⟩, hle.live_of hl⟩
      · exact Or.inr hf
    · exact Or.inr (h.2.2.1 hx)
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
    refine ⟨by rw [hc₀]; exact h.1, subset_rfl, ?_, ?_⟩
    · intro x hx
      rw [hcons]
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (h.2.2.1 hx)
      · obtain ⟨hx, hnk⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp (h.2.2.2 (Finset.mem_union_left _ hx)) with hf | hf
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hf, hnk⟩)
        · exact Finset.mem_union_left _ hf
    · intro x hx
      simp only [ExtLftCtx.forbidden, Finset.mem_union, Finset.mem_sdiff] at hx
      have hx' : x ∈ Γ'.forbidden := by
        rcases hx with hx | hx | ⟨hx, -⟩
        · exact Finset.mem_union_left _ (h.2.1 (hsub ⟨k, hk⟩ hx))
        · exact Finset.mem_union_right _ hx
        · exact Finset.mem_union_left _ hx
      have hf := h.2.2.2 hx'
      simp only [ExtLftCtx.forbidden, Finset.mem_union, hcons, Finset.mem_sdiff] at hf ⊢
      by_cases hk' : x ∈ Γs[k].exists
      · exact Or.inl hk'
      · rcases hf with hf | hf
        · exact Or.inr (Or.inr ⟨hf, hk'⟩)
        · exact Or.inr (Or.inl hf)
  · have hc₀ := hs.1 ⟨k, hk⟩
    simp only [Fin.getElem_fin] at hc₀
    rw [ExtLftCtx.splitTarget_getElem]
    exact hc.mono_exists (hsub ⟨k, hk⟩) hc₀ rfl rfl

end ExtLftCtx.MonoLeX

/-! ### One-way weakening -/

/-- **One-way context weakening for extended subtyping and forgettability in contexts which may
    bind lifetimes.** The context `Γ'` weakens `Γ` (`ExtLftCtx.MonoLeX`); in a regular (or
    `fnptr`) mode and for forgettability the cone condition `ExtLftCtx.Cone Γ Γ'` is also needed
    (the rules ExtForgettable-MutableBorrow and ExtForgettable-Cons-Exists kill and extend a
    context which may bind lifetimes); in a shared mode it is not (the shared rules
    Shared-Bot, Shared-MutableLoan-Right and Shared-ReservedLoan-Activate replace the rules
    reading forgettability, and every other premise context is the conclusion context, a
    restriction, a split, or a sealed context). As for `ExtSubtype.mono_all`, the enclosing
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
      ExtForgettable D Δ Γ' α Α' inside τ) := by
  refine ⟨@ExtSubtype.recAll D Δ
      (fun Γ Α m τ τ' _ => D.WellFormed → τ.WellFormed D Δ → τ'.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (Α' : LftSet) (m' : ExtSubtypeMode),
        Γ.MonoLeX Γ' → (m'.IsShared ∨ Γ.Cone Γ') → LftSet.Retarget Γ'.ctx Α Α' →
        ExtSubtypeMode.Relax Γ'.ctx m m' → ExtSubtypeMode.ModeOk Γ' m' →
        ExtSubtype D Δ Γ' Α' m' τ τ')
      (fun Γ m p τ τ' _ => D.WellFormed → τ.WellFormed D Δ → τ'.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (m' : ExtSubtypeMode),
        Γ.MonoLeX Γ' → (m'.IsShared ∨ Γ.Cone Γ') → ExtSubtypeMode.Relax Γ'.ctx m m' →
        ExtSubtypeMode.ModeOk Γ' m' → ExtSubtypeV D Δ Γ' m' p τ τ')
      (fun Γ α Α inside τ _ => D.WellFormed → τ.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (Α' : LftSet),
        Γ.MonoLeX Γ' → Γ.Cone Γ' → LftSet.Retarget Γ'.ctx Α Α' →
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
        Γ.MonoLeX Γ' → (m'.IsShared ∨ Γ.Cone Γ') → LftSet.Retarget Γ'.ctx Α Α' →
        ExtSubtypeMode.Relax Γ'.ctx m m' → ExtSubtypeMode.ModeOk Γ' m' →
        ExtSubtype D Δ Γ' Α' m' τ τ')
      (fun Γ m p τ τ' _ => D.WellFormed → τ.WellFormed D Δ → τ'.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (m' : ExtSubtypeMode),
        Γ.MonoLeX Γ' → (m'.IsShared ∨ Γ.Cone Γ') → ExtSubtypeMode.Relax Γ'.ctx m m' →
        ExtSubtypeMode.ModeOk Γ' m' → ExtSubtypeV D Δ Γ' m' p τ τ')
      (fun Γ α Α inside τ _ => D.WellFormed → τ.WellFormed D Δ →
        ∀ (Γ' : ExtLftCtx) (Α' : LftSet),
        Γ.MonoLeX Γ' → Γ.Cone Γ' → LftSet.Retarget Γ'.ctx Α Α' →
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
    intro _ _ _ _ _ _ he₀ he₁ hnf _ _ _ Γ' Α' m' hle _ _ _ _
    exact .refl he₀ he₁ (hle.noForbidden hnf)
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _ Γ' Α' m' _ _ _ _ _
    exact .literalValue he₀ he₁
  case transRule =>
    intro _ _ _ _ _ _ h₀ _ ih₀ ih₁ hD hw hw' Γ' Α' m' hle _ hA hrel hok
    have hok' := hok.mono (ExtLftCtx.forbidden_seal Γ').le
    have hw₁ := h₀.wf_fwd hD hw
    exact .transRule (ih₀ hD hw hw₁ _ _ _ hle.sealed (Or.inr .sealed) hA hrel hok')
      (ih₁ hD hw₁ hw' _ _ _ hle.sealed (Or.inr .sealed) hA hrel hok')
  case mutBorrow =>
    intro _ _ _ _ _ α _ _ _ _ _ he₀ he₁ hge hnf _ _ ihp ihc hD hw hw' Γ' Α' m' hle hc hA hrel _
    rw [he₀, Value.WellFormed.mutBorrow_iff] at hw
    rw [he₁, Value.WellFormed.mutBorrow_iff] at hw'
    rw [← hrel.strict_eq] at ihp ihc
    exact .mutBorrow he₀ he₁ (hle.1.lftLe hge) ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩
      (ihp hD hw'.2.1 hw.2.1 _ _ _ hle.sealed (Or.inr .sealed) .empty (.refl _) (.strict _ _))
      (ihc hD hw.2.2.1 hw'.2.2.1 _ _ _ hle (hc.imp (·.strict_isShared) id)
        (hA.filterLe hle.1 α) (.refl _) (.strict _ _))
  case shrBorrow =>
    intro _ _ _ _ _ _ β _ _ he₀ he₁ hge hnf _ ih hD hw hw' Γ' Α' m' hle _ _ hrel _
    rw [he₀, Value.WellFormed.shrBorrow_iff] at hw
    rw [he₁, Value.WellFormed.shrBorrow_iff] at hw'
    have hnfβ := (hle.notForbidden hnf.2).mono (ExtLftCtx.forbidden_seal Γ').le
    refine .shrBorrow he₀ he₁ (hle.1.lftLe hge)
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩ ?_
    rw [hrel.share_eq β]
    exact ih hD hw.1 hw'.1 _ _ _ hle.sealed (Or.inr .sealed) .empty (.refl _) (.share hnfβ _)
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle' hnf _ ih hD hw hw' Γ' Α' m' hle _ hA hrel _
    rw [he₀, Value.WellFormed.mutLoan_iff] at hw
    rw [he₁, Value.WellFormed.mutLoan_iff] at hw'
    rw [← hrel.strict_eq] at ih
    exact .mutLoan he₀ he₁ (hle.1.lftLe hle') ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩
      (ih hD hw.1 hw'.1 _ _ _ hle.sealed (Or.inr .sealed) hA (.refl _) (.strict _ _))
  case resBorrow =>
    intro _ _ _ _ _ _ _ β _ _ _ _ _ he₀ he₁ hle' hge hnf _ _ ihp ihf hD hw hw' Γ' Α' m' hle _ hA
      hrel _
    rw [he₀, Value.WellFormed.resBorrow_iff] at hw
    rw [he₁, Value.WellFormed.resBorrow_iff] at hw'
    rw [← hrel.strict_eq] at ihp ihf
    exact .resBorrow he₀ he₁ (hle.1.lftLe hle') (hle.1.lftLe hge)
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2.1, hle.notForbidden hnf.2.2.1,
        hle.notForbidden hnf.2.2.2⟩
      (ihp hD hw.2.1 hw'.2.1 _ _ _ hle.sealed (Or.inr .sealed) (hA.filterLe hle.1 β) (.refl _)
        (.strict _ _))
      (ihf hD hw'.2.2.1 hw.2.2.1 _ _ _ hle.sealed (Or.inr .sealed) .empty (.refl _)
        (.strict _ _))
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf _ _ _ Γ' Α' m' hle _ _ hrel _
    exact .resBorrowActivate he₀ he₁ (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
      (hle.notForbidden hnf)
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf _ _ _ Γ' Α' m' hle _ _ _ _
    exact .resBorrowRight he₀ he₁ ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩
  case resLoan =>
    intro _ _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle' hnf _ _ _ ihp ihc ihf hD hw hw' Γ' Α' m'
      hle hc hA hrel _
    rw [he₀, Value.WellFormed.resLoan_iff] at hw
    rw [he₁, Value.WellFormed.resLoan_iff] at hw'
    rw [← hrel.strict_eq] at ihp ihc ihf
    exact .resLoan he₀ he₁ (hle.1.lftLe hge) (hle.1.lftLe hle')
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2.1, hle.notForbidden hnf.2.2.1,
        hle.notForbidden hnf.2.2.2⟩
      (ihp hD hw'.2.2.1 hw.2.2.1 _ _ _ hle.sealed (Or.inr .sealed) .empty (.refl _)
        (.strict _ _))
      (ihc hD hw.2.2.2.1 hw'.2.2.2.1 _ _ _ hle (hc.imp (·.strict_isShared) id)
        (hA.filterLe hle.1 α) (.refl _) (.strict _ _))
      (ihf hD hw.2.2.2.2.1 hw'.2.2.2.2.1 _ _ _ hle.sealed (Or.inr .sealed) hA (.refl _)
        (.strict _ _))
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hcf _ ihF hD hw _ Γ' Α' m' hle hc _ hrel _
    rw [he₀, Value.WellFormed.resLoan_iff] at hw
    rcases hc with hsh | hcone
    · exact .sharedResLoanActivate he₀ he₁ hsh (hle.1.lftDead hdead) (hle.notForbidden hnf)
        hw.1 hcf
    · exact .resLoanActivate he₀ he₁ (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
        (hle.notForbidden hnf) hcf
        (ihF hD (Value.WellFormed.mutBorrow_iff.mpr
          ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1⟩) _ _ hle hcone .empty)
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf _ _ _ Γ' Α' m' hle _ _
      hrel _
    exact .resLoanDeadRight he₀ he₁ (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
      (hle.notForbidden hnf) (hle.noForbidden hnfp) (hle.noForbidden hnfc) hpc hcf
  case shrLoan =>
    intro _ _ _ _ _ α β _ _ he₀ he₁ hle' hnf _ ih hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀, Value.WellFormed.shrLoan_iff] at hw
    rw [he₁, Value.WellFormed.shrLoan_iff] at hw'
    exact .shrLoan he₀ he₁ (hle.1.lftLe hle') ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩
      (ih hD hw.1 hw'.1 _ _ _ (hle.restrict α) (hc.imp_right (·.restrict α)) (hA.insert β) hrel
        (hok.mono (ExtLftCtx.forbidden_restrict Γ' α).le))
  case shrLoanSubsumed =>
    intro _ _ _ _ _ α β _ _ he₀ he₁ hne hβ hle' hnf _ ih hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀, Value.WellFormed.shrLoan_iff] at hw
    rw [he₁] at hw'
    have ih' := ih hD hw.1 hw' _ _ _ (hle.restrict α) (hc.imp_right (·.restrict α)) hA hrel
      (hok.mono (ExtLftCtx.forbidden_restrict Γ' α).le)
    rcases hA β hβ with hβ' | hdead
    · exact .shrLoanSubsumed he₀ he₁ (hrel.ne_fnptr hne) hβ' (hle.1.lftLe hle')
        ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩ ih'
    · exact .shrLoanDeadLeft he₀ he₁ (hrel.ne_fnptr hne) (hdead.leDead (hle.1.lftLe hle')) ih'
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀, Value.WellFormed.box_iff] at hw
    rw [he₁, Value.WellFormed.box_iff] at hw'
    exact .box he₀ he₁ (ih hD hw hw' _ _ _ hle hc hA hrel hok)
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hcp hfn ihF hD hw _ Γ' Α' m' hle hc hA hrel _
    rw [he₀] at hw
    rcases hc with hsh | hcone
    · exact .sharedBot he₀ he₁ hsh (Compat.symm hcp)
    · exact .bot he₀ he₁ (ihF hD hw _ _ hle hcone hA) hcp (fun h => hfn (hrel.eq_fnptr h))
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hdead _ ih hD hw hw' Γ' Α' m' hle hc hA hrel _
    rw [he₀, Value.WellFormed.mutLoan_iff] at hw
    rw [he₁] at hw'
    rw [← hrel.strict_eq] at ih
    exact .mutLoanDeadLeft he₀ he₁ (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
      (ih hD hw.1 hw' _ _ _ hle (hc.imp (·.strict_isShared) id) hA (.refl _) (.strict _ _))
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hne hdead _ ih hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀, Value.WellFormed.shrLoan_iff] at hw
    rw [he₁] at hw'
    exact .shrLoanDeadLeft he₀ he₁ (hrel.ne_fnptr hne) (hle.1.lftDead hdead)
      (ih hD hw.1 hw' _ _ _ (hle.restrict α) (hc.imp_right (·.restrict α)) hA hrel
        (hok.mono (ExtLftCtx.forbidden_restrict Γ' α).le))
  case mutLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hne hnf _ _ ih ihF hD hw hw' Γ' Α' m' hle hc hA hrel _
    rw [he₀] at hw
    rw [he₁, Value.WellFormed.mutLoan_iff] at hw'
    rw [← hrel.strict_eq] at ih
    have hk := ih hD hw hw'.1 _ _ _ (hle.sealed.kill .sealed α)
      (Or.inr (ExtLftCtx.Cone.sealed.kill α)) (hA.kill α) (.refl _) (.strict _ _)
    rcases hc with hsh | hcone
    · rw [hsh.strict_eq] at hk
      exact .sharedMutLoanRight he₀ he₁ hsh (hle.notForbidden hnf) hk
    · exact .mutLoanRight he₀ he₁ (hrel.ne_fnptr hne) (hle.notForbidden hnf) hk
        (ihF hD hw _ _ hle hcone hA)
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih hD hw hw' Γ' Α' m' hle _ hA hrel _
    rw [he₀] at hw
    rw [he₁, Value.WellFormed.mutLoan_iff] at hw'
    rw [← hrel.strict_eq] at ih
    exact .mutLoanSame he₀ he₁ (hle.notForbidden hnf)
      (ih hD hw hw'.1 _ _ _ hle.sealed (Or.inr .sealed) hA (.refl _) (.strict _ _))
  case shrLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hnf _ ih hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀] at hw
    rw [he₁, Value.WellFormed.shrLoan_iff] at hw'
    exact .shrLoanRight he₀ he₁ (hle.notForbidden hnf)
      (ih hD hw hw'.1 _ _ _ (hle.restrict α) (hc.imp_right (·.restrict α)) (hA.insert α) hrel
        (hok.mono (ExtLftCtx.forbidden_restrict Γ' α).le))
  case tuple =>
    intro _ _ _ _ _ _ _ Γs he₀ he₁ hlen hsplit hlenΓ _ ih hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀, Value.WellFormed.tuple_iff] at hw
    rw [he₁, Value.WellFormed.tuple_iff] at hw'
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    refine .tuple he₀ he₁ hlen hsplit' (by simp only [ExtLftCtx.splitTarget_length]; omega)
      (fun i hi => ?_)
    exact ih i hi hD (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem _)) _ _ _
      (hmono i (by omega)).1 (hc.imp_right (hmono i (by omega)).2)
      (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hA)
      (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hrel)
      (hok.mono (hsplit'.forbidden_subset i (by simp only [ExtLftCtx.splitTarget_length]; omega)))
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ _ ih hD hw hw' Γ' Α' m'
      hle _ _ hrel _
    rw [he₀, Value.WellFormed.adt_iff] at hw
    rw [he₁, Value.WellFormed.adt_iff] at hw'
    refine .adt he₀ he₁ hd hlenα hlenτ (fun i hi => (hcomp i hi).mono hle.1)
      (fun i hi => ⟨hle.notForbidden (hnfα i hi).1, hle.notForbidden (hnfα i hi).2⟩)
      (fun j hj => ⟨hle.noForbidden (hnfτ j hj).1, hle.noForbidden (hnfτ j hj).2⟩)
      (fun j hj => ?_)
    rw [hrel.strict_eq]
    exact ih j hj hD (hw.2.1 _ (List.getElem_mem hj)) (hw'.2.1 _ (List.getElem_mem _)) _ _
      hle.sealed (Or.inr .sealed) (.refl _) (.extAdtMode _ _ _ _)
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ Γs he₀ he₁ hlenτ hcp hlenυ hsplit hlenΓ _ ih hD hw hw' Γ' Α' m'
      hle hc hA hrel hok
    rw [he₀, Value.WellFormed.cons_iff] at hw
    rw [he₁, Value.WellFormed.cons_iff] at hw'
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    refine .cons he₀ he₁ hlenτ hcp hlenυ hsplit'
      (by simp only [ExtLftCtx.splitTarget_length]; omega) (fun k hk => ?_)
    exact ih k hk hD (hw.2.2 _ (List.getElem_mem hk)) (hw'.2.2 _ (List.getElem_mem _)) _ _ _
      (hmono k (by omega)).1 (hc.imp_right (hmono k (by omega)).2)
      (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hA)
      (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hrel)
      (hok.mono (hsplit'.forbidden_subset k (by simp only [ExtLftCtx.splitTarget_length]; omega)))
  case consAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ τf γs Γs he₀ he₁ hd hlenα hlenτ hcp hn hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀, Value.WellFormed.cons_iff] at hw
    rw [he₁] at hw'
    have hτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ := by
      subst hf
      exact TypeDecl.fieldTypes_wellFormed hD hd hw'
    obtain ⟨hsplit', hmono⟩ := (hle.withExists_diff γs.toFinset).split hsplit
    refine .consAdt he₀ he₁ hd hlenα hlenτ hcp hn hlenγ (hsub.trans hle.2.1) hnodup
      (fun i hi => hle.notForbidden (hnfα i hi)) (fun j hj => hle.noForbidden (hnfτ j hj)) hf
      hlenυ hsplit' (by simp only [ExtLftCtx.splitTarget_length]; omega) (fun k hk hk' => ?_)
    exact ih k hk hk' hD (hw.2.2 _ (List.getElem_mem hk)) (hτf k hk') _ _ _
      (hmono k (by omega)).1
      (hc.imp_right (fun h => (hmono k (by omega)).2 (h.withExists_diff _)))
      (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hA)
      (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hrel)
      (hok.mono ((hsplit'.forbidden_subset k (by simp only [ExtLftCtx.splitTarget_length]; omega)).trans
        (ExtLftCtx.forbidden_withExists_diff_subset Γ' _)))
  case adtStruct =>
    intro _ _ _ _ _ _ _ _ _ _ _ τf γs Γs he₀ he₁ hd hlenα hctor hlenτ hcp hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀] at hw
    rw [he₁, Value.WellFormed.cons_iff] at hw'
    have hτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ := by
      subst hf
      exact TypeDecl.fieldTypes_wellFormed hD hd hw
    obtain ⟨hsplit', hmono⟩ := (hle.withExists_diff γs.toFinset).split hsplit
    refine .adtStruct he₀ he₁ hd hlenα hctor hlenτ hcp hlenγ (hsub.trans hle.2.1) hnodup
      (fun i hi => hle.notForbidden (hnfα i hi)) (fun j hj => hle.noForbidden (hnfτ j hj)) hf
      hlenυ hsplit' (by simp only [ExtLftCtx.splitTarget_length]; omega) (fun k hk hk' => ?_)
    exact ih k hk hk' hD (hτf k hk') (hw'.2.2 _ (List.getElem_mem hk)) _ _ _
      (hmono k (by omega)).1
      (hc.imp_right (fun h => (hmono k (by omega)).2 (h.withExists_diff _)))
      (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hA)
      (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hrel)
      (hok.mono ((hsplit'.forbidden_subset k (by simp only [ExtLftCtx.splitTarget_length]; omega)).trans
        (ExtLftCtx.forbidden_withExists_diff_subset Γ' _)))
  case fnPtr =>
    -- the premises collapse (`ExtSubtype.collapse_fnptr`) along the morphism of
    -- `LftMorph.fnPtr_inst_step`, for the weakening composed with a redirection of `γ` (which
    -- may be a bindable lifetime of `Γ`) to a fresh `γ₁`; the forbidden lifetimes of `Γ` other
    -- than `γ` are fixed, and the fresh choices avoid all of them
    intro Γ _ _ _ _ _ τ_fn τ'_fn γ δ n n' _ C' τs τs' _ _ βs ιs hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen
      hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _ _ _ _ Γ' _ _ hle _ _ _ _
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
    obtain ⟨γ₁, hγ₁⟩ := Infinite.exists_notMem_finset (Γ'.ctx.lifetimes ∪ F ∪ {γ})
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hγ₁
    obtain ⟨⟨hγ₁Γ', hγ₁F⟩, hγ₁γ⟩ := hγ₁
    set σ : Lifetime → Lifetime := fun x => if x = γ then γ₁ else x with hσ
    have hm₀ : LftMorph (Option.map σ) Γ.ctx Γ'.ctx :=
      LftMorph.redirect hle.1 (fun h => hγ₀ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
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
    have hY' : Γ'.consumed ⊆ F := fun x hx => hle.2.2.2 (Finset.mem_union_right _ hx)
    have hγ'' : γ' ∉ Γ'.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes := fun hmem => by
      rcases hsplit₃ (A := Γ'.ctx.lifetimes) (Y := Γ'.consumed) hmem with h | h
      · exact hγ' h
      · exact hγ'F (hY' h)
    have hfr'' : Fresh n' βs' ((Γ'.seal.freshBelow γ').lifetimes ∪ τ_fn.allLifetimes ∪
        τ'_fn.allLifetimes) :=
      Fresh.of_forall hfr'.1 hfr'.2.1 fun β hβ hmem => by
        rcases hsplit₃ (A := (Γ'.ctx.freshBelow γ').lifetimes) (Y := Γ'.forbidden) hmem with h | h
        · exact hfr'.not_mem hβ h
        · exact hβ'F β hβ (hle.2.2.2 h)
    have hδ'' : δ' ∉ ((Γ'.seal.freshBelow γ').extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪ τ_fn.allLifetimes ∪
        τ'_fn.allLifetimes := fun hmem => by
      rcases hsplit₃ (A := ((Γ'.ctx.freshBelow γ').extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes) (Y := Γ'.forbidden) hmem
        with h | h
      · exact hδ' h
      · exact hδ'F (hle.2.2.2 h)
    have hX₃ : (((Γ.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).exists = ∅ := by
      simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
    have hok₃ : ExtLftCtx.CollapseOk σ₂ (((Γ.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
        (((Γ'.seal.freshBelow γ').extend βs'
          (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') := by
      refine ⟨hm₂, by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal], ?_, ?_⟩
      · simp only [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
        exact hle.2.2.2
      · simp only [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
        intro x hx
        have hxZ : x ∉ F.erase γ := fun h => hx (Finset.mem_of_mem_erase h)
        rcases hσ₂Z x hxZ with h | ⟨y, hy, h⟩
        · rw [h]
          exact fun hmem => hγ'F (hle.2.2.2 hmem)
        · rw [h]
          by_cases hyγ : y = γ
          · simp only [hσ, if_pos hyγ]
            exact fun hmem => hγ₁F (hle.2.2.2 hmem)
          · simp only [hσ, if_neg hyγ]
            exact fun hmem => hy (Finset.mem_erase.mpr ⟨hyγ, hle.2.2.2 hmem⟩)
    refine .fnPtr (ιs := ιs.map σ₂) (hle.noForbidden hnf₀) (hle.noForbidden hnf₁) hγ'' rfl hw₀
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
    intro _ _ _ _ _ _ _ he₀ he₁ hne _ _ _ Γ' Α' m' _ _ _ hrel _
    exact .symbolicElim he₀ he₁ (hrel.ne_fnptr hne)
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne _ ih hD _ _ Γ' Α' m' hle hc hA hrel hok
    exact .symbolicSubtype he₀ he₁ (hrel.ne_fnptr hne)
      (ih hD (.lit rfl) (.lit rfl) _ _ _ hle hc hA hrel hok)
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hD hw hw' Γ' Α' m' hle hc hA hrel hok
    rw [he₀, Value.WellFormed.ifThenElse_iff] at hw
    rw [he₁, Value.WellFormed.ifThenElse_iff] at hw'
    exact .ifThenElse he₀ he₁ (ih₀ hD hw.2.1 hw'.2.1 _ _ _ hle hc hA hrel hok)
      (ih₁ hD hw.2.2 hw'.2.2 _ _ _ hle hc hA hrel hok)
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hsh _ ih hD hw hw' Γ' Α' m' hle _ hA hrel hok
    rw [he₀, Value.WellFormed.shrLoan_iff] at hw
    rw [he₁] at hw'
    exact .sharedShrLoanLeft he₀ he₁ (hrel.isShared hsh)
      (ih hD hw.1 hw' _ _ _ (hle.restrict α) (Or.inl (hrel.isShared hsh)) hA hrel
        (hok.mono (ExtLftCtx.forbidden_restrict Γ' α).le))
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hsh hcp _ _ _ Γ' Α' m' _ _ _ hrel _
    exact .sharedBot he₀ he₁ (hrel.isShared hsh) hcp
  case sharedMutLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hsh hnf _ ih hD hw hw' Γ' Α' m' hle _ hA hrel _
    rw [he₀] at hw
    rw [he₁, Value.WellFormed.mutLoan_iff] at hw'
    exact .sharedMutLoanRight he₀ he₁ (hrel.isShared hsh) (hle.notForbidden hnf)
      (ih hD hw hw'.1 _ _ _ (hle.sealed.kill .sealed α) (Or.inr (ExtLftCtx.Cone.sealed.kill α))
        (hA.kill α) (.refl _) (.strict _ .sharedStrict))
  case sharedResLoan =>
    intro _ _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hge hle' hnf hp _ _ ihc ihf hD hw hw' Γ' Α'
      m' hle _ hA hrel _
    rw [he₀, Value.WellFormed.resLoan_iff] at hw
    rw [he₁, Value.WellFormed.resLoan_iff] at hw'
    exact .sharedResLoan he₀ he₁ (hrel.isShared hsh) (hle.1.lftLe hge) (hle.1.lftLe hle')
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2.1, hle.notForbidden hnf.2.2.1,
        hle.notForbidden hnf.2.2.2⟩ hp
      (ihc hD hw.2.2.2.1 hw'.2.2.2.1 _ _ _ hle (Or.inl ExtSubtypeMode.isShared_sharedStrict)
        (hA.filterLe hle.1 α) (.refl _) (.strict _ .sharedStrict))
      (ihf hD hw.2.2.2.2.1 hw'.2.2.2.2.1 _ _ _ hle.sealed (Or.inr .sealed) hA (.refl _)
        (.strict _ .sharedStrict))
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hdead hnf hpc hcf _ _ _ Γ' Α' m' hle _ _ hrel _
    exact .sharedResLoanActivate he₀ he₁ (hrel.isShared hsh) (hle.1.lftDead hdead)
      (hle.notForbidden hnf) hpc hcf
  case mutBorrowExists =>
    intro Γ _ _ _ _ _ α β _ _ _ _ he₀ he₁ hmρ hge hnf hcp _ ihc hD hw hw' Γ' Α' m' hle _ hA hrel
      hok
    rw [he₀, Value.WellFormed.mutBorrow_iff] at hw
    rw [he₁, Value.WellFormed.mutBorrow_iff] at hw'
    subst hmρ
    obtain ⟨ρ', rfl, -⟩ := hrel.of_sharedExists
    exact .mutBorrowExists he₀ he₁ rfl (hle.1.lftLe hge)
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2⟩ hcp
      (ihc hD hw.2.2.1 hw'.2.2.1 _ _ _ hle
        (Or.inl ((ExtSubtypeMode.isShared_sharedExists ρ').cross_isShared Γ'.ctx β))
        (hA.filterLe hle.1 α) (hrel.cross_mono hle.1 β) (hok.cross (hle.notForbidden hnf.2) _))
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle' hnf _ ih hD hw hw' Γ' Α' m' hle _ hA hrel hok
    rw [he₀, Value.WellFormed.mutLoan_iff] at hw
    rw [he₁, Value.WellFormed.mutLoan_iff] at hw'
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    exact .sharedMutLoanExists he₀ he₁ rfl (.trans heq.2 (hle.1.lftLe hle'))
      ⟨hle.notForbidden hnf.1, hok ρ' rfl, hle.notForbidden hnf.2.2⟩
      (ih hD hw.1 hw'.1 _ _ _ hle.sealed (Or.inr .sealed) hA (.refl _)
        (.strict _ .sharedStrict))
  case sharedResLoanExists =>
    intro Γ _ _ _ _ _ α α' _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hle' hnf hcp _ _ ihc ihf hD hw hw' Γ'
      Α' m' hle _ hA hrel hok
    rw [he₀, Value.WellFormed.resLoan_iff] at hw
    rw [he₁, Value.WellFormed.resLoan_iff] at hw'
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    exact .sharedResLoanExists he₀ he₁ rfl (hle.1.lftLe hge) (.trans heq.2 (hle.1.lftLe hle'))
      ⟨hle.notForbidden hnf.1, hle.notForbidden hnf.2.1, hok ρ' rfl,
        hle.notForbidden hnf.2.2.2.1, hle.notForbidden hnf.2.2.2.2⟩ hcp
      (ihc hD hw.2.2.2.1 hw'.2.2.2.1 _ _ _ hle
        (Or.inl ((ExtSubtypeMode.isShared_sharedExists ρ').cross_isShared Γ'.ctx α'))
        (hA.filterLe hle.1 α) (hrel.cross_mono hle.1 α') (hok.cross (hle.notForbidden hnf.2.1) _))
      (ihf hD hw.2.2.2.2.1 hw'.2.2.2.2.1 _ _ _ hle.sealed (Or.inr .sealed) hA (.refl _)
        (.strict _ .sharedStrict))
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle' hge hnf hcp hcf _ _ _ Γ' Α' m' hle _ _
      hrel hok
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    exact .sharedResBorrowExists he₀ he₁ rfl (.trans heq.2 (hle.1.lftLe hle')) (hle.1.lftLe hge)
      ⟨hle.notForbidden hnf.1, hok ρ' rfl, hle.notForbidden hnf.2.2.1,
        hle.notForbidden hnf.2.2.2.1, hle.notForbidden hnf.2.2.2.2⟩ hcp hcf
  case sharedAdtStructView =>
    intro _ _ _ _ _ ρ T T_d αs τs _ he₀ he₁ hmρ hd hctor hlenα hlenτ hnfα hnfτ hnfρ hf hD hw _
      Γ' Α' m' hle _ _ hrel hok
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    by_cases hρ : ρ' = ρ
    · subst hρ
      exact .sharedAdtStructView he₀ he₁ rfl hd hctor hlenα hlenτ
        (fun i hi => hle.notForbidden (hnfα i hi)) (fun j hj => hle.noForbidden (hnfτ j hj))
        (hle.notForbidden hnfρ) hf
    · -- relaxed mode: the view at `ρ'^?`, then the field types re-anchored at `ρ^?`
      -- (`TypeDecl.fieldTypes_extSubtype_reanchor`), composed in the sealed context
      subst he₀ he₁ hf
      have hFs : Γ'.seal.forbidden ⊆ Γ'.forbidden := (ExtLftCtx.forbidden_seal Γ').le
      have hnfτ' : ∀ j (hj : j < τs.length), Γ'.seal.NoForbidden τs[j] := by
        intro j hj
        unfold ExtLftCtx.NoForbidden
        rw [ExtLftCtx.forbidden_seal]
        exact hle.noForbidden (hnfτ j hj)
      refine .transRule (v₁ := .cons T 0 τs (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ'))) ?_ ?_
      · exact .sharedAdtStructView rfl rfl rfl hd hctor hlenα hlenτ
          (fun i hi => (hle.notForbidden (hnfα i hi)).mono hFs) hnfτ'
          ((hok ρ' rfl).mono hFs) rfl
      · refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
          (by simp only [TypeDecl.fieldTypes, List.length_map])
          (ExtLftCtx.split_replicate (Γ := Γ'.seal) rfl
            (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ')).length) (by simp) (fun k hk => ?_)
        simp only [List.getElem_replicate]
        exact TypeDecl.fieldTypes_extSubtype_reanchor (Γ := Γ'.seal) hD rfl Α' _ hd 0 hlenα hw
          ⟨heq.2, heq.1⟩
          (fun a ha => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
            exact (hle.notForbidden (hnfα i hi)).mono hFs)
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact hnfτ' j hj)
          ((hle.notForbidden hnfρ).mono hFs) ((hok ρ' rfl).mono hFs) k hk
  case sharedConsAdtView =>
    intro _ _ _ _ _ ρ _ T_d n αs' _ τs' _ τf Γs he₀ he₁ hmρ hd hn hlenα hlenτ hcp hnfα hnfτ hnfρ
      hf hlenυ hsplit hlenΓ _ ih hD hw hw' Γ' Α' m' hle _ hA hrel hok
    rw [he₀, Value.WellFormed.cons_iff] at hw
    rw [he₁] at hw'
    have hτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ := by
      subst hf
      exact TypeDecl.fieldTypes_wellFormed hD hd hw'
    subst hmρ
    obtain ⟨ρ', rfl, heq⟩ := hrel.of_sharedExists
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    by_cases hρ : ρ' = ρ
    · subst hρ
      refine .sharedConsAdtView he₀ he₁ rfl hd hn hlenα hlenτ hcp
        (fun i hi => hle.notForbidden (hnfα i hi)) (fun j hj => hle.noForbidden (hnfτ j hj))
        (hle.notForbidden hnfρ) hf hlenυ hsplit'
        (by simp only [ExtLftCtx.splitTarget_length]; omega) (fun k hk hk' => ?_)
      exact ih k hk hk' hD (hw.2.2 _ (List.getElem_mem hk)) (hτf k hk') _ _ _
        (hmono k (by omega)).1 (Or.inl (ExtSubtypeMode.isShared_sharedExists ρ'))
        (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hA) (.refl _)
        (hok.mono (hsplit'.forbidden_subset k
          (by simp only [ExtLftCtx.splitTarget_length]; omega)))
    · -- TODO(exadt-w3): ExtSubtype-Shared-Cons-Adt-View at a relaxed mode
      -- `shared-exists(ρ')`, `Γ' ⊢ ρ ≡ ρ'`. Each field `υ_k ≤ τf_ρ[k]` (induction hypothesis, in
      -- the split component `(Γ'.splitTarget Γs)[k]`, which may bind lifetimes) must be
      -- re-targeted to `υ_k ≤ τf_ρ'[k]`. The two targets are images of one template
      -- (`TypeDecl.fieldTypes_extSubtype_reanchor` relates them in any context binding nothing,
      -- through `ExtSubtype.of_mapOpt_equiv`), but ExtSubtype-Trans seals its premises, so the
      -- right composition is unavailable in the binding component. Missing: a re-targeting
      -- lemma `ExtSubtype Γₖ Α m υ (τ.mapOptLifetimes g₁) → ExtSubtype Γₖ Α m υ
      -- (τ.mapOptLifetimes g₂)` (`Γₖ.EquivOn τ.lifetimes g₁ g₂`, shared modes), by induction on
      -- the derivation: the rules with sealed premises re-derive in `Γₖ°` and compose with
      -- `ExtSubtype.of_mapOpt_equiv`; ExtSubtype-SharedLoan / -SharedLoan-Right put the target
      -- lifetime in the enclosing set (`insert β Α`), so the induction must also re-target `Α`
      -- up to equivalent lifetimes (not a `LftSet.Retarget`), i.e. carry `mono_gen`'s
      -- generality: the natural statement is `mono_gen` with a re-targeted target.
      exact sorry
  case covariant =>
    intro _ _ _ _ _ ih hD hw hw' Γ' m' hle hc hrel hok
    exact .covariant (ih hD hw hw' _ _ _ hle hc .empty hrel hok)
  case contravariant =>
    intro _ _ _ _ _ ih hD hw hw' Γ' m' hle hc hrel hok
    exact .contravariant (ih hD hw' hw _ _ _ hle hc .empty hrel hok)
  case invariant =>
    intro _ _ _ _ _ _ ih₁ ih₂ hD hw hw' Γ' m' hle hc hrel hok
    exact .invariant (ih₁ hD hw hw' _ _ _ hle hc .empty hrel hok)
      (ih₂ hD hw' hw _ _ _ hle hc .empty hrel hok)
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
      ((hmono i (by omega)).2 hc) (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hA)
  case fMutLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih hD hw Γ' Α' hle _ hA
    rw [hv, Value.WellFormed.mutLoan_iff] at hw
    exact .mutLoan hv (hle.notForbidden hnf) (ih hD hw.1 _ _ hle.sealed .sealed hA)
      (hor.imp_right (fun hd => hle.1.lftDead hd))
  case fShrLoan =>
    intro _ _ _ _ _ β _ hv hnf _ hor ih hD hw Γ' Α' hle hc hA
    rw [hv, Value.WellFormed.shrLoan_iff] at hw
    refine .shrLoan hv (hle.notForbidden hnf)
      (ih hD hw.1 _ _ (hle.restrict β) (hc.restrict β) (hA.insert β)) ?_
    rcases hor with h | h | ⟨γ, hγ, hnfγ, hβγ⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (hle.1.lftDead h))
    · rcases hA γ hγ with hγ' | hdead
      · exact Or.inr (Or.inr ⟨γ, hγ', hle.notForbidden hnfγ, hle.1.lftLe hβγ⟩)
      · exact Or.inr (Or.inl (hdead.leDead (hle.1.lftLe hβγ)))
  case fMutBorrow =>
    intro _ _ _ _ _ β _ _ hv hnf _ _ ihs ihf hD hw Γ' Α' hle hc hA
    rw [hv, Value.WellFormed.mutBorrow_iff] at hw
    exact .mutBorrow hv (hle.notForbidden hnf)
      (ihs hD hw.2.2.1 hw.2.1 _ _ _ (hle.kill hc β) (Or.inr (hc.kill β)) .empty (.refl _)
        (.regular _))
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
      ((hmono k (by omega)).2 hc) (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hA)
  case fConsExists =>
    intro _ _ α _ _ _ _ _ _ _ _ γs Γs hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ hsplit hlenΓ _ ih
      hD hw Γ' Α' hle hc hA
    rw [hv, Value.WellFormed.cons_iff] at hw
    subst hΓ
    obtain ⟨hle₁, hc₁⟩ := hle.extendC_diff (α := α) hc hsub
    obtain ⟨hsplit', hmono⟩ := hle₁.split hsplit
    refine .consExists hv hd hlenτ hn hlenυ hlenγ (hsub.trans hle.2.1) hnodup rfl hsplit'
      (by simp only [ExtLftCtx.splitTarget_length]; omega) (fun k hk => ?_)
    exact ih k hk hD (hw.2.2 _ (List.getElem_mem hk)) _ _ (hmono k (by omega)).1
      ((hmono k (by omega)).2 hc₁) (by
        rw [ExtLftCtx.splitTarget_getElem_ctx]
        exact fun β hβ => (hA β hβ).imp_right (fun hd => (Ctx.Le.self_extend_nil _ _).lftDead hd))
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
      (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hA)
  case fSymbolic =>
    intro _ _ _ _ _ _ _ hv _ _ Γ' Α' _ _ _
    exact .symbolic hv
  case fIfThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ hD hw Γ' Α' hle hc hA
    rw [hv, Value.WellFormed.ifThenElse_iff] at hw
    exact .ifThenElse hv (ih₀ hD hw.2.1 _ _ hle hc hA) (ih₁ hD hw.2.2 _ _ hle hc hA)

end BorrowCheck.BC

end
