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
public import BorrowCheck.BC.Proofs.ExtMonoGen
public import BorrowCheck.BC.Proofs.ExtRename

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

/-! ### Extending a context along a morphism -/

/-- **Extending both contexts along a morphism** (`LftMorph.extend` without its liveness
    hypothesis): an image which is not live in the extended target is dead there, which
    discharges every constraint it is the shorter lifetime of. -/
theorem LftMorph.extend' {g : Option Lifetime → Option Lifetime} {Γ Γ' : LftCtx}
    (h : LftMorph g Γ Γ') {βs : List Lifetime} (hβ : ∀ β ∈ βs, LftMorph.FreshFor g β)
    (hβΓ : ∀ β ∈ βs, β ∉ Γ.live) (E : List LftOptConstraint) :
    LftMorph g (Γ.extend βs E) (Γ'.extend βs (E.map (LftMorph.optMap g))) := by
  set P := Γ.extendPre βs E
  set P' := Γ'.extendPre βs (E.map (LftMorph.optMap g))
  have hPP' : Ctx.Le P' (Γ'.extend βs (E.map (LftMorph.optMap g))) := by
    rw [LftCtx.extend_eq_killSet]; exact Ctx.Le.killSet_self _ _
  have hdeadP : ∀ a, LftDead P a → LftDead P' (g a) := by
    intro a ha
    cases ha with
    | empty => rw [h.none]; exact .empty
    | mem hn =>
        rename_i x
        have hxΓ : x ∉ Γ.live := fun hx => hn (LftCtx.mem_extendPre_live.mpr (Or.inl hx))
        have hxβ : x ∉ βs := fun hx => hn (LftCtx.mem_extendPre_live.mpr (Or.inr hx))
        have hd := h.dead x hxΓ
        rcases hgx : g (some x) with _ | y
        · exact .empty
        · rw [hgx] at hd
          cases hd with
          | mem hyn =>
              refine .mem (fun hy => ?_)
              rcases LftCtx.mem_extendPre_live.mp hy with hy | hy
              · exact hyn hy
              · exact hxβ (by have := (hβ y hy).2 _ hgx; cases this; exact hy)
  have hm : LftMorph g P (Γ'.extend βs (E.map (LftMorph.optMap g))) := by
    refine ⟨fun k hk => ?_, fun x hx => hPP'.lftDead (hdeadP _ (.mem hx)), h.none, h.cofin⟩
    obtain ⟨u, v⟩ := k
    rcases LftCtx.mem_extendPre_constraints hk with hk | ⟨⟨e, he, hu, hv⟩, -, -⟩
    · rcases LftLe.dead_or_of_constraints_subset (Γ' := P')
          (fun k hk => Finset.mem_union_left _ hk) (h.le _ hk) with hd | hle
      · rcases hgu : g (some u) with _ | y
        · exact .deadLe .empty
        · by_cases hy : y ∈ P'.live
          · exfalso
            rcases LftCtx.mem_extendPre_live.mp hy with hy | hy
            · rw [hgu] at hd
              cases hd with
              | mem hn => exact hn hy
            · have := (hβ y hy).2 _ hgu
              cases this
              exact hβΓ u hy (Γ.liveValid _ hk).1
          · exact .deadLe (hPP'.lftDead (.mem hy))
      · exact hPP'.lftLe hle
    · have he' : LftMorph.optMap g e ∈ E.map (LftMorph.optMap g) := List.mem_map_of_mem he
      rcases hgu : g (some u) with _ | y
      · exact .deadLe .empty
      · by_cases hy : y ∈ P'.live
        · rcases hgv : g (some v) with _ | z
          · refine .deadLe ?_
            rw [LftCtx.extend_eq_killSet]
            refine LftDead.killSet_mem _ (LftCtx.mem_extendKilled.mpr
              ⟨hy, LftMorph.optMap g e, he', ?_, ?_⟩)
            · simp only [LftMorph.optMap, hu, hgu]
            · simp only [LftMorph.optMap, hv, hgv]; exact .empty
          · by_cases hz : z ∈ P'.live
            · exact hPP'.lftLe (.assum (LftCtx.mem_extendPre_constraints_of he'
                (by simp only [LftMorph.optMap, hu, hgu])
                (by simp only [LftMorph.optMap, hv, hgv]) hy hz))
            · refine .deadLe ?_
              rw [LftCtx.extend_eq_killSet]
              refine LftDead.killSet_mem _ (LftCtx.mem_extendKilled.mpr
                ⟨hy, LftMorph.optMap g e, he', ?_, ?_⟩)
              · simp only [LftMorph.optMap, hu, hgu]
              · simp only [LftMorph.optMap, hv, hgv]; exact .mem hz
        · exact .deadLe (hPP'.lftDead (.mem hy))
  rw [LftCtx.extend_eq_killSet Γ]
  refine hm.killSet (fun k hk => ?_)
  obtain ⟨-, e, he, hk, hd⟩ := LftCtx.mem_extendKilled.mp hk
  have he' : LftMorph.optMap g e ∈ E.map (LftMorph.optMap g) := List.mem_map_of_mem he
  rcases hgk : g (some k) with _ | y
  · exact .empty
  · by_cases hy : y ∈ P'.live
    · rw [LftCtx.extend_eq_killSet]
      exact LftDead.killSet_mem _ (LftCtx.mem_extendKilled.mpr ⟨hy, LftMorph.optMap g e, he',
        by simp only [LftMorph.optMap, hk, hgk], by simpa only [LftMorph.optMap] using hdeadP _ hd⟩)
    · exact hPP'.lftDead (.mem hy)

/-! ### Instantiation data between extended contexts -/

/-- An instantiation `f` from `Γ` to `Γ'`: a morphism of the lifetime contexts; the bindable
    lifetimes of `Γ` map to bindable lifetimes of `Γ'`, live there and below no other lifetime,
    and `f` identifies no bindable lifetime with another forbidden lifetime; a lifetime mapped
    to a consumed lifetime of `Γ'` is consumed in `Γ`, one mapped to a bindable lifetime of `Γ'`
    is forbidden in `Γ`; `Γ'` consumes none of its bindable lifetimes. Proof-only. -/
structure ExtLftCtx.InstOk (f : Lifetime → Lifetime) (Γ Γ' : ExtLftCtx) : Prop where
  morph : LftMorph (Option.map f) Γ.ctx Γ'.ctx
  exists_map : ∀ x ∈ Γ.exists, f x ∈ Γ'.exists
  consumed_refl : ∀ x, f x ∈ Γ'.consumed → x ∈ Γ.consumed
  exists_refl : ∀ x, f x ∈ Γ'.exists → x ∈ Γ.forbidden
  inj : ∀ x ∈ Γ.exists, ∀ y ∈ Γ.forbidden, f x = f y → x = y
  live : Γ'.exists ⊆ Γ'.ctx.live
  onlyBelow : ∀ x ∈ Γ.exists, Γ'.ctx.OnlyBelowSelf (f x)
  disj : Γ'.exists ∩ Γ'.consumed = ∅
  src_live : Γ.exists ⊆ Γ.ctx.live

/-- The component of a split of `Γ'` along an instantiation: the images of the bindable
    lifetimes of the source component. Proof-only. -/
def ExtLftCtx.splitImage (f : Lifetime → Lifetime) (Γ' Γk : ExtLftCtx) : ExtLftCtx :=
  ⟨Γ'.ctx, Γk.exists.image f, Γ'.consumed ∪ (Γ'.exists \ Γk.exists.image f)⟩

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

/-- An instantiation between contexts binding nothing: only the reflection of the
    consumed lifetimes is left. -/
theorem of_sealed (hm : LftMorph (Option.map f) Γ.ctx Γ'.ctx) (hX : Γ.exists = ∅)
    (hX' : Γ'.exists = ∅) (hc : ∀ x, f x ∈ Γ'.consumed → x ∈ Γ.consumed) : InstOk f Γ Γ' where
  morph := hm
  exists_map := fun x hx => absurd (hX ▸ hx) (Finset.notMem_empty x)
  consumed_refl := hc
  exists_refl := fun x hx => absurd (hX' ▸ hx) (Finset.notMem_empty _)
  inj := fun x hx => absurd (hX ▸ hx) (Finset.notMem_empty x)
  live := by rw [hX']; exact Finset.empty_subset _
  onlyBelow := fun x hx => absurd (hX ▸ hx) (Finset.notMem_empty x)
  disj := by rw [hX']; exact Finset.empty_inter _
  src_live := by rw [hX]; exact Finset.empty_subset _

theorem sealed (h : InstOk f Γ Γ') : InstOk f Γ.seal Γ'.seal :=
  of_sealed h.morph rfl rfl fun _ hx => h.forbidden_refl hx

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
    intro x hx y hy
    rw [ExtLftCtx.forbidden_restrict] at hy
    exact h.inj x (Finset.mem_filter.mp hx).1 y hy
  live := fun x hx => h.live (Finset.mem_filter.mp hx).1
  onlyBelow := fun x hx => h.onlyBelow x (Finset.mem_filter.mp hx).1
  disj := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    simp only [ExtLftCtx.restrict, Finset.mem_inter, Finset.mem_union, Finset.mem_filter] at hx
    rcases hx.2 with hc | hc
    · exact Finset.notMem_empty x (h.disj ▸ Finset.mem_inter.mpr ⟨hx.1.1, hc⟩)
    · exact hc.2 hx.1.2
  src_live := fun x hx => h.src_live (Finset.mem_filter.mp hx).1

theorem withExists_diff (h : InstOk f Γ Γ') {γs : Finset Lifetime} (hγ : γs ⊆ Γ.exists) :
    InstOk f (Γ.withExists (Γ.exists \ γs)) (Γ'.withExists (Γ'.exists \ γs.image f)) where
  morph := h.morph
  exists_map := by
    intro x hx
    simp only [ExtLftCtx.withExists, Finset.mem_sdiff, Finset.mem_image] at hx ⊢
    refine ⟨h.exists_map x hx.1, fun ⟨y, hy, he⟩ => hx.2 ?_⟩
    have : y = x := h.inj y (hγ hy) x (Finset.mem_union_left _ hx.1) he
    exact this ▸ hy
  consumed_refl := fun x hx => h.consumed_refl x hx
  exists_refl := by
    intro x hx
    simp only [ExtLftCtx.withExists, Finset.mem_sdiff, Finset.mem_image] at hx
    simp only [ExtLftCtx.forbidden, ExtLftCtx.withExists, Finset.mem_union, Finset.mem_sdiff]
    rcases Finset.mem_union.mp (h.exists_refl x hx.1) with hx' | hx'
    · exact Or.inl ⟨hx', fun hm => hx.2 ⟨x, hm, rfl⟩⟩
    · exact Or.inr hx'
  inj := fun x hx y hy => h.inj x (Finset.mem_sdiff.mp hx).1 y
    (ExtLftCtx.forbidden_withExists_diff_subset Γ γs hy)
  live := fun x hx => h.live (Finset.mem_sdiff.mp hx).1
  onlyBelow := fun x hx => h.onlyBelow x (Finset.mem_sdiff.mp hx).1
  disj := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    simp only [ExtLftCtx.withExists, Finset.mem_inter, Finset.mem_sdiff] at hx
    exact Finset.notMem_empty x (h.disj ▸ Finset.mem_inter.mpr ⟨hx.1.1, hx.2⟩)
  src_live := fun x hx => h.src_live (Finset.mem_sdiff.mp hx).1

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
      have ha : x = a := h.inj x hx.1 a (h.exists_refl a hafx) he.symm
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
  inj := fun x hx y hy => h.inj x (Finset.mem_inter.mp hx).1 y
    (ExtLftCtx.forbidden_kill_subset Γ α hy)
  live := fun x hx => (Finset.mem_inter.mp hx).2
  onlyBelow := by
    intro x hx c hc hs
    have hx' := (Finset.mem_inter.mp hx).1
    rcases α with _ | a
    · exact h.onlyBelow x hx' c hc hs
    · exact h.onlyBelow x hx' c (Finset.mem_filter.mp hc).1 hs
  disj := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    simp only [ExtLftCtx.kill, Finset.mem_inter] at hx
    exact Finset.notMem_empty x (h.disj ▸ Finset.mem_inter.mpr ⟨hx.1.1, hx.2⟩)
  src_live := fun x hx => (Finset.mem_inter.mp hx).2

/-- **Splits along an instantiation**: the split of the target into the images of the
    bindable lifetimes of the source components. -/
theorem split (h : InstOk f Γ Γ') {Γs : List ExtLftCtx} (hs : Γ.Split Γs) :
    Γ'.Split (Γs.map (ExtLftCtx.splitImage f Γ')) ∧
      ∀ k (hk : k < Γs.length), InstOk f Γs[k] (ExtLftCtx.splitImage f Γ' Γs[k]) := by
  have hsub : ∀ k (hk : k < Γs.length), Γs[k].exists ⊆ Γ.exists := fun k hk y hy =>
    hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hy⟩)
  refine ⟨⟨fun k => ?_, ?_, fun k j hkj => ?_, fun k => ?_⟩, fun k hk => ?_⟩
  · simp [ExtLftCtx.splitImage]
  · intro y hy
    obtain ⟨k, -, hy⟩ := Finset.mem_biUnion.mp hy
    simp only [Fin.getElem_fin, List.getElem_map, ExtLftCtx.splitImage] at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact h.exists_map x (hsub k (by simpa using k.2) hx)
  · apply Finset.eq_empty_of_forall_notMem
    intro y hy
    simp only [Fin.getElem_fin, List.getElem_map, ExtLftCtx.splitImage, Finset.mem_inter,
      Finset.mem_image] at hy
    obtain ⟨⟨a, ha, rfl⟩, ⟨b, hb, he⟩⟩ := hy
    have hk : (k : Nat) < Γs.length := by simpa using k.2
    have hj : (j : Nat) < Γs.length := by simpa using j.2
    have hab : a = b := h.inj a (hsub k hk ha) b (Finset.mem_union_left _ (hsub j hj hb)) he.symm
    subst hab
    have hkj' : (⟨k, hk⟩ : Fin Γs.length) ≠ ⟨j, hj⟩ := fun he' =>
      hkj (Fin.ext (by simpa using congrArg Fin.val he'))
    have := hs.2.2.1 ⟨k, hk⟩ ⟨j, hj⟩ hkj'
    exact Finset.notMem_empty a (this ▸ Finset.mem_inter.mpr ⟨ha, hb⟩)
  · simp [ExtLftCtx.splitImage]
  · have hctx : Γs[k].ctx = Γ.ctx := by simpa using hs.1 ⟨k, hk⟩
    have hcons : Γs[k].consumed = Γ.consumed ∪ (Γ.exists \ Γs[k].exists) := by
      simpa using hs.2.2.2 ⟨k, hk⟩
    have hF : Γs[k].forbidden ⊆ Γ.forbidden := hs.forbidden_subset k hk
    refine ⟨by rw [hctx]; exact h.morph, fun x hx => Finset.mem_image_of_mem f hx,
      fun x hx => ?_, fun x hx => ?_, fun x hx y hy => h.inj x (hsub k hk hx) y (hF hy),
      fun x hx => ?_, fun x hx => h.onlyBelow x (hsub k hk hx), ?_,
      fun x hx => by rw [hctx]; exact h.src_live (hsub k hk hx)⟩
    · rw [hcons]
      simp only [ExtLftCtx.splitImage, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_image] at hx ⊢
      rcases hx with hx | ⟨hxE, hxn⟩
      · exact Or.inl (h.consumed_refl x hx)
      · rcases Finset.mem_union.mp (h.exists_refl x hxE) with hx' | hx'
        · exact Or.inr ⟨hx', fun hm => hxn ⟨x, hm, rfl⟩⟩
        · exact Or.inl hx'
    · simp only [ExtLftCtx.splitImage, Finset.mem_image] at hx
      obtain ⟨y, hy, he⟩ := hx
      have hxF : x ∈ Γ.forbidden := h.exists_refl x (he ▸ h.exists_map y (hsub k hk hy))
      have hyx : y = x := h.inj y (hsub k hk hy) x hxF he
      subst hyx
      exact Finset.mem_union_left _ hy
    · simp only [ExtLftCtx.splitImage, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact h.live (h.exists_map y (hsub k hk hy))
    · apply Finset.eq_empty_of_forall_notMem
      intro y hy
      simp only [ExtLftCtx.splitImage, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_image] at hy
      obtain ⟨⟨x, hx, rfl⟩, hc | ⟨-, hn⟩⟩ := hy
      · exact Finset.notMem_empty _ (h.disj ▸
          Finset.mem_inter.mpr ⟨h.exists_map x (hsub k hk hx), hc⟩)
      · exact hn ⟨x, hx, rfl⟩

/-- The image of a bindable lifetime stays below nothing else once the constraints `α^? ≤ γ_l`
    of ExtForgettable-Cons-Exists are added, for `α^?` not forbidden. -/
theorem onlyBelow_extendPre_leEach (h : InstOk f Γ Γ') {α : Option Lifetime}
    (hα : Γ.NotForbidden α) {γs : List Lifetime} {x : Lifetime} (hx : x ∈ Γ.exists) :
    (Γ'.ctx.extendPre [] (LftOptConstraint.leEach (α.map f) (γs.map f))).OnlyBelowSelf (f x) := by
  intro c hc hs
  obtain ⟨u, v⟩ := c
  simp only at hs
  subst hs
  rcases LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨e, he, hu, -⟩, -⟩
  · exact h.onlyBelow x hx _ hc rfl
  · exfalso
    simp only [LftOptConstraint.leEach, List.map_map, List.mem_map, Function.comp] at he
    obtain ⟨γ, -, rfl⟩ := he
    simp only at hu
    rcases α with _ | a
    · cases hu
    · simp only [Option.map_some, Option.some.injEq] at hu
      exact hα a rfl (h.exists_refl a (hu ▸ h.exists_map x hx))

/-- **The context of ExtForgettable-Cons-Exists along an instantiation**, for an innermost
    forgotten borrow `α^?` which is not forbidden. -/
theorem consExists (h : InstOk f Γ Γ') {α : Option Lifetime} (hα : Γ.NotForbidden α)
    {γs : List Lifetime} (hγ : γs.toFinset ⊆ Γ.exists) :
    InstOk f ((Γ.withExists (Γ.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach α γs))
      ((Γ'.withExists (Γ'.exists \ (γs.map f).toFinset)).extendC
        (LftOptConstraint.leEach (α.map f) (γs.map f))) := by
  have hW := h.withExists_diff hγ
  have hmap : (γs.map f).toFinset = γs.toFinset.image f := by
    ext y; simp
  rw [hmap]
  have hE : (LftOptConstraint.leEach α γs).map (LftMorph.optMap (Option.map f)) =
      LftOptConstraint.leEach (α.map f) (γs.map f) := by
    simp [LftOptConstraint.leEach, LftMorph.optMap, List.map_map, Function.comp_def]
  have hm : LftMorph (Option.map f) (Γ.ctx.extend [] (LftOptConstraint.leEach α γs))
      (Γ'.ctx.extend [] (LftOptConstraint.leEach (α.map f) (γs.map f))) := by
    have := hW.morph.extend' (βs := []) (fun _ hb => absurd hb List.not_mem_nil)
      (fun _ hb => absurd hb List.not_mem_nil) (LftOptConstraint.leEach α γs)
    rw [hE] at this
    exact this
  -- the image of a remaining bindable lifetime is live in the extended target
  have hlive : ∀ x ∈ Γ.exists, f x ∈ (Γ'.ctx.extend [] (LftOptConstraint.leEach (α.map f)
      (γs.map f))).live := by
    intro x hx
    have hxl : f x ∈ (Γ'.ctx.extendPre [] (LftOptConstraint.leEach (α.map f)
        (γs.map f))).live :=
      LftCtx.mem_extendPre_live.mpr (Or.inl (h.live (h.exists_map x hx)))
    rw [LftCtx.extend_eq_killSet]
    refine Finset.mem_filter.mpr ⟨hxl, fun ⟨k, hk, hle⟩ => ?_⟩
    obtain ⟨-, e, he, hek, -⟩ := LftCtx.mem_extendKilled.mp hk
    have hkx := (h.onlyBelow_extendPre_leEach hα hx).le_eq hxl hle rfl
    simp only [Option.some.injEq] at hkx
    subst hkx
    simp only [LftOptConstraint.leEach, List.map_map, List.mem_map, Function.comp] at he
    obtain ⟨γ, -, rfl⟩ := he
    simp only at hek
    rcases α with _ | a
    · cases hek
    · simp only [Option.map_some, Option.some.injEq] at hek
      exact hα a rfl (h.exists_refl a (hek ▸ h.exists_map x hx))
  refine ⟨hm, fun x hx => ?_, fun x hx => hW.consumed_refl x hx, fun x hx => ?_,
    fun x hx y hy => hW.inj x (Finset.mem_inter.mp hx).1 y
      (ExtLftCtx.forbidden_extendC_subset _ _ hy),
    fun x hx => (Finset.mem_inter.mp hx).2, fun x hx => ?_, ?_,
    fun x hx => (Finset.mem_inter.mp hx).2⟩
  · obtain ⟨hxW, -⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨hW.exists_map x hxW, hlive x (Finset.mem_sdiff.mp hxW).1⟩
  · obtain ⟨hxW, hxl⟩ := Finset.mem_inter.mp hx
    simp only [ExtLftCtx.forbidden, ExtLftCtx.extendC, ExtLftCtx.extend, Finset.mem_union,
      Finset.mem_inter]
    rcases Finset.mem_union.mp (hW.exists_refl x hxW) with hx' | hx'
    · refine Or.inl ⟨hx', ?_⟩
      by_contra hd
      have hdead := hm.dead x hd
      simp only [Option.map_some] at hdead
      cases hdead with
      | mem hn => exact hn hxl
    · exact Or.inr hx'
  · intro c hc hs
    have hx' : x ∈ Γ.exists := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).1
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists] at hc
    rw [LftCtx.extend_eq_killSet] at hc
    exact h.onlyBelow_extendPre_leEach hα hx' c (Finset.mem_filter.mp hc).1 hs
  · apply Finset.eq_empty_of_forall_notMem
    intro x hx
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, Finset.mem_inter] at hx
    exact Finset.notMem_empty x (hW.disj ▸ Finset.mem_inter.mpr ⟨hx.1.1, hx.2⟩)

end ExtLftCtx.InstOk

namespace ExtLftCtx.InstOk

variable {f : Lifetime → Lifetime} {Γ Γ' : ExtLftCtx}

theorem modeOk (h : InstOk f Γ Γ') {m : ExtSubtypeMode} (hm : ExtSubtypeMode.ModeOk Γ m) :
    ExtSubtypeMode.ModeOk Γ' (m.substLifetimes f) := by
  intro ρ hρ
  cases m with
  | regular => cases hρ
  | fnptr => cases hρ
  | sharedStrict => cases hρ
  | sharedExists r =>
      simp only [ExtSubtypeMode.substLifetimes, ExtSubtypeMode.sharedExists.injEq] at hρ
      subst hρ
      exact h.notForbidden (hm r rfl)

theorem extAdtLftForgettable (h : InstOk f Γ Γ') {D : DeclCtx} {T : String}
    {αs : List (Option Lifetime)} (hf : ExtAdtLftForgettable D Γ T αs) :
    ExtAdtLftForgettable D Γ' T (αs.map (Option.map f)) := by
  obtain ⟨T_d, hd, αs', hlen, hcomp, hnf, hcons⟩ := hf
  refine ⟨T_d, hd, αs'.map (Option.map f), by simpa only [List.length_map],
    fun i hi => ?_, fun i hi => ?_, fun c hc => ?_⟩
  · simp only [List.length_map] at hi
    simpa only [List.getElem_map] using h.morph.lftComp (hcomp i hi)
  · simp only [List.length_map] at hi
    simpa only [List.getElem_map] using h.notForbidden (hnf i hi)
  · simpa only [← TypeDecl.lftArg_map (f := Option.map f) rfl] using h.morph.lftLe (hcons c hc)

/-- The reflexive weakening of a target context (`ExtSubtype.mono_gen` at `Γ' = Γ'`). -/
theorem monoLeX_self (h : InstOk f Γ Γ') : Γ'.MonoLeX Γ' :=
  ⟨Ctx.Le.refl _, subset_rfl, subset_rfl, subset_rfl, fun x hx hc =>
    Finset.notMem_empty x (h.disj ▸ Finset.mem_inter.mpr ⟨hx, hc⟩)⟩

end ExtLftCtx.InstOk

/-! ### Modes along a lifetime map -/

namespace ExtSubtypeMode

variable (f : Lifetime → Lifetime)

theorem substLifetimes_strict' (m : ExtSubtypeMode) :
    (m.strict).substLifetimes f = (m.substLifetimes f).strict := by
  cases m with
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl
  | sharedExists r => rfl

theorem substLifetimes_eq_fnptr' {m : ExtSubtypeMode} :
    m.substLifetimes f = .fnptr ↔ m = .fnptr := by
  cases m with
  | regular => simp [ExtSubtypeMode.substLifetimes]
  | fnptr => simp [ExtSubtypeMode.substLifetimes]
  | sharedStrict => simp [ExtSubtypeMode.substLifetimes]
  | sharedExists r => simp [ExtSubtypeMode.substLifetimes]

theorem substLifetimes_share' (m : ExtSubtypeMode) (β : Option Lifetime) :
    (m.share β).substLifetimes f = (m.substLifetimes f).share (β.map f) := by
  unfold ExtSubtypeMode.share
  by_cases hm : m = .fnptr
  · subst hm
    rfl
  · rw [if_neg hm, if_neg (fun h => hm ((substLifetimes_eq_fnptr' f).mp h))]
    rfl

theorem extAdtMode_substLifetimes' (T_d : TypeDecl) (j : Nat) (m : ExtSubtypeMode) :
    (T_d.extAdtMode j m).substLifetimes f = T_d.extAdtMode j (m.substLifetimes f) := by
  unfold TypeDecl.extAdtMode
  split
  · rfl
  · rfl

theorem IsShared.substLifetimes' {m : ExtSubtypeMode} (h : m.IsShared) :
    (m.substLifetimes f).IsShared := by
  rcases h with rfl | ⟨r, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨r.map f, rfl⟩

theorem ne_fnptr_substLifetimes {m : ExtSubtypeMode} (h : m ≠ .fnptr) :
    m.substLifetimes f ≠ .fnptr := fun he => h ((substLifetimes_eq_fnptr' f).mp he)

/-- **`cross` along a morphism**: the image of the mode reached in the source relaxes the mode
    reached in the target (the target may order the two lifetimes where the source does not). -/
theorem Relax.cross_substLifetimes {Ξ Ξ' : LftCtx} (hm : LftMorph (Option.map f) Ξ Ξ')
    (m : ExtSubtypeMode) (β : Option Lifetime) :
    ExtSubtypeMode.Relax Ξ' ((m.cross Ξ β).substLifetimes f)
      ((m.substLifetimes f).cross Ξ' (β.map f)) := by
  cases m with
  | regular => exact Or.inl rfl
  | fnptr => exact Or.inl rfl
  | sharedStrict => exact Or.inl rfl
  | sharedExists ρ =>
      simp only [ExtSubtypeMode.cross, ExtSubtypeMode.substLifetimes]
      by_cases h₁ : LftLe Ξ ρ β
      · rw [if_pos h₁, if_pos (hm.lftLe h₁)]
        exact Or.inl rfl
      · rw [if_neg h₁]
        by_cases h₂ : LftLe Ξ β ρ
        · rw [if_pos h₂]
          by_cases h₁' : LftLe Ξ' (ρ.map f) (β.map f)
          · rw [if_pos h₁']
            exact Or.inr (Or.inr ⟨_, _, rfl, rfl, ⟨hm.lftLe h₂, h₁'⟩⟩)
          · rw [if_neg h₁', if_pos (hm.lftLe h₂)]
            exact Or.inl rfl
        · rw [if_neg h₂]
          refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          exact (ExtSubtypeMode.isShared_sharedExists _).cross_isShared Ξ' _

end ExtSubtypeMode

/-! ### Enclosing shared-loan sets along a lifetime map -/

namespace LftSet.Retarget

variable {f : Lifetime → Lifetime} {Ξ Ξ' : LftCtx} {Α Α' : LftSet}

theorem empty_image (Ξ' : LftCtx) (Α' : LftSet) :
    LftSet.Retarget Ξ' ((∅ : LftSet).image (Option.map f)) Α' := by
  intro β hβ
  simp at hβ

theorem self (Ξ' : LftCtx) (Α' : LftSet) : LftSet.Retarget Ξ' Α' Α' := fun _ hβ => Or.inl hβ

theorem mem (h : LftSet.Retarget Ξ' (Α.image (Option.map f)) Α') {β : Option Lifetime}
    (hβ : β ∈ Α) : β.map f ∈ Α' ∨ LftDead Ξ' (β.map f) :=
  h _ (Finset.mem_image_of_mem _ hβ)

theorem insert_image (h : LftSet.Retarget Ξ' (Α.image (Option.map f)) Α')
    (β : Option Lifetime) :
    LftSet.Retarget Ξ' ((Insert.insert β Α).image (Option.map f)) (Insert.insert (β.map f) Α') := by
  intro γ hγ
  rw [Finset.image_insert, Finset.mem_insert] at hγ
  rcases hγ with rfl | hγ
  · exact Or.inl (Finset.mem_insert_self _ _)
  · rcases h γ hγ with hγ' | hd
    · exact Or.inl (Finset.mem_insert_of_mem hγ')
    · exact Or.inr hd

theorem ctxLe (h : LftSet.Retarget Ξ' Α Α') {Ξ'' : LftCtx} (hle : Ctx.Le Ξ' Ξ'') :
    LftSet.Retarget Ξ'' Α Α' := fun β hβ => (h β hβ).imp_right hle.lftDead

theorem filterLe_image (hm : LftMorph (Option.map f) Ξ Ξ')
    (h : LftSet.Retarget Ξ' (Α.image (Option.map f)) Α') (μ : Option Lifetime) :
    LftSet.Retarget Ξ' ((LftSet.filterLe Ξ μ Α).image (Option.map f))
      (LftSet.filterLe Ξ' (μ.map f) Α') := by
  intro β hβ
  rcases hm.filterLe_image β hβ with hβ' | hd
  · obtain ⟨hl, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ'
    rcases h γ hγ with hγ' | hdγ
    · exact Or.inl (LftSet.mem_filterLe.mpr ⟨hl, hle, γ, hγ', hβγ⟩)
    · exact Or.inr (hdγ.leDead hβγ)
  · exact Or.inr hd

end LftSet.Retarget

end BorrowCheck.BC

end
