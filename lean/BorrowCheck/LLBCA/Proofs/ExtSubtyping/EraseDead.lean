/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.EraseDead — permissive extended subtyping is
  preserved by erasing dead lifetimes.

  In an extended context `Θ`, replacing by `∅` the lifetimes of a set `Z` that are dead in
  `Θ.ctx` and not forbidden maps a permissive derivation `Θ ⊢ τ ≤ τ'` to one between the
  erased types, in `Θ` itself (`LLBCA.ExtSubtype.eraseDead`). The context does not change:
  a dead lifetime and `∅` are interchangeable in every ordering, and the function-pointer
  rule only reads its endpoints through `replace_dead`, which already identifies them. The
  only rule whose premise context depends on a lifetime of the endpoints is
  ExtForgettable-Cons-Exists (through the index `α^?`); there the premise context with
  `α^?` dead and the one with `∅` derive the same orderings, and the premises are moved
  across by an identity collapse (`LLBCA.ExtForgettable.collapses`).

  This is the lifetime part of the End-monotonicity of the permissive mode: an ending is
  layout-equivalent to the erasure of the ended lifetimes (`Value.EndLifetimes.layoutEquivalent_mapOpt`),
  and the layout part is `LLBCA.ExtSubtype.layoutEx`. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.LayoutEx
public import BorrowCheck.BC.Proofs.FnPtrRStable
public import BorrowCheck.BC.Proofs.StrongEnd.EndLayout

@[expose] public section

open scoped Classical

namespace BorrowCheck.BC

/-! ### The erasure map -/

/-- `eraseLft Z` replaces the lifetimes of `Z` by `∅`. Proof-only. -/
def eraseLft (Z : Finset Lifetime) : Option Lifetime → Option Lifetime
  | some x => if x ∈ Z then none else some x
  | none => none

@[simp] theorem eraseLft_none (Z : Finset Lifetime) : eraseLft Z none = none := rfl

theorem eraseLft_some_of_not_mem {Z : Finset Lifetime} {x : Lifetime} (hx : x ∉ Z) :
    eraseLft Z (some x) = some x := by
  simp [eraseLft, hx]

theorem eraseLft_some_of_mem {Z : Finset Lifetime} {x : Lifetime} (hx : x ∈ Z) :
    eraseLft Z (some x) = none := by
  simp [eraseLft, hx]

/-- The erasure keeps an optional lifetime or erases it. -/
theorem eraseLft_eq_or (Z : Finset Lifetime) (a : Option Lifetime) :
    eraseLft Z a = a ∨ (eraseLft Z a = none ∧ ∃ x ∈ Z, a = some x) := by
  rcases a with _ | x
  · exact Or.inl rfl
  · by_cases hx : x ∈ Z
    · exact Or.inr ⟨eraseLft_some_of_mem hx, x, hx, rfl⟩
    · exact Or.inl (eraseLft_some_of_not_mem hx)

/-- Only `x` reaches `x`. -/
theorem eraseLft_eq_some {Z : Finset Lifetime} {a : Option Lifetime} {x : Lifetime}
    (h : eraseLft Z a = some x) : a = some x := by
  rcases eraseLft_eq_or Z a with he | ⟨he, -⟩
  · rw [← he, h]
  · rw [he] at h; cases h

/-- The erased lifetimes of a context in which they are dead are dead. -/
theorem LftDead.erase {Ξ : LftCtx} {Z : Finset Lifetime}
    {a : Option Lifetime} (h : LftDead Ξ a) : LftDead Ξ (eraseLft Z a) := by
  rcases eraseLft_eq_or Z a with he | ⟨he, -⟩
  · rw [he]; exact h
  · rw [he]; exact .empty

/-- An optional lifetime and its erasure are dead together. -/
theorem LftDead.of_erase {Ξ : LftCtx} {Z : Finset Lifetime} (hZ : ∀ z ∈ Z, ¬ LftLive Ξ z)
    {a : Option Lifetime} (h : LftDead Ξ (eraseLft Z a)) : LftDead Ξ a := by
  rcases eraseLft_eq_or Z a with he | ⟨-, x, hx, rfl⟩
  · rw [he] at h; exact h
  · exact .mem (hZ x hx)

/-- The erasure of dead lifetimes is a collapse morphism of a context into itself. -/
theorem LftMorph.erase {Ξ : LftCtx} {Z : Finset Lifetime} (hZ : ∀ z ∈ Z, ¬ LftLive Ξ z) :
    LftMorph (eraseLft Z) Ξ Ξ := by
  refine ⟨fun k hk => ?_, fun x hx => LftDead.erase (.mem hx), rfl, ⟨Z, fun x hx => ?_⟩⟩
  · rcases eraseLft_eq_or Z (some k.shorter) with hs | ⟨hs, -⟩
    · rcases eraseLft_eq_or Z (some k.longer) with hl | ⟨hl, x, hx, hxe⟩
      · rw [hs, hl]; exact .assum hk
      · rw [hs, hl]
        have hd : LftDead Ξ (some k.longer) := by rw [hxe]; exact .mem (hZ x hx)
        exact .deadLe (LftDead.leDead (LftDead.leDead .empty (.deadLe hd)) (.assum hk))
    · rw [hs]; exact .deadLe .empty
  · exact ⟨eraseLft_some_of_not_mem hx, fun a ha => eraseLft_eq_some ha⟩

/-- Orderings survive the erasure of dead lifetimes. -/
theorem LftLe.erase {Ξ : LftCtx} {Z : Finset Lifetime} (hZ : ∀ z ∈ Z, ¬ LftLive Ξ z)
    {a b : Option Lifetime} (h : LftLe Ξ a b) : LftLe Ξ (eraseLft Z a) (eraseLft Z b) :=
  (LftMorph.erase hZ).lftLe h

/-- A non-forbidden lifetime stays non-forbidden. -/
theorem ExtLftCtx.NotForbidden.erase {Γ : ExtLftCtx} {Z : Finset Lifetime}
    {a : Option Lifetime} (h : Γ.NotForbidden a) : Γ.NotForbidden (eraseLft Z a) :=
  fun x hx => h x (eraseLft_eq_some hx)

/-- A type avoiding the forbidden lifetimes still avoids them once erased. -/
theorem ExtLftCtx.NoForbidden.erase {Γ : ExtLftCtx} {Z : Finset Lifetime} {τ : Value}
    (h : Γ.NoForbidden τ) : Γ.NoForbidden (τ.mapOptLifetimes (eraseLft Z)) :=
  h.mono fun x hx => by
    by_contra hn
    exact Value.not_mem_lifetimes_mapOpt (fun _ ho => eraseLft_eq_some ho) τ hn hx

/-- Erasure removes lifetimes. -/
theorem Value.allLifetimes_erase_subset (Z : Finset Lifetime) (τ : Value) :
    (τ.mapOptLifetimes (eraseLft Z)).allLifetimes ⊆ τ.allLifetimes := fun x hx => by
  by_contra hn
  exact Value.not_mem_allLifetimes_mapOpt (fun _ ho => eraseLft_eq_some ho) τ hn hx

/-- Erasure keeps well-formedness. -/
theorem Value.WellFormedV.erase {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Z : Finset Lifetime} {τ : Value} (h : τ.WellFormedV D Δ) :
    (τ.mapOptLifetimes (eraseLft Z)).WellFormedV D Δ :=
  ⟨(Value.closedIn_mapOptLifetimes_iff _ τ).mpr h.closed,
    (Value.WellFormedL.mapOptLifetimes_iff hD τ _ h.closed).mpr h.toL⟩

/-- Erasure keeps compatibility between well-formed types. -/
theorem Compat.erase {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Z : Finset Lifetime}
    {a b : Value} (h : Compat D a b) (ha : a.WellFormedV D Δ) (hb : b.WellFormedV D Δ) :
    Compat D (a.mapOptLifetimes (eraseLft Z)) (b.mapOptLifetimes (eraseLft Z)) :=
  Compat.mapOptLifetimes hD _ h ha.toL hb.toL ha.closed hb.closed

/-- In a context where the erased lifetimes are dead, `replace_dead` does not see the
    erasure. -/
theorem Value.replaceDead_erase {Ξ : LftCtx} {Z : Finset Lifetime}
    (hZ : ∀ z ∈ Z, ¬ LftLive Ξ z) (γ : Lifetime) (τ : Value) :
    Value.replaceDead Ξ γ (τ.mapOptLifetimes (eraseLft Z)) = Value.replaceDead Ξ γ τ := by
  unfold Value.replaceDead
  rw [Value.mapOptLifetimes_comp]
  refine Value.mapOptLifetimes_congr (f := fun α => Ξ.substDead γ (eraseLft Z α))
    (g := Ξ.substDead γ) (by simp [LftCtx.substDead, LftDead.empty]) τ fun x _ => ?_
  rcases eraseLft_eq_or Z (some x) with he | ⟨he, y, hy, hxy⟩
  · rw [he]
  · rw [he]
    cases hxy
    simp only [LftCtx.substDead, if_pos LftDead.empty, if_pos (LftDead.mem (hZ _ hy))]

/-- Killing an erased lifetime kills nothing more. -/
theorem LftCtx.kill_erase {Ξ : LftCtx} {Z : Finset Lifetime} (hZ : ∀ z ∈ Z, ¬ LftLive Ξ z)
    (a : Option Lifetime) : Ξ.kill (eraseLft Z a) = Ξ.kill a := by
  rcases eraseLft_eq_or Z a with he | ⟨he, x, hx, rfl⟩
  · rw [he]
  · rw [he, LftCtx.kill_eq_of_dead (.mem (hZ x hx))]
    rfl

theorem ExtLftCtx.kill_erase {Γ : ExtLftCtx} {Z : Finset Lifetime}
    (hZ : ∀ z ∈ Z, ¬ LftLive Γ.ctx z) (a : Option Lifetime) :
    Γ.kill (eraseLft Z a) = Γ.kill a := by
  simp only [ExtLftCtx.kill, LftCtx.kill_erase hZ a]

/-! ### The shared-loan index -/

/-- The erased shared-loan index `Α` is in `Α'`, up to dead lifetimes. Proof-only. -/
def EraseAlpha (Z : Finset Lifetime) (Ξ : LftCtx) (Α Α' : LftSet) : Prop :=
  ∀ β ∈ Α, LftDead Ξ (eraseLft Z β) ∨ eraseLft Z β ∈ Α'

namespace EraseAlpha

variable {Z : Finset Lifetime} {Ξ : LftCtx}

theorem image (Α : LftSet) : EraseAlpha Z Ξ Α (Α.image (eraseLft Z)) :=
  fun _ hβ => Or.inr (Finset.mem_image_of_mem _ hβ)

theorem insert {Α Α' : LftSet} (hΑ : EraseAlpha Z Ξ Α Α') (β : Option Lifetime) :
    EraseAlpha Z Ξ (insert β Α) (insert (eraseLft Z β) Α') := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with rfl | hγ
  · exact Or.inr (Finset.mem_insert_self _ _)
  · rcases hΑ γ hγ with hd | hm
    · exact Or.inl hd
    · exact Or.inr (Finset.mem_insert_of_mem hm)

theorem empty (Α' : LftSet) : EraseAlpha Z Ξ ∅ Α' :=
  fun _ hβ => absurd hβ (Finset.notMem_empty _)

theorem ctxLe {Ξ' : LftCtx} {Α Α' : LftSet} (hΑ : EraseAlpha Z Ξ Α Α') (hle : Ctx.Le Ξ Ξ') :
    EraseAlpha Z Ξ' Α Α' := by
  intro β hβ
  rcases hΑ β hβ with hd | hm
  · exact Or.inl (hle.lftDead hd)
  · exact Or.inr hm

theorem filterLe (hZ : ∀ z ∈ Z, ¬ LftLive Ξ z) {Α Α' : LftSet} (hΑ : EraseAlpha Z Ξ Α Α')
    (μ : Option Lifetime) :
    EraseAlpha Z Ξ (LftSet.filterLe Ξ μ Α) (LftSet.filterLe Ξ (eraseLft Z μ) Α') := by
  intro β hβ
  obtain ⟨-, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  by_cases hd : LftDead Ξ (eraseLft Z β)
  · exact Or.inl hd
  · refine Or.inr (LftSet.mem_filterLe.mpr ⟨?_, LftLe.erase hZ hle, ?_⟩)
    · rcases hb : eraseLft Z β with _ | b
      · rw [hb] at hd; exact absurd .empty hd
      · rw [hb] at hd
        exact by_contra fun hn => hd (.mem hn)
    · rcases hΑ γ hγ with hdγ | hmγ
      · exact absurd (LftDead.leDead hdγ (LftLe.erase hZ hβγ)) hd
      · exact ⟨eraseLft Z γ, hmγ, LftLe.erase hZ hβγ⟩

end EraseAlpha

/-! ### Contexts in which the erasure is admissible -/

/-- `Z` can be erased in `Θ`: its lifetimes are dead and not forbidden, and the bindable
    lifetimes of `Θ` are unconstrained when live and among the lifetimes of `Θ` (the
    conditions under which a context with fewer dead constraints can be moved to, by
    `ExtMorph`). Proof-only. -/
structure EraseOk (Z : Finset Lifetime) (Θ : ExtLftCtx) : Prop where
  dead : ∀ z ∈ Z, ¬ LftLive Θ.ctx z
  notF : ∀ z ∈ Z, z ∉ Θ.forbidden
  uncon : ∀ x ∈ Θ.exists, LftLive Θ.ctx x → Θ.ctx.Unconstrained x
  lft : ∀ x ∈ Θ.exists, x ∈ Θ.lifetimes

namespace EraseOk

variable {Z : Finset Lifetime} {Θ : ExtLftCtx}

/-- A context derived from `Θ` with the same lifetime context, fewer bindable and forbidden
    lifetimes, and more consumed ones. -/
theorem sub {Θ' : ExtLftCtx} (h : EraseOk Z Θ) (hctx : Θ'.ctx = Θ.ctx)
    (hE : Θ'.exists ⊆ Θ.exists) (hF : Θ'.forbidden ⊆ Θ.forbidden)
    (hY : Θ.consumed ⊆ Θ'.consumed) : EraseOk Z Θ' := by
  refine ⟨fun z hz => ?_, fun z hz hm => h.notF z hz (hF hm), fun x hx hl => ?_,
    fun x hx => ?_⟩
  · rw [hctx]; exact h.dead z hz
  · rw [hctx] at hl ⊢; exact h.uncon x (hE hx) hl
  · have := h.lft x (hE hx)
    simp only [ExtLftCtx.lifetimes, Finset.mem_union, hctx] at this ⊢
    rcases this with h₁ | h₁
    · exact Or.inl h₁
    · exact Or.inr (hY h₁)

theorem toSeal (h : EraseOk Z Θ) : EraseOk Z Θ.seal :=
  h.sub rfl (by simp [ExtLftCtx.seal, ExtLftCtx.exists])
    (ExtLftCtx.seal_forbidden Θ).subset (by
      intro x hx
      simp only [ExtLftCtx.seal, ExtLftCtx.forbidden, Finset.mem_union]
      exact Or.inr hx)

theorem split (h : EraseOk Z Θ) {Γs : List ExtLftCtx} (hs : Θ.Split Γs) (k : Nat)
    (hk : k < Γs.length) : EraseOk Z Γs[k] :=
  h.sub (hs.1 ⟨k, hk⟩) (ExtMorph.Split.exists_sub hs k hk)
    (ExtLftCtx.Split.forbidden_sub hs k hk) (by
      intro x hx
      have hc : Γs[k].consumed = Θ.consumed ∪ (Θ.exists \ Γs[k].exists) := hs.2.2.2.2 ⟨k, hk⟩
      rw [hc]
      exact Finset.mem_union_left _ hx)

theorem withHide (h : EraseOk Z Θ) {X : Finset Lifetime} (hX : X ⊆ Θ.hide) :
    EraseOk Z (Θ.withHide X) :=
  h.sub rfl (by
      intro x hx
      simp only [ExtLftCtx.withHide, ExtLftCtx.exists, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (hX hx)
      · exact Or.inr hx)
    (by
      intro x hx
      simp only [ExtLftCtx.withHide, ExtLftCtx.forbidden, ExtLftCtx.exists,
        Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl (hX hx))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx)
    (fun _ hx => hx)

theorem withReveal (h : EraseOk Z Θ) {X : Finset Lifetime} (hX : X ⊆ Θ.reveal) :
    EraseOk Z (Θ.withReveal X) :=
  h.sub rfl (by
      intro x hx
      simp only [ExtLftCtx.withReveal, ExtLftCtx.exists, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (hX hx))
    (by
      intro x hx
      simp only [ExtLftCtx.withReveal, ExtLftCtx.forbidden, ExtLftCtx.exists,
        Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (hX hx))
      · exact Or.inr hx)
    (fun _ hx => hx)

/-- Killing a non-forbidden lifetime. -/
theorem kill (h : EraseOk Z Θ) {α : Option Lifetime} (hα : Θ.NotForbidden α) :
    EraseOk Z (Θ.kill α) := by
  have hE : ∀ x, x ∈ (Θ.kill α).exists → x ∈ Θ.exists ∧ LftLive (Θ.ctx.kill α) x := by
    intro x hx
    simp only [ExtLftCtx.kill, ExtLftCtx.exists, Finset.mem_union, Finset.mem_inter] at hx
    rcases hx with ⟨hx, hl⟩ | ⟨hx, hl⟩
    · exact ⟨Finset.mem_union_left _ hx, hl⟩
    · exact ⟨Finset.mem_union_right _ hx, hl⟩
  refine ⟨fun z hz hl => h.dead z hz (ExtMorph.live_of_kill hl), fun z hz hm => ?_,
    fun x hx _ => ?_, fun x hx => ?_⟩
  · refine h.notF z hz ?_
    simp only [ExtLftCtx.kill, ExtLftCtx.forbidden, ExtLftCtx.exists, Finset.mem_union,
      Finset.mem_inter] at hm ⊢
    tauto
  · obtain ⟨hxE, hl⟩ := hE x hx
    exact (h.uncon x hxE (ExtMorph.live_of_kill hl)).kill fun he =>
      hα x he (Finset.mem_union_left _ hxE)
  · simp only [ExtLftCtx.lifetimes, LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (hE x hx).2))

theorem sealKill (h : EraseOk Z Θ) (α : Option Lifetime) : EraseOk Z (Θ.seal.kill α) :=
  ⟨fun z hz hl => h.dead z hz (ExtMorph.live_of_kill hl),
    fun z hz hm => h.notF z hz (ExtLftCtx.forbidden_sealKill Θ α hm),
    fun x hx => by simp [ExtLftCtx.kill, ExtLftCtx.seal, ExtLftCtx.exists] at hx,
    fun x hx => by simp [ExtLftCtx.kill, ExtLftCtx.seal, ExtLftCtx.exists] at hx⟩

/-- The kill-step context of ExtForgettable-MutableBorrow. -/
theorem forgetKill (h : EraseOk Z Θ) {β : Option Lifetime} (hβ : Θ.NotForbidden β) :
    EraseOk Z ⟨(Θ.kill β).ctx, (Θ.kill β).hide, ∅, Θ.consumed ∪ Θ.reveal⟩ := by
  have hk := h.kill hβ
  refine ⟨hk.dead, fun z hz hm => h.notF z hz (ExtLftCtx.forgetKill_forbidden_sub Θ β hm),
    fun x hx hl => hk.uncon x (by
      simp only [ExtLftCtx.exists, Finset.union_empty] at hx
      exact Finset.mem_union_left _ hx) hl, fun x hx => ?_⟩
  have := hk.lft x (by
    simp only [ExtLftCtx.exists, Finset.union_empty] at hx
    exact Finset.mem_union_left _ hx)
  simp only [ExtLftCtx.lifetimes, ExtLftCtx.kill, Finset.mem_union] at this ⊢
  rcases this with h₁ | h₁
  · exact Or.inl h₁
  · exact Or.inr (Or.inl h₁)

/-- Adding constraints whose shorter ends are not forbidden. -/
theorem extendC (h : EraseOk Z Θ) {C : List LftOptConstraint}
    (hC : ∀ c ∈ C, Θ.NotForbidden c.shorter) : EraseOk Z (Θ.extendC C) := by
  have hE : ∀ x, x ∈ (Θ.extendC C).exists →
      x ∈ Θ.exists ∧ LftLive (Θ.ctx.extend [] C) x := by
    intro x hx
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.exists, Finset.mem_union,
      Finset.mem_inter] at hx
    rcases hx with ⟨hx, hl⟩ | ⟨hx, hl⟩
    · exact ⟨Finset.mem_union_left _ hx, hl⟩
    · exact ⟨Finset.mem_union_right _ hx, hl⟩
  refine ⟨fun z hz hl => h.dead z hz (ExtMorph.live_of_extendNil hl), fun z hz hm => ?_,
    fun x hx _ => ?_, fun x hx => ?_⟩
  · refine h.notF z hz ?_
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.forbidden, ExtLftCtx.exists,
      Finset.mem_union, Finset.mem_inter] at hm ⊢
    tauto
  · obtain ⟨hxE, hl⟩ := hE x hx
    exact (h.uncon x hxE (ExtMorph.live_of_extendNil hl)).extendNil fun c hc he =>
      hC c hc x he (Finset.mem_union_left _ hxE)
  · simp only [ExtLftCtx.lifetimes, ExtLftCtx.extendC, ExtLftCtx.extend, LftCtx.lifetimes,
      Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (hE x hx).2))

end EraseOk

/-! ### Constraints with a dead shorter end -/

/-- Adding constraints whose shorter ends are dead keeps the live lifetimes. -/
theorem LftCtx.live_extend_of_dead {Ξ : LftCtx} {C : List LftOptConstraint}
    (hC : ∀ c ∈ C, LftDead Ξ c.shorter) : (Ξ.extend [] C).live = Ξ.live := by
  ext x
  rw [LftCtx.extend_eq_killSet]
  simp only [LftCtx.killSet, Finset.mem_filter]
  constructor
  · rintro ⟨hx, -⟩
    rcases LftCtx.mem_extendPre_live.mp hx with hx | hx
    · exact hx
    · simp at hx
  · intro hx
    refine ⟨LftCtx.mem_extendPre_live.mpr (Or.inl hx), fun ⟨k, hk, _⟩ => ?_⟩
    obtain ⟨hkl, c, hc, hck, -⟩ := LftCtx.mem_extendKilled.mp hk
    have hd := hC c hc
    rw [hck] at hd
    rcases LftCtx.mem_extendPre_live.mp hkl with hkl | hkl
    · exact LftDead.some_iff.mp hd hkl
    · simp at hkl

/-- An erasure morphism into a context where the erased lifetimes are dead is an identity
    morphism. -/
theorem LftMorph.id_of_erase {Ξ Ξ' : LftCtx} {Z : Finset Lifetime}
    (h : LftMorph (eraseLft Z) Ξ Ξ') (hZ : ∀ z ∈ Z, ¬ LftLive Ξ' z) :
    LftMorph (Option.map id) Ξ Ξ' := by
  have hrefl : ∀ a, LftDead Ξ' (eraseLft Z a) → LftDead Ξ' a :=
    fun a ha => LftDead.of_erase hZ ha
  have hfresh : ∀ x : Lifetime, LftMorph.FreshFor (Option.map id) x :=
    fun x => ⟨rfl, fun a ha => by simpa using ha⟩
  refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ⟨∅, fun x _ => hfresh x⟩⟩
  · have hle := h.le k hk
    simp only [Option.map_id, id]
    rcases eraseLft_eq_or Z (some k.shorter) with hs | ⟨hs, -⟩
    · rcases eraseLft_eq_or Z (some k.longer) with hl | ⟨hl, -⟩
      · rw [hs, hl] at hle; exact hle
      · rw [hs, hl] at hle
        exact .deadLe (LftDead.leDead .empty hle)
    · exact .deadLe (hrefl _ (by rw [hs]; exact .empty))
  · simp only [Option.map_id, id]
    exact hrefl _ (h.dead x hx)

/-! ### Helpers for the main induction -/

/-- A component of a closed well-formed type is closed and well formed. -/
local macro "wfc " h:term : tactic =>
  `(tactic| exact Value.WellFormedL.toV $h (by lcv_close))

/-- Bindable lifetimes are kept by the erasure. -/
theorem eraseLft_map_some {Z : Finset Lifetime} {γs : List Lifetime} (h : ∀ γ ∈ γs, γ ∉ Z) :
    (γs.map some).map (eraseLft Z) = γs.map some := by
  rw [List.map_map]
  exact List.map_congr_left fun γ hγ => eraseLft_some_of_not_mem (h γ hγ)

/-- The erasure of the instantiated field types is the instantiation at the erased
    arguments, when the existential lifetimes are kept. -/
theorem TypeDecl.fieldTypes_erase {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat} {αs : List (Option Lifetime)}
    (hlen : αs.length = T_d.lifetimes.length) (τs : List Value) {γs : List Lifetime}
    (hγ : γs.length = (T_d.ctorExists n).length) {Z : Finset Lifetime} (hZ : ∀ γ ∈ γs, γ ∉ Z) :
    T_d.fieldTypes n (αs.map (eraseLft Z)) (τs.map (Value.mapOptLifetimes (eraseLft Z)))
        (γs.map some) =
      (T_d.fieldTypes n αs τs (γs.map some)).map (Value.mapOptLifetimes (eraseLft Z)) := by
  rw [TypeDecl.fieldTypes_mapOpt hD hd hlen τs (by simpa using hγ), eraseLft_map_some hZ]

/-- Entailment of the declared lifetime constraints survives the erasure. -/
theorem AdtLftForgettable.erase {D : DeclCtx} {Ξ : LftCtx} {Z : Finset Lifetime}
    (hZ : ∀ z ∈ Z, ¬ LftLive Ξ z) {T : String} {αs : List (Option Lifetime)}
    (hf : AdtLftForgettable D Ξ T αs) : AdtLftForgettable D Ξ T (αs.map (eraseLft Z)) := by
  obtain ⟨T_d, hd, hcons⟩ := hf
  refine ⟨T_d, hd, fun c hc => ?_⟩
  simpa only [← TypeDecl.lftArg_map (f := eraseLft Z) rfl] using LftLe.erase hZ (hcons c hc)

theorem EraseAlpha.congr {Z : Finset Lifetime} {Ξ Ξ' : LftCtx} {Α Α' : LftSet}
    (h : EraseAlpha Z Ξ Α Α') (he : Ξ' = Ξ) : EraseAlpha Z Ξ' Α Α' := he ▸ h

/-- The field types at the arguments of a well-formed ADT are closed and well formed. -/
theorem TypeDecl.fieldTypes_wellFormedV {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value} {γs : List (Option Lifetime)}
    (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedV D Δ)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs γs).length) :
    (T_d.fieldTypes n αs τs γs)[k].WellFormedV D Δ := by
  have hc := hw.closed
  have hτc : ∀ v ∈ τs, v.Closed := Values.LC_iff.mp (by lcv_close)
  exact (TypeDecl.fieldTypes_wellFormedL hD hd hw.toL k hk (Values.LC_iff.mpr hτc)).toV
    (TypeDecl.fieldTypes_closed hD hd hτc _ (List.getElem_mem hk))

/-! ### Moving the premises of ExtForgettable-Cons-Exists to the `∅` index -/

theorem EraseAlpha.extendNil {Z : Finset Lifetime} {Ξ : LftCtx} {Α Α' : LftSet}
    (h : EraseAlpha Z Ξ Α Α') (C : List LftOptConstraint) :
    EraseAlpha Z (Ξ.extend [] C) Α Α' := by
  intro β hβ
  rcases h β hβ with hd | hm
  · refine Or.inl ?_
    rcases hb : eraseLft Z β with _ | b
    · exact .empty
    · rw [hb] at hd
      exact .mem fun hl => LftDead.some_iff.mp hd (ExtMorph.live_of_extendNil hl)
  · exact Or.inr hm

/-- The children of a split, moved to another context with the same bindable and consumed
    lifetimes, split it. -/
theorem ExtLftCtx.Split.withCtx {Γ Γ' : ExtLftCtx} {Γs : List ExtLftCtx} (hs : Γ.Split Γs)
    (hH : Γ'.hide = Γ.hide) (hR : Γ'.reveal = Γ.reveal) (hY : Γ'.consumed = Γ.consumed) :
    Γ'.Split (Γs.map fun Θk => ⟨Γ'.ctx, Θk.hide, Θk.reveal, Θk.consumed⟩) := by
  obtain ⟨-, h2, h3, h4, h5⟩ := hs
  have hE : Γ'.exists = Γ.exists := by simp only [ExtLftCtx.exists, hH, hR]
  have hk : ∀ k : Fin (Γs.map fun Θk : ExtLftCtx =>
      (⟨Γ'.ctx, Θk.hide, Θk.reveal, Θk.consumed⟩ : ExtLftCtx)).length, k.1 < Γs.length :=
    fun k => by simpa using k.2
  refine ⟨fun k => by simp, fun x hx => ?_, fun x hx => ?_, fun k j hkj => ?_, fun k => ?_⟩
  · obtain ⟨k, -, hx⟩ := Finset.mem_biUnion.mp hx
    simp only [Fin.getElem_fin, List.getElem_map] at hx
    rw [hH]
    exact h2 (Finset.mem_biUnion.mpr ⟨⟨k, hk k⟩, Finset.mem_univ _, hx⟩)
  · obtain ⟨k, -, hx⟩ := Finset.mem_biUnion.mp hx
    simp only [Fin.getElem_fin, List.getElem_map] at hx
    rw [hR]
    exact h3 (Finset.mem_biUnion.mpr ⟨⟨k, hk k⟩, Finset.mem_univ _, hx⟩)
  · have := h4 ⟨k, hk k⟩ ⟨j, hk j⟩ fun he => hkj (Fin.ext (by simpa using congrArg Fin.val he))
    simpa [ExtLftCtx.exists] using this
  · have := h5 ⟨k, hk k⟩
    simp only [Fin.getElem_fin, List.getElem_map] at this ⊢
    rw [hY, hE]
    simpa [ExtLftCtx.exists] using this

/-- Moving a context to another lifetime context into which the identity maps it, the
    bindable lifetimes staying unconstrained. -/
theorem ExtMorph.id_withCtx {Θ : ExtLftCtx} {Ξ : LftCtx}
    (hm : LftMorph (Option.map id) Θ.ctx Ξ)
    (hun : ∀ x ∈ Θ.exists, LftLive Θ.ctx x → Ξ.Unconstrained x)
    (hlt : ∀ x ∈ Θ.exists, x ∈ Θ.lifetimes) :
    ExtMorph id Θ ⟨Ξ, Θ.hide, Θ.reveal, Θ.consumed⟩ :=
  ⟨hm, fun _ hx => hx, fun _ hx => Or.inl hx, fun _ hx => Or.inl hx, fun _ hx => hx,
    fun _ hx => hx, fun _ _ _ _ hxy => hxy, hun, hlt⟩

theorem LftOptConstraint.leEach_map_erase {Z : Finset Lifetime} {a : Lifetime} (ha : a ∈ Z)
    {γs : List Lifetime} (hγ : ∀ γ ∈ γs, γ ∉ Z) :
    (LftOptConstraint.leEach (some a) γs).map (LftMorph.optMap (eraseLft Z)) =
      LftOptConstraint.leEach none γs := by
  simp only [LftOptConstraint.leEach, List.map_map, Function.comp_def, LftMorph.optMap]
  exact List.map_congr_left fun γ hγ' => by
    rw [eraseLft_some_of_mem ha, eraseLft_some_of_not_mem (hγ γ hγ')]

/-! ### The erasure -/

open ExtLftCtx in
mutual

/-- **Erasing dead lifetimes** in a permissive extended derivation: the lifetimes of `Z`,
    dead and not forbidden in `Θ`, become `∅` on both endpoints; the shared-loan index
    follows up to dead lifetimes. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.eraseDead {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Θ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Value}
    (h : LLBCA.ExtSubtype .permissive D Δ Θ Α m τ τ') :
    ∀ ⦃Z : Finset Lifetime⦄, EraseOk Z Θ → τ.WellFormedV D Δ → τ'.WellFormedV D Δ →
      ∀ ⦃Α' : LftSet⦄, EraseAlpha Z Θ.ctx Α Α' →
        LLBCA.ExtSubtype .permissive D Δ Θ Α' m (τ.mapOptLifetimes (eraseLft Z))
          (τ'.mapOptLifetimes (eraseLft Z)) := by
  match h with
  | .refl h₀ h₁ hnf =>
      intro Z _ _ _ Α' _
      subst h₀ h₁
      exact .refl rfl rfl hnf.erase
  | .literalValue h₀ h₁ =>
      intro Z _ _ _ Α' _
      subst h₀ h₁
      simpa [Value.mapOptLifetimes, Literal.Val.toType] using
        (LLBCA.ExtSubtype.literalValue (μ := .permissive) (D := D) (Δ := Δ) (Γ := Θ) (Α := Α')
          (m := m) rfl rfl)
  | .transRule h₀ h₁ =>
      have ih_h₀ := h₀.eraseDead hD
      have ih_h₁ := h₁.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      have hwM := h₀.wellFormedV_fwd hD hw
      exact .transRule (ih_h₀ hZ.toSeal hw hwM hΑ)
        (ih_h₁ hZ.toSeal hwM hw' hΑ)
  | .mutBorrow h₀ h₁ hle hnf hp hc =>
      have ih_hc := hc.eraseDead hD
      have ih_hp := hp.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₀ := hw.closed
      have hc₁ := hw'.closed
      have hl₀ := Value.WellFormedL.mutBorrow_iff.mp hw.toL
      have hl₁ := Value.WellFormedL.mutBorrow_iff.mp hw'.toL
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .mutBorrow rfl rfl (LftLe.erase hZ.dead hle) ⟨hnf.1.erase, hnf.2.erase⟩
        (ih_hp hZ.toSeal (by wfc hl₁.2.1) (by wfc hl₀.2.1) (EraseAlpha.empty _))
        (ih_hc hZ (by wfc hl₀.2.2) (by wfc hl₁.2.2) (hΑ.filterLe hZ.dead _))
  | .shrBorrow h₀ h₁ hle hnf hs =>
      have ih_hs := hs.eraseDead hD
      intro Z hZ hw hw' Α' _
      subst h₀ h₁
      have hc₀ := hw.closed
      have hc₁ := hw'.closed
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .shrBorrow rfl rfl (LftLe.erase hZ.dead hle) ⟨hnf.1.erase, hnf.2.erase⟩
        (ih_hs hZ.toSeal (by wfc Value.WellFormedL.shrBorrow_iff.mp hw.toL)
          (by wfc Value.WellFormedL.shrBorrow_iff.mp hw'.toL) (EraseAlpha.empty _))
  | .mutLoan h₀ h₁ hle hnf hs =>
      have ih_hs := hs.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₀ := hw.closed
      have hc₁ := hw'.closed
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .mutLoan rfl rfl (LftLe.erase hZ.dead hle) ⟨hnf.1.erase, hnf.2.erase⟩
        (ih_hs hZ.toSeal (by wfc Value.WellFormedL.mutLoan_iff.mp hw.toL)
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw'.toL) hΑ)
  | .resBorrow h₀ h₁ ha hb hnf hp hf =>
      have ih_hf := hf.eraseDead hD
      have ih_hp := hp.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₀ := hw.closed
      have hc₁ := hw'.closed
      have hl₀ := Value.WellFormedL.resBorrow_iff.mp hw.toL
      have hl₁ := Value.WellFormedL.resBorrow_iff.mp hw'.toL
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .resBorrow rfl rfl (LftLe.erase hZ.dead ha) (LftLe.erase hZ.dead hb)
        ⟨hnf.1.erase, hnf.2.1.erase, hnf.2.2.1.erase, hnf.2.2.2.erase⟩
        (ih_hp hZ.toSeal (by wfc hl₀.2.1) (by wfc hl₁.2.1) (hΑ.filterLe hZ.dead _))
        (ih_hf hZ.toSeal (by wfc hl₁.2.2) (by wfc hl₀.2.2) (EraseAlpha.empty _))
  | .resBorrowActivate h₀ h₁ hm hd hnf =>
      intro Z hZ _ _ Α' _
      subst h₀ h₁
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .resBorrowActivate rfl rfl hm (LftDead.erase hd) hnf.erase
  | .resBorrowRight h₀ h₁ hnf =>
      intro Z _ _ _ Α' _
      subst h₀ h₁
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .resBorrowRight rfl rfl ⟨hnf.1.erase, hnf.2.erase⟩
  | .resLoan h₀ h₁ ha hb hnf hp hc hf =>
      have ih_hc := hc.eraseDead hD
      have ih_hf := hf.eraseDead hD
      have ih_hp := hp.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₀ := hw.closed
      have hc₁ := hw'.closed
      have hl₀ := Value.WellFormedL.resLoan_iff.mp hw.toL
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw'.toL
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .resLoan rfl rfl (LftLe.erase hZ.dead ha) (LftLe.erase hZ.dead hb)
        ⟨hnf.1.erase, hnf.2.1.erase, hnf.2.2.1.erase, hnf.2.2.2.erase⟩
        (ih_hp hZ.toSeal (by wfc hl₁.2.2.1) (by wfc hl₀.2.2.1) (EraseAlpha.empty _))
        (ih_hc hZ (by wfc hl₀.2.2.2.1) (by wfc hl₁.2.2.2.1)
          (hΑ.filterLe hZ.dead _))
        (ih_hf hZ.toSeal (by wfc hl₀.2.2.2.2) (by wfc hl₁.2.2.2.2) hΑ)
  | .resLoanActivate h₀ h₁ hm hd hle hnf hcf hfg hf =>
      have ih_hf := hf.eraseDead hD
      have ih_hfg := hfg.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₀ := hw.closed
      have hc₁ := hw'.closed
      have hl₀ := Value.WellFormedL.resLoan_iff.mp hw.toL
      have hwc : _ := Value.WellFormedL.toV hl₀.2.2.2.1 (by lcv_close)
      have hwf : _ := Value.WellFormedL.toV hl₀.2.2.2.2 (by lcv_close)
      have hfg' := ih_hfg hZ (fun _ ha => by cases ha)
        (by wfc Value.WellFormedL.mutBorrow_iff.mpr ⟨hl₀.1, hl₀.2.2.1, hl₀.2.2.2.1⟩)
        (EraseAlpha.empty (∅ : LftSet))
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free, eraseLft_none] at hfg' ⊢
      exact .resLoanActivate rfl rfl hm (LftDead.erase hd) (LftLe.erase hZ.dead hle)
        ⟨hnf.1.erase, hnf.2.erase⟩ (Compat.erase hD hcf hwc hwf) hfg'
        (ih_hf hZ.toSeal hwf (by wfc Value.WellFormedL.mutLoan_iff.mp hw'.toL) hΑ)
  | .resLoanDeadRight h₀ h₁ hm hd hnf hnp hnc hpc hcf =>
      intro Z hZ _ hw' Α' _
      subst h₀ h₁
      have hc₁ := hw'.closed
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw'.toL
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .resLoanDeadRight rfl rfl hm (LftDead.erase hd) hnf.erase hnp.erase hnc.erase
        (Compat.erase hD hpc (by wfc hl₁.2.2.1) (by wfc hl₁.2.2.2.1))
        (Compat.erase hD hcf (by wfc hl₁.2.2.2.1) (by wfc hl₁.2.2.2.2))
  | .shrLoan h₀ h₁ hle hnf hs =>
      have ih_hs := hs.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₀ := hw.closed
      have hc₁ := hw'.closed
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .shrLoan rfl rfl (LftLe.erase hZ.dead hle) ⟨hnf.1.erase, hnf.2.erase⟩
        (ih_hs hZ.toSeal (by wfc Value.WellFormedL.shrLoan_iff.mp hw.toL)
          (by wfc Value.WellFormedL.shrLoan_iff.mp hw'.toL) (hΑ.insert _))
  | .shrLoanSubsumed h₀ h₁ hm hβ hle hnf hs =>
      have ih_hs := hs.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₀ := hw.closed
      have ih := ih_hs hZ.toSeal (by wfc Value.WellFormedL.shrLoan_iff.mp hw.toL) hw' hΑ
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      rcases hΑ _ hβ with hd | hm'
      · exact .shrLoanDeadLeft rfl rfl hm (LftDead.leDead hd (LftLe.erase hZ.dead hle)) ih
      · exact .shrLoanSubsumed rfl rfl hm hm' (LftLe.erase hZ.dead hle)
          ⟨hnf.1.erase, hnf.2.erase⟩ ih
  | .box h₀ h₁ hs =>
      have ih_hs := hs.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₀ := hw.closed
      have hc₁ := hw'.closed
      simp only [Value.mapOptLifetimes]
      exact .box rfl rfl (ih_hs hZ (by wfc Value.WellFormedL.box_iff.mp hw.toL)
        (by wfc Value.WellFormedL.box_iff.mp hw'.toL) hΑ)
  | .bot h₀ h₁ hf hc hm =>
      have ih_hf := hf.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₁ := hw'.closed
      have hwb : _ := Value.WellFormedL.toV (Value.WellFormedL.bot_iff.mp hw'.toL) (by lcv_close)
      simp only [Value.mapOptLifetimes]
      refine .bot rfl rfl (ih_hf hZ (fun _ ha => by cases ha) hw hΑ)
        (Compat.erase hD hc hwb hw) fun hm' => ?_
      obtain ⟨τ'', rfl⟩ := hm hm'
      exact ⟨τ''.mapOptLifetimes (eraseLft Z), by simp only [Value.mapOptLifetimes]⟩
  | .mutLoanDeadLeft h₀ h₁ hm hd hs =>
      have ih_hs := hs.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₀ := hw.closed
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .mutLoanDeadLeft rfl rfl hm (LftDead.erase hd)
        (ih_hs hZ (by wfc Value.WellFormedL.mutLoan_iff.mp hw.toL) hw' hΑ)
  | .shrLoanDeadLeft h₀ h₁ hm hd hs =>
      have ih_hs := hs.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₀ := hw.closed
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .shrLoanDeadLeft rfl rfl hm (LftDead.erase hd)
        (ih_hs hZ.toSeal (by wfc Value.WellFormedL.shrLoan_iff.mp hw.toL) hw' hΑ)
  | .mutLoanRight h₀ h₁ hm hnfα hs hf =>
      have ih_hf := hf.eraseDead hD
      have ih_hs := hs.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₁ := hw'.closed
      have hs' := ih_hs (hZ.sealKill _) hw
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw'.toL) (hΑ.ctxLe (Ctx.Le.kill_self _ _))
      rw [← ExtLftCtx.kill_erase (Γ := Θ.seal) hZ.dead] at hs'
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .mutLoanRight rfl rfl hm hnfα.erase hs'
        (ih_hf hZ (fun _ ha => by cases ha) hw hΑ)
  | .mutLoanSame h₀ h₁ hnf hs =>
      have ih_hs := hs.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₁ := hw'.closed
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .mutLoanSame rfl rfl hnf.erase
        (ih_hs hZ.toSeal hw (by wfc Value.WellFormedL.mutLoan_iff.mp hw'.toL) hΑ)
  | .shrLoanRight h₀ h₁ hnf hs =>
      have ih_hs := hs.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₁ := hw'.closed
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .shrLoanRight rfl rfl hnf.erase
        (ih_hs hZ.toSeal hw (by wfc Value.WellFormedL.shrLoan_iff.mp hw'.toL)
          (hΑ.insert _))
  | @LLBCA.ExtSubtype.tuple _ _ _ _ _ _ _ _ τs τs' Γs h₀ h₁ hlen hsplit hlenΓ hall =>
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₀ := hw.closed
      have hc₁ := hw'.closed
      have hl₀ := Value.WellFormedL.tuple_iff.mp hw.toL
      have hl₁ := Value.WellFormedL.tuple_iff.mp hw'.toL
      simp only [Value.mapOptLifetimes]
      refine .tuple rfl rfl (by simpa using hlen) hsplit (by simpa using hlenΓ) fun i hi => ?_
      have hi' : i < τs.length := by simpa using hi
      have hi₁ : i < τs'.length := hlen ▸ hi'
      have hiΓ : i < Γs.length := by omega
      simpa only [List.getElem_map] using (hall i hi').eraseDead hD (hZ.split hsplit i hiΓ)
        ((hl₀ _ (List.getElem_mem hi')).toV (by lcv_close))
        ((hl₁ _ (List.getElem_mem hi₁)).toV (by lcv_close))
        (hΑ.congr (ExtLftCtx.Split.ctx_eq hsplit i hiΓ))
  | @LLBCA.ExtSubtype.adt _ _ _ _ _ _ _ _ T T_d αs αs' τs τs' h₀ h₁ hd hlenα hlenτ hα hnfα hnfτ
      hτ =>
      intro Z hZ hw hw' Α' _
      subst h₀ h₁
      have hc₀ := hw.closed
      have hc₁ := hw'.closed
      have hl₀ := (Value.WellFormedL.adt_iff.mp hw.toL).2
      have hl₁ := (Value.WellFormedL.adt_iff.mp hw'.toL).2
      simp only [Value.mapOptLifetimes_adt_ofOpt]
      refine .adt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
        (fun i hi => ?_) (fun j hj => ?_) (fun j hj => ?_)
      · have hi' : i < αs.length := by simpa using hi
        simpa only [List.getElem_map] using (LftMorph.erase hZ.dead).lftComp (hα i hi')
      · have hi' : i < αs.length := by simpa using hi
        simp only [List.getElem_map]
        exact ⟨(hnfα i hi').1.erase, (hnfα i hi').2.erase⟩
      · have hj' : j < τs.length := by simpa using hj
        simp only [List.getElem_map]
        exact ⟨(hnfτ j hj').1.erase, (hnfτ j hj').2.erase⟩
      · have hj' : j < τs.length := by simpa using hj
        have hj₁ : j < τs'.length := hlenτ ▸ hj'
        simpa only [List.getElem_map] using (hτ j hj').eraseDead hD hZ.toSeal
          ((hl₀ _ (List.getElem_mem hj')).toV (by lcv_close))
          ((hl₁ _ (List.getElem_mem hj₁)).toV (by lcv_close))
  | @LLBCA.ExtSubtype.cons _ _ _ _ _ _ _ _ T n τs τs' υs υs' Γs h₀ h₁ hlenτ hct hlenυ hsplit hlenΓ
      hall =>
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₀ := hw.closed
      have hc₁ := hw'.closed
      have hl₀ := Value.WellFormedL.cons_iff.mp hw.toL
      have hl₁ := Value.WellFormedL.cons_iff.mp hw'.toL
      simp only [Value.mapOptLifetimes]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ) hsplit
        (by simpa using hlenΓ) fun k hk => ?_
      · have hj' : j < τs.length := by simpa using hj
        have hj₁ : j < τs'.length := hlenτ ▸ hj'
        simpa only [List.getElem_map] using Compat.erase hD (hct j hj')
          ((hl₀.1 _ (List.getElem_mem hj')).toV (by lcv_close))
          ((hl₁.1 _ (List.getElem_mem hj₁)).toV (by lcv_close))
      · have hk' : k < υs.length := by simpa using hk
        have hk₁ : k < υs'.length := hlenυ ▸ hk'
        have hkΓ : k < Γs.length := by omega
        simpa only [List.getElem_map] using (hall k hk').eraseDead hD (hZ.split hsplit k hkΓ)
          ((hl₀.2.2 _ (List.getElem_mem hk')).toV (by lcv_close))
          ((hl₁.2.2 _ (List.getElem_mem hk₁)).toV (by lcv_close))
          (hΑ.congr (ExtLftCtx.Split.ctx_eq hsplit k hkΓ))
  | @LLBCA.ExtSubtype.consAdt _ _ _ _ _ _ _ _ T T_d n αs' τs τs' υs τf γs Γs h₀ h₁ hd hlenα hlenτ
      hct hn hlenγ hγ hnd hnfα hnfτ hτf hlenυ hsplit hlenΓ hall =>
      have ih_hall := fun a0 a1 a2 => (hall a0 a1 a2).eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁ hτf
      have hc₀ := hw.closed
      have hc₁ := hw'.closed
      have hl₀ := Value.WellFormedL.cons_iff.mp hw.toL
      have hl₁ := (Value.WellFormedL.adt_iff.mp hw'.toL).2
      have hγZ : ∀ γ ∈ γs, γ ∉ Z := fun γ hγ' hz => hZ.notF γ hz (by
        simp only [ExtLftCtx.forbidden, ExtLftCtx.exists, Finset.mem_union]
        exact Or.inl (Or.inl (hγ (List.mem_toFinset.mpr hγ'))))
      have hZW := hZ.withHide (X := Θ.hide \ γs.toFinset) Finset.sdiff_subset
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimes_adt_ofOpt]
      refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun j hj => ?_)
        hn hlenγ hγ hnd (fun i hi => ?_) (fun j hj => ?_)
        (TypeDecl.fieldTypes_erase hD hd hlenα τs' hlenγ hγZ) (by simpa using hlenυ) hsplit
        (by simpa using hlenΓ) fun k hk hk' => ?_
      · have hj' : j < τs.length := by simpa using hj
        have hj₁ : j < τs'.length := hlenτ ▸ hj'
        simpa only [List.getElem_map] using Compat.erase hD (hct j hj')
          ((hl₀.1 _ (List.getElem_mem hj')).toV (by lcv_close))
          ((hl₁ _ (List.getElem_mem hj₁)).toV (by lcv_close))
      · have hi' : i < αs'.length := by simpa using hi
        simp only [List.getElem_map]
        exact (hnfα i hi').erase
      · have hj' : j < τs'.length := by simpa using hj
        simp only [List.getElem_map]
        exact (hnfτ j hj').erase
      · have hk₀ : k < υs.length := by simpa using hk
        have hk₁ : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length := by simpa using hk'
        have hkΓ : k < Γs.length := by omega
        simpa only [List.getElem_map] using (ih_hall k hk₀ hk₁)
          (hZW.split hsplit k hkΓ) ((hl₀.2.2 _ (List.getElem_mem hk₀)).toV (by lcv_close))
          (TypeDecl.fieldTypes_wellFormedV hD hd hw' k hk₁)
          (hΑ.congr (ExtLftCtx.Split.ctx_eq hsplit k hkΓ))
  | @LLBCA.ExtSubtype.adtStruct _ _ _ _ _ _ _ _ T T_d αs τs τs' υs τf γs Γs h₀ h₁ hd hlenα hone
      hlenτ hct hlenγ hγ hnd hnfα hnfτ hτf hlenυ hsplit hlenΓ hall =>
      have ih_hall := fun a0 a1 a2 => (hall a0 a1 a2).eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁ hτf
      have hc₀ := hw.closed
      have hc₁ := hw'.closed
      have hl₀ := (Value.WellFormedL.adt_iff.mp hw.toL).2
      have hl₁ := Value.WellFormedL.cons_iff.mp hw'.toL
      have hγZ : ∀ γ ∈ γs, γ ∉ Z := fun γ hγ' hz => hZ.notF γ hz (by
        simp only [ExtLftCtx.forbidden, ExtLftCtx.exists, Finset.mem_union]
        exact Or.inl (Or.inr (hγ (List.mem_toFinset.mpr hγ'))))
      have hZW := hZ.withReveal (X := Θ.reveal \ γs.toFinset) Finset.sdiff_subset
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimes_adt_ofOpt]
      refine .adtStruct rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ)
        (fun j hj => ?_) hlenγ hγ hnd (fun i hi => ?_) (fun j hj => ?_)
        (TypeDecl.fieldTypes_erase hD hd hlenα τs hlenγ hγZ) (by simpa using hlenυ) hsplit
        (by simpa using hlenΓ) fun k hk hk' => ?_
      · have hj' : j < τs.length := by simpa using hj
        have hj₁ : j < τs'.length := hlenτ ▸ hj'
        simpa only [List.getElem_map] using Compat.erase hD (hct j hj')
          ((hl₀ _ (List.getElem_mem hj')).toV (by lcv_close))
          ((hl₁.1 _ (List.getElem_mem hj₁)).toV (by lcv_close))
      · have hi' : i < αs.length := by simpa using hi
        simp only [List.getElem_map]
        exact (hnfα i hi').erase
      · have hj' : j < τs.length := by simpa using hj
        simp only [List.getElem_map]
        exact (hnfτ j hj').erase
      · have hk₀ : k < υs.length := by simpa using hk
        have hk₁ : k < (T_d.fieldTypes 0 αs τs (γs.map some)).length := by simpa using hk'
        have hkΓ : k < Γs.length := by omega
        simpa only [List.getElem_map] using (ih_hall k hk₀ hk₁)
          (hZW.split hsplit k hkΓ) (TypeDecl.fieldTypes_wellFormedV hD hd hw k hk₁)
          ((hl₁.2.2 _ (List.getElem_mem hk₀)).toV (by lcv_close))
          (hΑ.congr (ExtLftCtx.Split.ctx_eq hsplit k hkΓ))
  | .fnPtr hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat hargs hret =>
      intro Z hZ _ _ Α' _
      have hA : ∀ X : Finset Lifetime, X ∪ (τ.mapOptLifetimes (eraseLft Z)).allLifetimes ∪
          (τ'.mapOptLifetimes (eraseLft Z)).allLifetimes ⊆ X ∪ τ.allLifetimes ∪ τ'.allLifetimes :=
        fun X => Finset.union_subset_union
          (Finset.union_subset_union (subset_refl X) (Value.allLifetimes_erase_subset Z τ))
          (Value.allLifetimes_erase_subset Z τ')
      exact .fnPtr hnf₀.erase hnf₁.erase (fun hm => hγ (hA _ hm)) hΓ₁
        (by rw [Value.replaceDead_erase hZ.dead]; exact hv₀)
        (by rw [Value.replaceDead_erase hZ.dead]; exact hv₁) hlen (hfr.mono (hA _)) hC' hΓ₂
        (fun hm => hδ (hA _ hm)) hΓ₃ hιlen hιlive hC hsat hargs hret
  | .symbolicElim h₀ h₁ hm =>
      intro Z _ _ _ Α' _
      subst h₀ h₁
      simp only [Value.mapOptLifetimes]
      exact .symbolicElim rfl rfl hm
  | .symbolicSubtype h₀ h₁ hm hs =>
      have ih_hs := hs.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hwl : ∀ l : Literal.Ty, (Value.lit l).WellFormedV D Δ := fun l =>
        Value.WellFormedL.toV (by rw [Value.WellFormedL]; trivial) (by lcv_close)
      have ih := ih_hs hZ (hwl _) (hwl _) hΑ
      simp only [Value.mapOptLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl hm ih
  | .ifThenElse h₀ h₁ hs₀ hs₁ =>
      have ih_hs₀ := hs₀.eraseDead hD
      have ih_hs₁ := hs₁.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₀ := hw.closed
      have hc₁ := hw'.closed
      have hl₀ := Value.WellFormedL.ifThenElse_iff.mp hw.toL
      have hl₁ := Value.WellFormedL.ifThenElse_iff.mp hw'.toL
      simp only [Value.mapOptLifetimes]
      exact .ifThenElse rfl rfl (ih_hs₀ hZ (by wfc hl₀.2.1) (by wfc hl₁.2.1) hΑ)
        (ih_hs₁ hZ (by wfc hl₀.2.2) (by wfc hl₁.2.2) hΑ)
  | .sharedShrLoanLeft hm h₀ h₁ hs =>
      have ih_hs := hs.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₀ := hw.closed
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .sharedShrLoanLeft hm rfl rfl
        (ih_hs hZ.toSeal (by wfc Value.WellFormedL.shrLoan_iff.mp hw.toL) hw' hΑ)
  | .sharedBot hm h₀ h₁ hc =>
      intro Z _ hw hw' Α' _
      subst h₀ h₁
      have hc₁ := hw'.closed
      simp only [Value.mapOptLifetimes]
      exact .sharedBot hm rfl rfl (Compat.erase hD hc hw
        (by wfc Value.WellFormedL.bot_iff.mp hw'.toL))
  | .sharedMutLoanRight hm h₀ h₁ hnfα hs =>
      have ih_hs := hs.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₁ := hw'.closed
      have hs' := ih_hs (hZ.sealKill _) hw
        (by wfc Value.WellFormedL.mutLoan_iff.mp hw'.toL) (hΑ.ctxLe (Ctx.Le.kill_self _ _))
      rw [← ExtLftCtx.kill_erase (Γ := Θ.seal) hZ.dead] at hs'
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .sharedMutLoanRight hm rfl rfl hnfα.erase hs'
  | .sharedResLoan hm h₀ h₁ ha hb hnf hpc hc hf =>
      have ih_hc := hc.eraseDead hD
      have ih_hf := hf.eraseDead hD
      intro Z hZ hw hw' Α' hΑ
      subst h₀ h₁
      have hc₀ := hw.closed
      have hc₁ := hw'.closed
      have hl₀ := Value.WellFormedL.resLoan_iff.mp hw.toL
      have hl₁ := Value.WellFormedL.resLoan_iff.mp hw'.toL
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .sharedResLoan hm rfl rfl (LftLe.erase hZ.dead ha) (LftLe.erase hZ.dead hb)
        ⟨hnf.1.erase, hnf.2.1.erase, hnf.2.2.1.erase, hnf.2.2.2.erase⟩
        (Compat.erase hD hpc (by wfc hl₀.2.2.1) (by wfc hl₁.2.2.1))
        (ih_hc hZ (by wfc hl₀.2.2.2.1) (by wfc hl₁.2.2.2.1)
          (hΑ.filterLe hZ.dead _))
        (ih_hf hZ.toSeal (by wfc hl₀.2.2.2.2) (by wfc hl₁.2.2.2.2) hΑ)
  | .sharedResLoanActivate hm h₀ h₁ hd hnf hpc hcf =>
      intro Z hZ hw _ Α' _
      subst h₀ h₁
      have hc₀ := hw.closed
      have hl₀ := Value.WellFormedL.resLoan_iff.mp hw.toL
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .sharedResLoanActivate hm rfl rfl (LftDead.erase hd) hnf.erase
        (Compat.erase hD hpc (by wfc hl₀.2.2.1) (by wfc hl₀.2.2.2.1))
        (Compat.erase hD hcf (by wfc hl₀.2.2.2.1) (by wfc hl₀.2.2.2.2))

/-- Erasing dead lifetimes in the variance-indexed judgement. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtypeV.eraseDead {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Θ : ExtLftCtx} {m : SubtypeMode} {p : Variance} {τ τ' : Value}
    (h : LLBCA.ExtSubtypeV .permissive D Δ Θ m p τ τ') :
    ∀ ⦃Z : Finset Lifetime⦄, EraseOk Z Θ → τ.WellFormedV D Δ → τ'.WellFormedV D Δ →
      LLBCA.ExtSubtypeV .permissive D Δ Θ m p (τ.mapOptLifetimes (eraseLft Z))
        (τ'.mapOptLifetimes (eraseLft Z)) := by
  match h with
  | .covariant hs =>
      have ih_hs := hs.eraseDead hD
      intro Z hZ hw hw'
      exact .covariant (ih_hs hZ hw hw' (EraseAlpha.empty _))
  | .contravariant hs =>
      have ih_hs := hs.eraseDead hD
      intro Z hZ hw hw'
      exact .contravariant (ih_hs hZ hw' hw (EraseAlpha.empty _))
  | .invariant hs hs' =>
      have ih_hs := hs.eraseDead hD
      have ih_hs' := hs'.eraseDead hD
      intro Z hZ hw hw'
      exact .invariant (ih_hs hZ hw hw' (EraseAlpha.empty _))
        (ih_hs' hZ hw' hw (EraseAlpha.empty _))

/-- Erasing dead lifetimes in extended forgettability; the borrow lifetime is erased too. -/
theorem _root_.BorrowCheck.LLBCA.ExtForgettable.eraseDead {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Θ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet} {inside : Bool}
    {τ : Value} (h : LLBCA.ExtForgettable .permissive D Δ Θ α Α inside τ) :
    ∀ ⦃Z : Finset Lifetime⦄, EraseOk Z Θ → Θ.NotForbidden α → τ.WellFormedV D Δ →
      ∀ ⦃Α' : LftSet⦄, EraseAlpha Z Θ.ctx Α Α' →
        LLBCA.ExtForgettable .permissive D Δ Θ (eraseLft Z α) Α' inside
          (τ.mapOptLifetimes (eraseLft Z)) := by
  match h with
  | .subtype hs h₁ h₂ =>
      have ih_h₁ := h₁.eraseDead hD
      have ih_h₂ := h₂.eraseDead hD
      intro Z hZ hα hw Α' hΑ
      have hwM := h₁.wellFormedV_fwd hD hw
      have hZ₁ := hZ.split hs 0 (by simp)
      have hZ₂ := hZ.split hs 1 (by simp)
      have he₁ := ExtLftCtx.Split.ctx_eq hs 0 (by simp)
      have he₂ := ExtLftCtx.Split.ctx_eq hs 1 (by simp)
      have hf₂ := ExtLftCtx.Split.forbidden_sub hs 1 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hZ₁ hZ₂ he₁ he₂ hf₂
      exact .subtype hs (ih_h₁ hZ₁ hw hwM (hΑ.congr he₁))
        (ih_h₂ hZ₂ (hα.mono hf₂) hwM (hΑ.congr he₂))
  | .var hv hc =>
      intro Z _ _ _ Α' _
      subst hv
      simp only [Value.mapOptLifetimes]
      exact .var rfl hc
  | .box hv hf =>
      have ih_hf := hf.eraseDead hD
      intro Z hZ hα hw Α' hΑ
      subst hv
      have hc₀ := hw.closed
      simp only [Value.mapOptLifetimes]
      exact .box rfl (ih_hf hZ hα (by wfc Value.WellFormedL.box_iff.mp hw.toL) hΑ)
  | .lit hv =>
      intro Z _ _ _ Α' _
      subst hv
      simp only [Value.mapOptLifetimes]
      exact .lit rfl
  | .shrBorrow hv hnf =>
      intro Z _ _ _ Α' _
      subst hv
      have hn := hnf.erase (Z := Z)
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free] at hn ⊢
      exact .shrBorrow rfl hn
  | .bot hv =>
      intro Z _ _ _ Α' _
      subst hv
      simp only [Value.mapOptLifetimes]
      exact .bot rfl
  | .fnPtr hv hnf =>
      intro Z _ _ _ Α' _
      subst hv
      have hn := hnf.erase (Z := Z)
      simp only [Value.mapOptLifetimes] at hn ⊢
      exact .fnPtr rfl hn
  | @LLBCA.ExtForgettable.tuple _ _ _ _ _ _ _ _ τs Γs hv hsplit hlenΓ hall =>
      intro Z hZ hα hw Α' hΑ
      subst hv
      have hc₀ := hw.closed
      have hl₀ := Value.WellFormedL.tuple_iff.mp hw.toL
      simp only [Value.mapOptLifetimes]
      refine .tuple rfl hsplit (by simpa using hlenΓ) fun i hi => ?_
      have hi' : i < τs.length := by simpa using hi
      have hiΓ : i < Γs.length := by omega
      simpa only [List.getElem_map] using (hall i hi').eraseDead hD (hZ.split hsplit i hiΓ)
        (hα.mono (ExtLftCtx.Split.forbidden_sub hsplit i hiΓ))
        ((hl₀ _ (List.getElem_mem hi')).toV (by lcv_close))
        (hΑ.congr (ExtLftCtx.Split.ctx_eq hsplit i hiΓ))
  | .mutLoan hv hnf hf hside =>
      have ih_hf := hf.eraseDead hD
      intro Z hZ hα hw Α' hΑ
      subst hv
      have hc₀ := hw.closed
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .mutLoan rfl hnf.erase
        (ih_hf hZ.toSeal (hα.mono (ExtLftCtx.seal_forbidden Θ).subset)
          (by wfc Value.WellFormedL.mutLoan_iff.mp hw.toL) hΑ)
        (hside.imp_right LftDead.erase)
  | .shrLoan hv hnf hf hside =>
      have ih_hf := hf.eraseDead hD
      intro Z hZ hα hw Α' hΑ
      subst hv
      have hc₀ := hw.closed
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      refine .shrLoan rfl hnf.erase
        (ih_hf hZ.toSeal (hα.mono (ExtLftCtx.seal_forbidden Θ).subset)
          (by wfc Value.WellFormedL.shrLoan_iff.mp hw.toL) (hΑ.insert _)) ?_
      rcases hside with hin | hd | ⟨γ, hγ, hnγ, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl (LftDead.erase hd))
      · rcases hΑ γ hγ with hdγ | hmγ
        · exact Or.inr (Or.inl (LftDead.leDead hdγ (LftLe.erase hZ.dead hle)))
        · exact Or.inr (Or.inr ⟨eraseLft Z γ, hmγ, hnγ.erase, LftLe.erase hZ.dead hle⟩)
  | .mutBorrow hv hnf hnp hs hf =>
      have ih_hf := hf.eraseDead hD
      have ih_hs := hs.eraseDead hD
      intro Z hZ _ hw Α' hΑ
      subst hv
      have hc₀ := hw.closed
      have hl₀ := Value.WellFormedL.mutBorrow_iff.mp hw.toL
      have hs' := ih_hs (hZ.forgetKill hnf) (by wfc hl₀.2.2) (by wfc hl₀.2.1)
        (EraseAlpha.empty (∅ : LftSet))
      rw [← ExtLftCtx.kill_erase hZ.dead] at hs'
      have hf' := ih_hf hZ hnf (by wfc hl₀.2.2) (hΑ.filterLe hZ.dead _)
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .mutBorrow rfl hnf.erase hnp.erase hs' hf'
  | .resBorrow hv hf =>
      have ih_hf := hf.eraseDead hD
      intro Z hZ hα hw Α' hΑ
      subst hv
      have hc₀ := hw.closed
      have hl₀ := Value.WellFormedL.resBorrow_iff.mp hw.toL
      have ih := ih_hf hZ hα
        (by wfc Value.WellFormedL.mutBorrow_iff.mpr ⟨hl₀.1.symm, hl₀.2.2, hl₀.2.1⟩) hΑ
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free] at ih ⊢
      exact .resBorrow rfl ih
  | .resLoan hv hb hl =>
      have ih_hb := hb.eraseDead hD
      have ih_hl := hl.eraseDead hD
      intro Z hZ hα hw Α' hΑ
      subst hv
      have hc₀ := hw.closed
      have hl₀ := Value.WellFormedL.resLoan_iff.mp hw.toL
      have ihb := ih_hb hZ hα
        (by wfc Value.WellFormedL.mutBorrow_iff.mpr ⟨hl₀.1, hl₀.2.2.1, hl₀.2.2.2.1⟩) hΑ
      have ihl := ih_hl hZ hα
        (by wfc Value.WellFormedL.mutLoan_iff.mpr hl₀.2.2.2.2) hΑ
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free] at ihb ihl ⊢
      exact .resLoan rfl ihb ihl
  | @LLBCA.ExtForgettable.adt _ _ _ _ _ _ _ _ T T_d αs' τs hv hd hlenα hlenτ hnfα hnfτ hlft
      hsel =>
      intro Z hZ _ hw Α' _
      subst hv
      have hc₀ := hw.closed
      have hl₀ := (Value.WellFormedL.adt_iff.mp hw.toL).2
      simp only [Value.mapOptLifetimes_adt_ofOpt]
      refine .adt rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
        (fun j hj => ?_) (AdtLftForgettable.erase hZ.dead hlft) fun j hj hfj => ?_
      · have hi' : i < αs'.length := by simpa using hi
        simp only [List.getElem_map]
        exact (hnfα i hi').erase
      · have hj' : j < τs.length := by simpa using hj
        simp only [List.getElem_map]
        exact (hnfτ j hj').erase
      · have hj' : j < τs.length := by simpa using hj
        simpa only [List.getElem_map, eraseLft_none] using (hsel j hj' hfj).eraseDead hD
          hZ.toSeal (fun _ ha => by cases ha) ((hl₀ _ (List.getElem_mem hj')).toV (by lcv_close))
          (EraseAlpha.empty _)
  | @LLBCA.ExtForgettable.cons _ _ _ _ _ _ _ _ T T_d n τs υs Γs hv hd hlenτ hn hlenυ hsplit hlenΓ
      hall =>
      intro Z hZ hα hw Α' hΑ
      subst hv
      have hc₀ := hw.closed
      have hl₀ := Value.WellFormedL.cons_iff.mp hw.toL
      simp only [Value.mapOptLifetimes]
      refine .cons rfl hd (by simpa using hlenτ) hn (by simpa using hlenυ) hsplit
        (by simpa using hlenΓ) fun k hk => ?_
      have hk' : k < υs.length := by simpa using hk
      have hkΓ : k < Γs.length := by omega
      simpa only [List.getElem_map] using (hall k hk').eraseDead hD (hZ.split hsplit k hkΓ)
        (hα.mono (ExtLftCtx.Split.forbidden_sub hsplit k hkΓ))
        ((hl₀.2.2 _ (List.getElem_mem hk')).toV (by lcv_close))
        (hΑ.congr (ExtLftCtx.Split.ctx_eq hsplit k hkΓ))
  | @LLBCA.ExtForgettable.consExists _ _ _ _ _ _ _ _ _ T T_d n τs υs γs Γs hv hd hlenτ hn hlenυ
      hlenγ hγ hnd hΓ' hsplit hlenΓ hall =>
      have ih_hall := fun a0 a1 => (hall a0 a1).eraseDead hD
      intro Z hZ hα hw Α' hΑ
      subst hv hΓ'
      have hc₀ := hw.closed
      have hl₀ := Value.WellFormedL.cons_iff.mp hw.toL
      have hγZ : ∀ γ ∈ γs, γ ∉ Z := fun γ hγ' hz => hZ.notF γ hz (by
        simp only [ExtLftCtx.forbidden, ExtLftCtx.exists, Finset.mem_union]
        exact Or.inl (Or.inl (hγ (List.mem_toFinset.mpr hγ'))))
      have hfW : (Θ.withHide (Θ.hide \ γs.toFinset)).forbidden ⊆ Θ.forbidden := by
        intro x hx
        simp only [ExtLftCtx.withHide, ExtLftCtx.forbidden, ExtLftCtx.exists, Finset.mem_union,
          Finset.mem_sdiff] at hx ⊢
        rcases hx with (hx | hx) | hx
        · exact Or.inl (Or.inl hx.1)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx
      have hfE : ∀ C : List LftOptConstraint,
          ((Θ.withHide (Θ.hide \ γs.toFinset)).extendC C).forbidden ⊆ Θ.forbidden := by
        intro C x hx
        refine hfW ?_
        simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.forbidden, ExtLftCtx.exists,
          Finset.mem_union, Finset.mem_inter] at hx ⊢
        rcases hx with (hx | hx) | hx
        · exact Or.inl (Or.inl hx.1)
        · exact Or.inl (Or.inr hx.1)
        · exact Or.inr hx
      have hZW := hZ.withHide (X := Θ.hide \ γs.toFinset) Finset.sdiff_subset
      have hZ₁ := hZW.extendC (C := LftOptConstraint.leEach α γs) fun c hc => by
        obtain ⟨g, -, rfl⟩ := List.mem_map.mp hc
        exact hα.mono hfW
      have ihk : ∀ k (hk : k < υs.length) (hkΓ : k < Γs.length),
          LLBCA.ExtForgettable .permissive D Δ Γs[k] (eraseLft Z α) Α' inside
            (υs[k].mapOptLifetimes (eraseLft Z)) := fun k hk hkΓ =>
        ih_hall k hk (hZ₁.split hsplit k hkΓ)
          (hα.mono ((ExtLftCtx.Split.forbidden_sub hsplit k hkΓ).trans (hfE _)))
          ((hl₀.2.2 _ (List.getElem_mem hk)).toV (by lcv_close))
          ((hΑ.extendNil (LftOptConstraint.leEach α γs)).congr
            (ExtLftCtx.Split.ctx_eq hsplit k hkΓ))
      simp only [Value.mapOptLifetimes]
      rcases eraseLft_eq_or Z α with he | ⟨he, a, ha, rfl⟩
      · rw [he] at ihk ⊢
        exact .consExists rfl hd (by simpa using hlenτ) hn (by simpa using hlenυ) hlenγ hγ hnd rfl
          hsplit (by simpa using hlenΓ) fun k hk => by
            have hk' : k < υs.length := by simpa using hk
            simpa only [List.getElem_map] using ihk k hk' (by omega)
      · rw [he] at ihk ⊢
        have hlive₁ := LftCtx.live_extend_of_dead
          (Ξ := (Θ.withHide (Θ.hide \ γs.toFinset)).ctx) (C := LftOptConstraint.leEach (some a) γs)
          fun c hc => by
            obtain ⟨g, -, rfl⟩ := List.mem_map.mp hc
            exact .mem (hZ.dead a ha)
        have hlive₂ := LftCtx.live_extend_of_dead
          (Ξ := (Θ.withHide (Θ.hide \ γs.toFinset)).ctx) (C := LftOptConstraint.leEach none γs)
          fun c hc => by
            obtain ⟨g, -, rfl⟩ := List.mem_map.mp hc
            exact .empty
        have hH : ((Θ.withHide (Θ.hide \ γs.toFinset)).extendC
              (LftOptConstraint.leEach none γs)).hide =
            ((Θ.withHide (Θ.hide \ γs.toFinset)).extendC
              (LftOptConstraint.leEach (some a) γs)).hide := by
          simp only [ExtLftCtx.extendC, ExtLftCtx.extend, hlive₁, hlive₂]
        have hR : ((Θ.withHide (Θ.hide \ γs.toFinset)).extendC
              (LftOptConstraint.leEach none γs)).reveal =
            ((Θ.withHide (Θ.hide \ γs.toFinset)).extendC
              (LftOptConstraint.leEach (some a) γs)).reveal := by
          simp only [ExtLftCtx.extendC, ExtLftCtx.extend, hlive₁, hlive₂]
        have hsplit₂ := hsplit.withCtx hH hR rfl
        have hM : LftMorph (Option.map id)
            ((Θ.withHide (Θ.hide \ γs.toFinset)).extendC
              (LftOptConstraint.leEach (some a) γs)).ctx
            ((Θ.withHide (Θ.hide \ γs.toFinset)).extendC
              (LftOptConstraint.leEach none γs)).ctx := by
          have h₁ := (LftMorph.erase (Ξ := (Θ.withHide (Θ.hide \ γs.toFinset)).ctx)
            hZ.dead).extendNil (LftOptConstraint.leEach (some a) γs)
          rw [LftOptConstraint.leEach_map_erase ha hγZ] at h₁
          refine h₁.id_of_erase fun z hz hl => hZ.dead z hz ?_
          change z ∈ (((Θ.withHide (Θ.hide \ γs.toFinset)).ctx).extend []
            (LftOptConstraint.leEach none γs)).live at hl
          rw [hlive₂] at hl
          exact hl
        have hZ₂ := hZW.extendC (C := LftOptConstraint.leEach none γs) fun c hc => by
          obtain ⟨g, -, rfl⟩ := List.mem_map.mp hc
          intro x hx
          cases hx
        refine .consExists rfl hd (by simpa using hlenτ) hn (by simpa using hlenυ) hlenγ hγ hnd rfl
          hsplit₂ (by simpa using hlenΓ) fun k hk => ?_
        have hk' : k < υs.length := by simpa using hk
        have hkΓ : k < Γs.length := by omega
        have hkΓ₂ : k < (Γs.map fun Θk : ExtLftCtx => (⟨((Θ.withHide (Θ.hide \ γs.toFinset)).extendC
            (LftOptConstraint.leEach none γs)).ctx, Θk.hide, Θk.reveal, Θk.consumed⟩ :
              ExtLftCtx)).length := by simpa using hkΓ
        have hZk := hZ₁.split hsplit k hkΓ
        have hZk₂ := hZ₂.split hsplit₂ k hkΓ₂
        simp only [List.getElem_map] at hZk₂
        have hctxk := ExtLftCtx.Split.ctx_eq hsplit k hkΓ
        have hMk : ExtMorph id Γs[k] ⟨((Θ.withHide (Θ.hide \ γs.toFinset)).extendC
            (LftOptConstraint.leEach none γs)).ctx, Γs[k].hide, Γs[k].reveal,
              Γs[k].consumed⟩ := by
          refine ExtMorph.id_withCtx (by rw [hctxk]; exact hM) (fun x hx hl => ?_) hZk.lft
          refine hZk₂.uncon x hx ?_
          rw [hctxk] at hl
          change x ∈ (((Θ.withHide (Θ.hide \ γs.toFinset)).ctx).extend []
            (LftOptConstraint.leEach (some a) γs)).live at hl
          change x ∈ (((Θ.withHide (Θ.hide \ γs.toFinset)).ctx).extend []
            (LftOptConstraint.leEach none γs)).live
          rw [hlive₂]
          rw [hlive₁] at hl
          exact hl
        have hcol := (ihk k hk' hkΓ).collapses (fun _ h => by cases h) hMk (Α' := Α')
          fun β hβ => Or.inr (by simpa using hβ)
        simpa only [List.getElem_map, Value.substLifetimes_id, Option.map_none] using hcol
  | @LLBCA.ExtForgettable.struct _ _ _ _ _ _ _ _ T T_d αs' τs τf Γs hv hd hlenα hlenτ hone hex
      hnfα hnfτ hτf hsplit hlenΓ hall =>
      have ih_hall := fun a0 a1 a2 => (hall a0 a1 a2).eraseDead hD
      intro Z hZ hα hw Α' hΑ
      subst hv hτf
      have hτf' := TypeDecl.fieldTypes_erase hD hd hlenα.symm τs (γs := [])
        (by rw [hex]) (Z := Z) (fun _ h => by cases h)
      simp only [List.map_nil] at hτf'
      simp only [Value.mapOptLifetimes_adt_ofOpt]
      refine .struct rfl hd (by simpa using hlenα) (by simpa using hlenτ) hone hex
        (fun i hi => ?_) (fun j hj => ?_) hτf' hsplit hlenΓ fun k hk hk' => ?_
      · have hi' : i < αs'.length := by simpa using hi
        simp only [List.getElem_map]
        exact (hnfα i hi').erase
      · have hj' : j < τs.length := by simpa using hj
        simp only [List.getElem_map]
        exact (hnfτ j hj').erase
      · have hk₁ : k < (T_d.fieldTypes 0 αs' τs []).length := by simpa using hk'
        simpa only [List.getElem_map] using (ih_hall k hk hk₁) (hZ.split hsplit k hk)
          (hα.mono (ExtLftCtx.Split.forbidden_sub hsplit k hk))
          (TypeDecl.fieldTypes_wellFormedV hD hd hw k hk₁)
          (hΑ.congr (ExtLftCtx.Split.ctx_eq hsplit k hk))
  | .symbolic hv =>
      intro Z _ _ _ Α' _
      subst hv
      simp only [Value.mapOptLifetimes]
      exact .symbolic rfl
  | .ifThenElse hv h₀ h₁ =>
      have ih_h₀ := h₀.eraseDead hD
      have ih_h₁ := h₁.eraseDead hD
      intro Z hZ hα hw Α' hΑ
      subst hv
      have hc₀ := hw.closed
      have hl₀ := Value.WellFormedL.ifThenElse_iff.mp hw.toL
      simp only [Value.mapOptLifetimes]
      exact .ifThenElse rfl (ih_h₀ hZ hα (by wfc hl₀.2.1) hΑ)
        (ih_h₁ hZ hα (by wfc hl₀.2.2) hΑ)

end

/-! ### Endings and erasures -/

/-- On a lifetime dead in `Ξ` exactly when it is in `Z`, ending is erasing. -/
theorem LftCtx.endLft_eq_eraseLft {Ξ : LftCtx} {Z : Finset Lifetime} {x : Lifetime}
    (h : x ∈ Z ↔ ¬ LftLive Ξ x) : Ξ.endLft (some x) = eraseLft Z (some x) := by
  by_cases hx : x ∈ Z
  · rw [eraseLft_some_of_mem hx, LftCtx.endLft, if_pos (LftDead.mem (h.mp hx))]
  · rw [eraseLft_some_of_not_mem hx, LftCtx.endLft, if_neg]
    intro hd
    exact hx (h.mpr (LftDead.some_iff.mp hd))

/-- The canonical ending of a type is its erasure, when the erased lifetimes are exactly
    those of the type dead in the ending context. -/
theorem Value.mapOpt_endLft_eq_erase {Ξ : LftCtx} {Z : Finset Lifetime} {τ : Value}
    (hZ : ∀ x ∈ τ.allLifetimes, x ∈ Z ↔ ¬ LftLive Ξ x) :
    τ.mapOptLifetimes Ξ.endLft = τ.mapOptLifetimes (eraseLft Z) :=
  Value.mapOptLifetimes_congr (by simp [LftCtx.endLft, LftDead.empty]) τ fun x hx =>
    LftCtx.endLft_eq_eraseLft (hZ x hx)

/-- An ending is a layout variant of the erasure of the ended lifetimes. -/
theorem Value.EndLifetimes.layoutEquivalent_erase {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Ξ : LftCtx} {Z : Finset Lifetime} {τ τ' : Value}
    (h : τ.EndLifetimes D Ξ τ') (hw : τ.WellFormedV D Δ)
    (hZ : ∀ x ∈ τ.allLifetimes, x ∈ Z ↔ ¬ LftLive Ξ x) :
    Value.LayoutEquivalent D τ' (τ.mapOptLifetimes (eraseLft Z)) := by
  rw [← Value.mapOpt_endLft_eq_erase hZ]
  exact h.layoutEquivalent_mapOpt hD hw.toL hw.closed

/-- An ending and the erasure of the ended lifetimes are subtypes of each other, in any
    context. -/
theorem Value.EndLifetimes.subtype_erase {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Ξ : LftCtx} {Z : Finset Lifetime} {τ τ' : Value}
    (h : τ.EndLifetimes D Ξ τ') (hw : τ.WellFormedV D Δ)
    (hZ : ∀ x ∈ τ.allLifetimes, x ∈ Z ↔ ¬ LftLive Ξ x)
    (m : SubtypeMode) (Γ : LftCtx) (Α : LftSet) :
    SubtypeM D Δ Γ Α m τ' (τ.mapOptLifetimes (eraseLft Z)) ∧
      SubtypeM D Δ Γ Α m (τ.mapOptLifetimes (eraseLft Z)) τ' := by
  have hw' : τ'.WellFormedV D Δ :=
    ⟨h.closed hD hw.closed, (h.wellFormedL_iff hD hw.closed).mp hw.toL⟩
  have he := (Value.WellFormedV.erase (Z := Z) hD hw)
  exact (h.layoutEquivalent_erase hD hw hZ).subtypeRecCS hD m Δ Γ Α hw'.closed he.closed
    hw'.toL he.toL

/-- **Plain subtyping survives the erasure of dead lifetimes.** -/
theorem Subtype.eraseDead {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Ξ : LftCtx}
    {Α Α' : LftSet} {τ τ' : Value} (h : Subtype D Δ Ξ Α τ τ') {Z : Finset Lifetime}
    (hZ : ∀ z ∈ Z, ¬ LftLive Ξ z) (hw : τ.WellFormedV D Δ) (hw' : τ'.WellFormedV D Δ)
    (hΑ : EraseAlpha Z Ξ Α Α') :
    Subtype D Δ Ξ Α' (τ.mapOptLifetimes (eraseLft Z)) (τ'.mapOptLifetimes (eraseLft Z)) := by
  have hok : EraseOk Z (ExtLftCtx.ext Ξ) :=
    ⟨hZ, fun _ _ hm => by simp [ExtLftCtx.ext, ExtLftCtx.forbidden, ExtLftCtx.exists] at hm,
      fun _ hx => by simp [ExtLftCtx.ext, ExtLftCtx.exists] at hx,
      fun _ hx => by simp [ExtLftCtx.ext, ExtLftCtx.exists] at hx⟩
  exact ((SubtypeM.toExt (μ := .permissive) h).eraseDead hD hok hw hw' hΑ).erase rfl rfl

theorem LftLe.erase_le (Ξ : LftCtx) (Z : Finset Lifetime) (a : Option Lifetime) :
    LftLe Ξ (eraseLft Z a) a := by
  rcases eraseLft_eq_or Z a with he | ⟨he, -⟩
  · rw [he]; exact .refl rfl
  · rw [he]; exact .deadLe .empty

theorem LftLe.le_erase {Ξ : LftCtx} {Z : Finset Lifetime} (hZ : ∀ z ∈ Z, ¬ LftLive Ξ z)
    (a : Option Lifetime) : LftLe Ξ a (eraseLft Z a) := by
  rcases eraseLft_eq_or Z a with he | ⟨he, x, hx, rfl⟩
  · rw [he]; exact .refl rfl
  · exact .deadLe (.mem (hZ x hx))

/-- A well-formed type is compatible with its erasure. -/
theorem Compat.self_erase {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Z : Finset Lifetime}
    {τ : Value} (hw : τ.WellFormedV D Δ) : Compat D τ (τ.mapOptLifetimes (eraseLft Z)) := by
  have he := Value.WellFormedV.erase (Z := Z) hD hw
  exact Compat.ofShapeRec hw.toL he.toL hw.closed he.closed
    (Value.shape_mapOptLifetimes _ τ).symm

end BorrowCheck.BC

end
