/-
  BorrowCheck.BC.Proofs.LftMorph — collapse morphisms of lifetime contexts
  (R2 infrastructure for the γ-replacement FnPtr rules).

  A weakening `Ctx.Le Γ Γ'` may kill lifetimes that are live in `Γ`. The FnPtr rules
  compare their types after `replace_dead(Γ, γ, ·)`, so the premises at `Γ'` are on the
  *collapse* (`x ↦ γ` for the newly dead `x`) of the premises at `Γ`. `LftMorph c Ξ Ξ'`
  says that the map `c` on optional lifetimes sends the orderings and the dead lifetimes
  of `Ξ` to orderings and dead lifetimes of `Ξ'`; it is stable under killing
  (`LftMorph.kill`) and under the opening of a nested function-pointer binder
  (`LftMorph.nest`: the map becomes `LftMorph.nestMap`, which commutes with the nested
  replacements, `LftMorph.nestMap_substDead`). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

open scoped Classical

namespace BorrowCheck.BC

/-- `x` is a fixed point of `c` that no other optional lifetime reaches. -/
def LftMorph.FreshFor (c : Option Lifetime → Option Lifetime) (x : Lifetime) : Prop :=
  c (some x) = some x ∧ ∀ a, c a = some x → a = some x

/-- `c` maps the lifetime context `Ξ` into `Ξ'`: the stored constraints of `Ξ` map to
    derivable orderings of `Ξ'`, its dead lifetimes to dead lifetimes of `Ξ'`, the empty
    lifetime to itself, and all but finitely many lifetimes are fresh for `c`.
    `c = id` is `Ctx.Le` (`LftMorph.of_ctxLe`). Proof-only. -/
structure LftMorph (c : Option Lifetime → Option Lifetime) (Ξ Ξ' : LftCtx) : Prop where
  le : ∀ k ∈ Ξ.constraints, LftLe Ξ' (c (some k.shorter)) (c (some k.longer))
  dead : ∀ x, ¬ LftLive Ξ x → LftDead Ξ' (c (some x))
  none : c none = none
  cofin : ∃ S : Finset Lifetime, ∀ x, x ∉ S → LftMorph.FreshFor c x

namespace LftMorph

variable {c : Option Lifetime → Option Lifetime} {Ξ Ξ' : LftCtx}

theorem lftDead (h : LftMorph c Ξ Ξ') {a : Option Lifetime} (hd : LftDead Ξ a) :
    LftDead Ξ' (c a) := by
  cases hd with
  | dead hdeq hnot =>
      cases hdeq
      exact h.dead _ hnot
  | emptyDead hdeq =>
      cases hdeq
      rw [h.none]; exact (.emptyDead rfl)

theorem lftLe (h : LftMorph c Ξ Ξ') {a b : Option Lifetime} (hle : LftLe Ξ a b) :
    LftLe Ξ' (c a) (c b) := by
  induction hle with
  | refl heq => exact .reflOld (congrArg c heq)
  | assum hk => exact h.le _ hk
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (h.lftDead hd)

theorem of_ctxLe (h : Ctx.Le Ξ Ξ') : LftMorph (fun a => a) Ξ Ξ' :=
  ⟨h.1, h.2, rfl, ⟨∅, fun _ _ => ⟨rfl, fun _ ha => ha⟩⟩⟩

theorem comp_ctxLe (h : LftMorph c Ξ Ξ') {Ξ'' : LftCtx} (h' : Ctx.Le Ξ' Ξ'') :
    LftMorph c Ξ Ξ'' :=
  ⟨fun k hk => h'.lftLe (h.le k hk), fun x hx => h'.lftDead (h.dead x hx), h.none, h.cofin⟩

/-- Killing `K` in the source: the killed lifetimes must be dead in the target. -/
theorem killSet (h : LftMorph c Ξ Ξ') {K : Finset Lifetime}
    (hK : ∀ k ∈ K, LftDead Ξ' (c (some k))) : LftMorph c (Ξ.kill K) Ξ' := by
  refine ⟨fun k hk => h.le k (Finset.mem_filter.mp hk).1, fun x hx => ?_, h.none, h.cofin⟩
  by_cases hl : LftLive Ξ x
  · have hex : ∃ k ∈ K, LftLe Ξ (some x) (some k) := by
      by_contra hne
      exact hx (by simp only [LftLive, LftCtx.kill, Finset.mem_filter]; exact ⟨hl, hne⟩)
    obtain ⟨k, hk, hle⟩ := hex
    exact LftDead.leDead (hK k hk) (h.lftLe hle)
  · exact h.dead x hl

/-- Killing `α` in the source and `c α` in the target (`Subtype-MutableLoan-RightForget`). -/
theorem kill (h : LftMorph c Ξ Ξ') (α : Option Lifetime) :
    LftMorph c (Ξ.killOpt α) (Ξ'.killOpt (c α)) := by
  rcases α with _ | α
  · rw [h.none]; exact h
  · exact (h.comp_ctxLe (Ctx.Le.kill_self Ξ' (c (some α)))).killSet (fun k hk => by
      rw [Finset.mem_singleton.mp hk]; exact LftDead.killed Ξ' (c (some α)))

/-- An optional lifetime fresh for `c` is fresh after a fresh fixed point is added. -/
theorem FreshFor.some_ne {x y : Lifetime} (hx : FreshFor c x) {a : Option Lifetime}
    (ha : a ≠ some x) (hy : c a = some y) : y ≠ x := by
  rintro rfl; exact ha (hx.2 a hy)

/-- The map of the premises of a nested function pointer opened at the fresh `γ`: dead
    lifetimes of `Ξ` follow `c`, live ones are mapped by `c` and then replaced as in `Ξ'`. -/
noncomputable def nestMap (c : Option Lifetime → Option Lifetime) (Ξ Ξ' : LftCtx)
    (γ : Lifetime) : Option Lifetime → Option Lifetime :=
  fun a => if LftDead Ξ a then c a else Ξ'.replaceDead γ (c a)

theorem nestMap_dead {γ : Lifetime} {a : Option Lifetime} (ha : LftDead Ξ a) :
    nestMap c Ξ Ξ' γ a = c a := ite_eq_left ha

/-- **Commutation with the nested replacement.** -/
theorem nestMap_substDead (h : LftMorph c Ξ Ξ') {γ : Lifetime} (hγ : FreshFor c γ)
    (hγΞ : γ ∉ Ξ.live) (a : Option Lifetime) :
    nestMap c Ξ Ξ' γ (Ξ.replaceDead γ a) = Ξ'.replaceDead γ (c a) := by
  by_cases hd : LftDead Ξ a
  · have hd' := h.lftDead hd
    rw [LftCtx.replaceDead, ite_eq_left hd, nestMap_dead (.dead rfl hγΞ), hγ.1, LftCtx.replaceDead,
      ite_eq_left hd']
  · rw [LftCtx.replaceDead, ite_eq_right hd, nestMap, ite_eq_right hd]

/-- The replacement of `Ξ'` sends orderings of `Ξ'` to orderings of a context containing
    the constraints of `Ξ'.freshBelow γ`. -/
theorem lftLe_substDead {Ξ'' : LftCtx} {γ : Lifetime}
    (hsub : (Ξ'.freshBelow γ).constraints ⊆ Ξ''.constraints) {p q : Option Lifetime}
    (hle : LftLe Ξ' p q) : LftLe Ξ'' (Ξ'.replaceDead γ p) (Ξ'.replaceDead γ q) := by
  have hγ : ∀ q, LftLe Ξ'' (some γ) (Ξ'.replaceDead γ q) := by
    intro q
    by_cases hq : LftDead Ξ' q
    · rw [LftCtx.replaceDead, ite_eq_left hq]; exact .refl
    · rw [LftCtx.replaceDead, ite_eq_right hq]
      rcases q with _ | y
      · exact absurd (.emptyDead rfl) hq
      · have hy : y ∈ Ξ'.live := by by_contra hn; exact hq (.dead rfl hn)
        exact .assum (hsub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)))
  induction hle with
  | refl heq => exact .reflOld (by rw [heq])
  | assum hk =>
      rename_i α β
      have hα : ¬ LftDead Ξ' (some α) := fun hd => by
        exact LftDead.not_live hd (Ξ'.liveValid _ hk).1
      have hβ : ¬ LftDead Ξ' (some β) := fun hd => by
        exact LftDead.not_live hd (Ξ'.liveValid _ hk).2
      rw [LftCtx.replaceDead, ite_eq_right hα, LftCtx.replaceDead, ite_eq_right hβ]
      exact .assum (hsub (Finset.mem_union_left _ hk))
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      rw [LftCtx.replaceDead, ite_eq_left hd]; exact hγ _

/-- `nestMap` sends the live lifetimes of `Ξ` to lifetimes live in `Ξ'.freshBelow γ`. -/
theorem nestMap_live {γ : Lifetime} {x y : Lifetime}
    (hx : ¬ LftDead Ξ (some x)) (hy : nestMap c Ξ Ξ' γ (some x) = some y) :
    y ∈ (Ξ'.freshBelow γ).live := by
  rw [nestMap, ite_eq_right hx, LftCtx.replaceDead] at hy
  by_cases hd : LftDead Ξ' (c (some x))
  · rw [ite_eq_left hd] at hy; cases hy; exact Finset.mem_insert_self _ _
  · rw [ite_eq_right hd] at hy
    rw [hy] at hd
    exact Finset.mem_insert_of_mem (by by_contra hn; exact hd (.dead rfl hn))

/-- **Opening a fresh lifetime below the live ones.** -/
theorem freshBelow (h : LftMorph c Ξ Ξ') {γ : Lifetime} (hγ : FreshFor c γ)
    (hγΞ : γ ∉ Ξ.live) (hγΞ' : γ ∉ Ξ'.live) :
    LftMorph (nestMap c Ξ Ξ' γ) (Ξ.freshBelow γ) (Ξ'.freshBelow γ) := by
  have hγγ : nestMap c Ξ Ξ' γ (some γ) = some γ := by
    rw [nestMap_dead (.dead rfl hγΞ), hγ.1]
  have hliveΞ : ∀ x ∈ Ξ.live, ¬ LftDead Ξ (some x) := fun x hx hd => by
    exact LftDead.not_live hd hx
  refine ⟨fun k hk => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases Finset.mem_union.mp hk with hk | hk
    · rw [nestMap, ite_eq_right (hliveΞ _ (Ξ.liveValid _ hk).1), nestMap,
        ite_eq_right (hliveΞ _ (Ξ.liveValid _ hk).2)]
      exact lftLe_substDead (Ξ' := Ξ') (subset_refl _) (h.le k hk)
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      rw [hγγ]
      rcases hy : nestMap c Ξ Ξ' γ (some l) with _ | y
      · rw [nestMap, ite_eq_right (hliveΞ l hl)] at hy
        rw [LftCtx.replaceDead] at hy
        split at hy
        · cases hy
        · rename_i hnd
          exact (hnd (by rw [hy]; exact (.emptyDead rfl))).elim
      · have hyl := nestMap_live (hliveΞ l hl) hy
        rcases Finset.mem_insert.mp hyl with rfl | hyl
        · exact .refl
        · exact .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hyl, rfl⟩))
  · have hxΞ : x ∉ Ξ.live := fun hx' => hx (Finset.mem_insert_of_mem hx')
    have hxγ : x ≠ γ := fun he => hx (he ▸ Finset.mem_insert_self _ _)
    rw [nestMap_dead (.dead rfl hxΞ)]
    have hd := h.dead x hxΞ
    rcases hcx : c (some x) with _ | y
    · exact (.emptyDead rfl)
    · rw [hcx] at hd
      have hyγ : y ≠ γ := hγ.some_ne (by simpa using hxγ) hcx
      cases hd with
      | emptyDead hdeq => cases hdeq
      | dead hdeq hn =>
          cases hdeq
          exact .dead rfl (fun hm => (Finset.mem_insert.mp hm).elim hyγ hn)
  · rw [nestMap_dead (.emptyDead rfl), h.none]
  · obtain ⟨S, hS⟩ := h.cofin
    refine ⟨insert γ (S ∪ Ξ.live), fun x hx => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hx
    obtain ⟨hxγ, hxS, hxΞ⟩ := hx
    refine ⟨by rw [nestMap_dead (.dead rfl hxΞ), (hS x hxS).1], fun a ha => ?_⟩
    by_cases hd : LftDead Ξ a
    · rw [nestMap_dead hd] at ha; exact (hS x hxS).2 a ha
    · rw [nestMap, ite_eq_right hd, LftCtx.replaceDead] at ha
      split at ha
      · cases ha; exact absurd rfl hxγ
      · exact (hS x hxS).2 a ha

/-- Mapping the optional free lifetimes of opened constraints. -/
def optMap (g : Option Lifetime → Option Lifetime) (k : LftOptConstraint) : LftOptConstraint :=
  ⟨g k.shorter, g k.longer⟩

/-- **Opening a binder.** `g` fixes the opened lifetimes and maps the live lifetimes of
    `Γ` to live lifetimes of `Γ'`. -/
theorem extend {g : Option Lifetime → Option Lifetime} {Γ Γ' : LftCtx} (h : LftMorph g Γ Γ')
    {βs : List Lifetime} (hβ : ∀ β ∈ βs, FreshFor g β)
    (hl : ∀ x ∈ Γ.live, ∀ y, g (some x) = some y → y ∈ Γ'.live) (E : List LftOptConstraint) :
    LftMorph g (Γ.extend βs E) (Γ'.extend βs (E.map (optMap g))) := by
  set P := Γ.extendPre βs E
  set P' := Γ'.extendPre βs (E.map (optMap g))
  have hPP' : Ctx.Le P' (Γ'.extend βs (E.map (optMap g))) := by
    rw [LftCtx.extend_eq_killSet]; exact Ctx.Le.killSet_self _ _
  -- the images of the live lifetimes of `P`
  have hlive : ∀ x ∈ P.live, ∀ y, g (some x) = some y → y ∈ P'.live := by
    intro x hx y hy
    rcases LftCtx.mem_extendPre_live.mp hx with hx | hx
    · exact LftCtx.mem_extendPre_live.mpr (Or.inl (hl x hx y hy))
    · rw [(hβ x hx).1] at hy; cases hy; exact LftCtx.mem_extendPre_live.mpr (Or.inr hx)
  -- dead lifetimes of `P` before the kill
  have hdeadP : ∀ a, LftDead P a → LftDead P' (g a) := by
    intro a ha
    cases ha with
    | emptyDead hdeq =>
        cases hdeq
        rw [h.none]; exact (.emptyDead rfl)
    | dead hdeq hn =>
        cases hdeq
        rename_i x
        have hxΓ : x ∉ Γ.live := fun hx => hn (LftCtx.mem_extendPre_live.mpr (Or.inl hx))
        have hxβ : x ∉ βs := fun hx => hn (LftCtx.mem_extendPre_live.mpr (Or.inr hx))
        have hd := h.dead x hxΓ
        rcases hgx : g (some x) with _ | y
        · exact (.emptyDead rfl)
        · rw [hgx] at hd
          cases hd with
          | emptyDead hdeq => cases hdeq
          | dead hdeq hyn =>
              cases hdeq
              refine .dead rfl (fun hy => ?_)
              rcases LftCtx.mem_extendPre_live.mp hy with hy | hy
              · exact hyn hy
              · exact hxβ (by have := (hβ y hy).2 _ hgx; cases this; exact hy)
  -- the morphism into the killed target, from the source before its kill
  have hm : LftMorph g P (Γ'.extend βs (E.map (optMap g))) := by
    refine ⟨fun k hk => ?_, fun x hx => hPP'.lftDead (hdeadP _ (.dead rfl hx)), h.none, h.cofin⟩
    obtain ⟨u, v⟩ := k
    rcases LftCtx.mem_extendPre_constraints hk with hk | ⟨⟨e, he, hu, hv⟩, hul, hvl⟩
    · rcases LftLe.dead_or_of_constraints_subset (Γ' := P')
          (fun k hk => Finset.mem_union_left _ hk) (h.le _ hk) with hd | hle
      · rcases hgu : g (some u) with _ | y
        · exact .deadLe (.emptyDead rfl)
        · rw [hgu] at hd
          cases hd with
          | emptyDead hdeq => cases hdeq
          | dead hdeq hn =>
              cases hdeq
              exact absurd (hl u (Γ.liveValid _ hk).1 y hgu) hn
      · exact hPP'.lftLe hle
    · have he' : optMap g e ∈ E.map (optMap g) := List.mem_map_of_mem he
      rcases hgu : g (some u) with _ | y
      · exact .deadLe (.emptyDead rfl)
      · have hy := hlive u hul y hgu
        rcases hgv : g (some v) with _ | z
        · -- `y ≤ ∅` kills `y`
          refine .deadLe ?_
          rw [LftCtx.extend_eq_killSet]
          refine LftDead.killSet_mem _ (LftCtx.mem_extendKilled.mpr ⟨hy, optMap g e, he', ?_, ?_⟩)
          · simp only [optMap, hu, hgu]
          · simp only [optMap, hv, hgv]; exact (.emptyDead rfl)
        · have hz := hlive v hvl z hgv
          exact hPP'.lftLe (.assum (LftCtx.mem_extendPre_constraints_of he'
            (by simp only [optMap, hu, hgu]) (by simp only [optMap, hv, hgv]) hy hz))
  rw [LftCtx.extend_eq_killSet Γ]
  refine hm.killSet (fun k hk => ?_)
  obtain ⟨hkl, e, he, hk, hd⟩ := LftCtx.mem_extendKilled.mp hk
  have he' : optMap g e ∈ E.map (optMap g) := List.mem_map_of_mem he
  rcases hgk : g (some k) with _ | y
  · exact (.emptyDead rfl)
  · have hy := hlive k hkl y hgk
    rw [LftCtx.extend_eq_killSet]
    exact LftDead.killSet_mem _ (LftCtx.mem_extendKilled.mpr ⟨hy, optMap g e, he',
      by simp only [optMap, hk, hgk], by simpa only [optMap] using hdeadP _ hd⟩)

theorem toFree_mapFree {g : Option Lifetime → Option Lifetime}
    (hg : g Option.none = Option.none) (v : Option LftVar) :
    LftVar.toFree? (LftVar.mapFree g v) = g (LftVar.toFree? v) := by
  rcases v with _ | (α | b)
  · simp only [LftVar.mapFree, hg, LftVar.ofOpt, Option.map_none, LftVar.toFree?]
  · simp only [LftVar.mapFree, LftVar.toFree?, LftVar.ofOpt]
    rcases g (some α) with _ | a <;> rfl
  · simp only [LftVar.mapFree, LftVar.toFree?, hg]

/-- Opening commutes with mapping the free lifetimes when the opened lifetimes are fixed. -/
theorem openFree_mapFree {g : Option Lifetime → Option Lifetime}
    (hg : g Option.none = Option.none)
    {βs : List Lifetime} (hβ : (βs.map some).map g = βs.map some) (C : List LftVarConstraint) :
    LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C) =
      (LftVarConstraint.openFree (βs.map some) C).map (optMap g) := by
  rw [LftVarConstraint.openFree, LftVarConstraint.openFree,
    ← LftVarConstraint.mapFree_openBody g hβ, LftVarConstraint.mapFree, List.map_map,
    List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, LftVarConstraint.toFree, optMap, toFree_mapFree hg]

/-- The nested map fixes the opened lifetimes. -/
theorem nestMap_freshFor {γ β : Lifetime} (hβ : FreshFor c β)
    (hβΞ : β ∉ Ξ.live) (hβγ : β ≠ γ) : FreshFor (nestMap c Ξ Ξ' γ) β := by
  refine ⟨by rw [nestMap_dead (.dead rfl hβΞ), hβ.1], fun a ha => ?_⟩
  by_cases hd : LftDead Ξ a
  · rw [nestMap_dead hd] at ha; exact hβ.2 a ha
  · rw [nestMap, ite_eq_right hd, LftCtx.replaceDead] at ha
    split at ha
    · cases ha; exact absurd rfl hβγ
    · exact hβ.2 a ha

/-- **The opened premise contexts of a nested function pointer.** -/
theorem nest (h : LftMorph c Ξ Ξ') {γ : Lifetime} (hγ : FreshFor c γ) (hγΞ : γ ∉ Ξ.live)
    (hγΞ' : γ ∉ Ξ'.live) {βs : List Lifetime} (hβ : ∀ β ∈ βs, FreshFor c β)
    (hβΞ : ∀ β ∈ βs, β ∉ Ξ.live) (hβγ : γ ∉ βs) (E : List LftOptConstraint) :
    LftMorph (nestMap c Ξ Ξ' γ) ((Ξ.freshBelow γ).extend βs E)
      ((Ξ'.freshBelow γ).extend βs (E.map (optMap (nestMap c Ξ Ξ' γ)))) := by
  refine (h.freshBelow hγ hγΞ hγΞ').extend
    (fun β hb => nestMap_freshFor (Ξ' := Ξ') (hβ β hb) (hβΞ β hb) (fun he => hβγ (by rw [← he]; exact hb)))
    (fun x hx y hy => ?_) E
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rw [nestMap_dead (.dead rfl hγΞ), hγ.1] at hy; cases hy; exact Finset.mem_insert_self _ _
  · exact nestMap_live (fun hd => by exact LftDead.not_live hd hx) hy

/-- The opened nested lifetimes are fixed by the nested map. -/
theorem nestMap_map_some {γ : Lifetime} {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, FreshFor c β) (hβΞ : ∀ β ∈ βs, β ∉ Ξ.live) (hβγ : γ ∉ βs) :
    (βs.map some).map (nestMap c Ξ Ξ' γ) = βs.map some := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (βs.map some), List.map_map]
  refine List.map_congr_left fun β hb => ?_
  exact (nestMap_freshFor (Ξ' := Ξ') (hβ β hb) (hβΞ β hb) (fun he => hβγ (by rw [← he]; exact hb))).1

/-- **Opened components.** -/
theorem nestMap_openBody (h : LftMorph c Ξ Ξ') {γ : Lifetime} (hγ : FreshFor c γ)
    (hγΞ : γ ∉ Ξ.live) {βs : List Lifetime} (hβ : ∀ β ∈ βs, FreshFor c β)
    (hβΞ : ∀ β ∈ βs, β ∉ Ξ.live) (hβγ : γ ∉ βs) (x : Ty) :
    ((x.mapOptLifetimes (Ξ.replaceDead γ)).open (βs.map some)).mapOptLifetimes
        (nestMap c Ξ Ξ' γ) =
      ((x.mapOptLifetimes c).mapOptLifetimes (Ξ'.replaceDead γ)).open (βs.map some) := by
  rw [Ty.mapOptLifetimes_openLft,
    nestMap_map_some (Ξ' := Ξ') hβ hβΞ hβγ, Ty.mapOptLifetimes_comp, Ty.mapOptLifetimes_comp]
  congr 2
  funext a
  exact h.nestMap_substDead hγ hγΞ a

/-- **Opened constraints.** -/
theorem nestMap_openFree (h : LftMorph c Ξ Ξ') {γ : Lifetime} (hγ : FreshFor c γ)
    (hγΞ : γ ∉ Ξ.live) (hγΞ' : γ ∉ Ξ'.live) {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, FreshFor c β) (hβΞ : ∀ β ∈ βs, β ∉ Ξ.live) (hβγ : γ ∉ βs)
    (C : List LftVarConstraint) :
    (LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Ξ.replaceDead γ) C)).map (optMap (nestMap c Ξ Ξ' γ)) =
      LftVarConstraint.openFree (βs.map some)
        (LftVarConstraint.mapFree (Ξ'.replaceDead γ) (LftVarConstraint.mapFree c C)) := by
  rw [← openFree_mapFree (h.freshBelow hγ hγΞ hγΞ').none (nestMap_map_some (Ξ' := Ξ') hβ hβΞ hβγ),
    LftVarConstraint.mapFree_comp, LftVarConstraint.mapFree_comp]
  congr 2
  funext a
  exact h.nestMap_substDead hγ hγΞ a

theorem lftComp (h : LftMorph c Ξ Ξ') {p : Variance} {α β : Option Lifetime}
    (hc : LftComp Ξ p α β) : LftComp Ξ' p (c α) (c β) := by
  cases p with
  | covariant => exact h.lftLe hc
  | contravariant => exact h.lftLe hc
  | invariant => exact ⟨h.lftLe hc.1, h.lftLe hc.2⟩


theorem comp {d : Option Lifetime → Option Lifetime} {Ξ'' : LftCtx}
    (h : LftMorph c Ξ Ξ') (h' : LftMorph d Ξ' Ξ'') : LftMorph (d ∘ c) Ξ Ξ'' := by
  refine ⟨fun k hk => h'.lftLe (h.le k hk), fun x hx => h'.lftDead (h.dead x hx),
    by simp only [Function.comp_apply, h.none, h'.none], ?_⟩
  obtain ⟨S, hS⟩ := h.cofin
  obtain ⟨S', hS'⟩ := h'.cofin
  refine ⟨S ∪ S', fun x hx => ?_⟩
  simp only [Finset.mem_union, not_or] at hx
  exact ⟨by simp only [Function.comp_apply, (hS x hx.1).1, (hS' x hx.2).1],
    fun a ha => (hS x hx.1).2 a ((hS' x hx.2).2 _ ha)⟩

/-- A permutation with finite support maps a context to its renaming. -/
theorem ofPerm (ρ : Equiv.Perm Lifetime) {S : Finset Lifetime} (hS : ∀ x, x ∉ S → ρ x = x)
    (Ξ : LftCtx) : LftMorph (Option.map ρ) Ξ (LftCtx.substLifetimes ρ Ξ) := by
  refine ⟨fun k hk => LftLe.substLifetimesR ρ (.assum hk),
    fun x hx => LftDead.substLifetimesR ρ (.dead rfl hx), rfl, ⟨S, fun x hx => ⟨?_, fun a ha => ?_⟩⟩⟩
  · simp only [Option.map_some, hS x hx]
  · rcases a with _ | a
    · cases ha
    · simp only [Option.map_some, Option.some.injEq] at ha
      rw [← hS x hx] at ha
      rw [ρ.injective ha]

/-- The lifetime map underlying a map on optional lifetimes. Proof-only. -/
noncomputable def toFun (c : Option Lifetime → Option Lifetime) : Lifetime → Lifetime :=
  fun x => (c (some x)).getD x

theorem eq_map_toFun (h0 : c Option.none = Option.none) (hs : ∀ x, c (some x) ≠ Option.none) :
    c = Option.map (toFun c) := by
  funext a
  rcases a with _ | x
  · exact h0
  · simp only [Option.map_some, toFun]
    rcases hcx : c (some x) with _ | y
    · exact absurd hcx (hs x)
    · rfl

theorem nestMap_some_ne_none (hs : ∀ x, c (some x) ≠ Option.none) {γ : Lifetime} (x : Lifetime) :
    nestMap c Ξ Ξ' γ (some x) ≠ Option.none := by
  unfold nestMap LftCtx.replaceDead
  split
  · exact hs x
  · split
    · exact Option.some_ne_none _
    · exact hs x

theorem map_some_ne_none (σ : Lifetime → Lifetime) (x : Lifetime) :
    Option.map σ (some x) ≠ Option.none := Option.some_ne_none _

/-- The image of a filtered index lies in the filter of the image, up to dead lifetimes. -/
theorem filterLe_image {σ : Lifetime → Lifetime} (h : LftMorph (Option.map σ) Ξ Ξ')
    {μ : Option Lifetime} {Α : LftSet} :
    ∀ β ∈ (LftSet.filterLe Ξ μ Α).image (Option.map σ),
      β ∈ LftSet.filterLe Ξ' (μ.map σ) (Α.image (Option.map σ)) ∨ LftDead Ξ' β := by
  intro β hβ
  obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨_, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ₀
  by_cases hd : LftDead Ξ' (β₀.map σ)
  · exact Or.inr hd
  · refine Or.inl (LftSet.mem_filterLe.mpr ⟨?_, h.lftLe hle, γ.map σ,
      Finset.mem_image_of_mem _ hγ, h.lftLe hβγ⟩)
    rcases hb : β₀.map σ with _ | b
    · rw [hb] at hd; exact absurd (.emptyDead rfl) hd
    · rw [hb] at hd
      by_contra hn
      exact hd (.dead rfl hn)

theorem adtLftForgettable {D : DeclCtx} {σ : Lifetime → Lifetime}
    (h : LftMorph (Option.map σ) Ξ Ξ') {T : String} {αs : List (Option Lifetime)}
    (hf : AdtLftForgettable D Ξ T αs) :
    AdtLftForgettable D Ξ' T (αs.map (Option.map σ)) := by
  obtain ⟨T_d, hd, hcons⟩ := hf
  refine ⟨T_d, hd, fun c hc => ?_⟩
  have hle := h.lftLe (hcons c hc)
  simp only [TypeDecl.substParams_lft] at hle ⊢
  simpa only [← TypeDecl.lftArg_map (f := Option.map σ) rfl] using hle

end LftMorph

/-! ### Renaming the fresh choices of a function-pointer premise -/

/-- `γ` is a lifetime of `Γ' = Γ.freshBelow γ`. -/
theorem LftCtx.mem_lifetimes_freshBelow (Γ : LftCtx) (γ : Lifetime) :
    γ ∈ (Γ.freshBelow γ).lifetimes := by
  simp [LftCtx.lifetimes, LftCtx.freshBelow]

/-- Lifetimes avoiding a set are fresh for it. -/
theorem Fresh.of_forall {n : Nat} {βs : List Lifetime} {X : Finset Lifetime}
    (hlen : βs.length = n) (hnd : βs.Nodup) (h : ∀ β ∈ βs, β ∉ X) : Fresh n βs X := by
  refine ⟨hlen, hnd, ?_⟩
  ext x
  simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
  exact h x

section
variable (ρ : Equiv.Perm Lifetime)

/-- Lifetimes fresh for a renamed avoided set come from lifetimes fresh for the
    original one. -/
theorem Fresh.rename_back {n : Nat} {βs' : List Lifetime} {L : Finset Lifetime}
    {Γ : LftCtx} {a b : Ty}
    (h : Fresh n βs' (L.image ρ ∪ (Γ.substLifetimes ρ).lifetimes ∪
      (a.substLifetimes ρ).lifetimes ∪ (b.substLifetimes ρ).lifetimes)) :
    Fresh n (βs'.map ρ.symm) (L ∪ Γ.lifetimes ∪ a.lifetimes ∪ b.lifetimes) := by
  have := Fresh.substLifetimes ρ.symm h
  rwa [LftCtx.lifetimes_substLifetimes, Ty.lifetimes_substLifetimes,
    Ty.lifetimes_substLifetimes, Finset.image_union, Finset.image_union,
    Finset.image_union, Finset.image_image, Finset.image_image, Finset.image_image,
    Finset.image_image, Equiv.symm_comp_self, Finset.image_id, Finset.image_id,
    Finset.image_id, Finset.image_id] at this

/-- Renaming a constraint list is mapping its free lifetimes along `Option.map`. -/
theorem LftVarConstraint.substLifetimes_eq_mapFree (σ : Lifetime → Lifetime)
    (C : List LftVarConstraint) :
    LftVarConstraint.substLifetimes σ C = LftVarConstraint.mapFree (Option.map σ) C := by
  simp only [LftVarConstraint.substLifetimes, LftVarConstraint.mapFree, LftVar.mapFree_map]

/-- **R1** (renaming) on constraint lists, at the preimage `ρ⁻¹ γ'` of the fresh lifetime. -/
theorem LftVarConstraint.mapFree_substDead_rename (Γ : LftCtx) (γ' : Lifetime)
    (C : List LftVarConstraint) :
    LftVarConstraint.mapFree ((Γ.substLifetimes ρ).replaceDead γ')
        (LftVarConstraint.substLifetimes ρ C) =
      LftVarConstraint.substLifetimes ρ
        (LftVarConstraint.mapFree (Γ.replaceDead (ρ.symm γ')) C) := by
  rw [LftVarConstraint.substLifetimes_eq_mapFree, LftVarConstraint.substLifetimes_eq_mapFree,
    LftVarConstraint.mapFree_comp, LftVarConstraint.mapFree_comp]
  congr 1
  funext a
  have := LftCtx.substDead_substLifetimesR ρ Γ (ρ.symm γ') a
  rw [Equiv.apply_symm_apply] at this
  exact this

/-- **R1** (renaming) on types, at the preimage `ρ⁻¹ γ'` of the fresh lifetime. -/
theorem Ty.mapOpt_substDead_rename (Γ : LftCtx) (γ' : Lifetime) (v : Ty) :
    (v.substLifetimes ρ).mapOptLifetimes ((Γ.substLifetimes ρ).replaceDead γ') =
      (v.mapOptLifetimes (Γ.replaceDead (ρ.symm γ'))).substLifetimes ρ := by
  have := Ty.substLifetimes_mapOpt_substDead ρ Γ (ρ.symm γ') v
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- `Γ' = Γ.freshBelow γ` along a renaming, at the preimage of the fresh lifetime. -/
theorem LftCtx.freshBelow_rename (Γ : LftCtx) (γ' : Lifetime) :
    (Γ.substLifetimes ρ).freshBelow γ' = (Γ.freshBelow (ρ.symm γ')).substLifetimes ρ := by
  rw [LftCtx.freshBelow_substLifetimesR, Equiv.apply_symm_apply]

/-- A lifetime outside a renamed avoided set comes from one outside the original set. -/
theorem Lifetime.not_mem_rename_back {γ' : Lifetime} {L : Finset Lifetime} {Γ : LftCtx}
    {a b : Ty}
    (h : γ' ∉ L.image ρ ∪ (Γ.substLifetimes ρ).lifetimes ∪ (a.substLifetimes ρ).lifetimes ∪
      (b.substLifetimes ρ).lifetimes) :
    ρ.symm γ' ∉ L ∪ Γ.lifetimes ∪ a.lifetimes ∪ b.lifetimes := by
  intro hm
  apply h
  have h₂ := Finset.mem_image_of_mem ρ hm
  rw [Equiv.apply_symm_apply] at h₂
  rw [LftCtx.lifetimes_substLifetimes, Ty.lifetimes_substLifetimes,
    Ty.lifetimes_substLifetimes]
  simpa only [Finset.image_union] using h₂

/-- Renaming the opened context of a function-pointer premise. -/
theorem LftCtx.extend_openFree_rename (Γ : LftCtx) (βs' : List Lifetime)
    (C : List LftVarConstraint) :
    (Γ.extend (βs'.map ρ.symm) (LftVarConstraint.openFree ((βs'.map ρ.symm).map some) C)).substLifetimes ρ =
      (Γ.substLifetimes ρ).extend βs'
        (LftVarConstraint.openFree (βs'.map some) (LftVarConstraint.substLifetimes ρ C)) := by
  rw [LftCtx.extend_substLifetimes, LftVarConstraint.substLifetimes_openFree, List.map_map,
    Equiv.self_comp_symm, List.map_id]

/-- Renaming an opened component of a function pointer. -/
theorem Ty.openBody_rename (βs' : List Lifetime) (τ : Ty) :
    (τ.open ((βs'.map ρ.symm).map some)).substLifetimes ρ =
      (τ.substLifetimes ρ).open (βs'.map some) := by
  rw [Ty.substLifetimes_openBody]
  simp only [List.map_map, Function.comp_def, Equiv.apply_symm_apply, List.map_id']

/-- Renaming the side conditions of a function-pointer premise. -/
theorem fnPtr_cond_rename {Γ : LftCtx} (βs' : List Lifetime) {C C' : List LftVarConstraint}
    (hc : LftVarConstraint.Closed (LftVarConstraint.open ((βs'.map ρ.symm).map some) 0 C') ∧
      LftVarConstraint.Closed (LftVarConstraint.open ((βs'.map ρ.symm).map some) 0 C) ∧
      (Γ.extend (βs'.map ρ.symm)
        (LftVarConstraint.openFree ((βs'.map ρ.symm).map some) C')).SatisfiesList
        (LftVarConstraint.openFree ((βs'.map ρ.symm).map some) C)) :
    LftVarConstraint.Closed (LftVarConstraint.open (βs'.map some) 0
        (LftVarConstraint.substLifetimes ρ C')) ∧
      LftVarConstraint.Closed (LftVarConstraint.open (βs'.map some) 0
        (LftVarConstraint.substLifetimes ρ C)) ∧
      ((Γ.substLifetimes ρ).extend βs'
        (LftVarConstraint.openFree (βs'.map some) (LftVarConstraint.substLifetimes ρ C'))).SatisfiesList
        (LftVarConstraint.openFree (βs'.map some) (LftVarConstraint.substLifetimes ρ C)) := by
  obtain ⟨hC', hC, hsat⟩ := hc
  have hcl : ∀ C₀ : List LftVarConstraint,
      LftVarConstraint.Closed (LftVarConstraint.open ((βs'.map ρ.symm).map some) 0 C₀) →
      LftVarConstraint.Closed (LftVarConstraint.open (βs'.map some) 0
        (LftVarConstraint.substLifetimes ρ C₀)) := by
    intro C₀ h₀
    rw [← LftVarConstraint.closed_substLifetimes_iff (f := ρ),
      LftVarConstraint.substLifetimes_openBody] at h₀
    simpa only [List.map_map, Function.comp_def, Equiv.apply_symm_apply, List.map_id'] using h₀
  refine ⟨hcl C' hC', hcl C hC, ?_⟩
  intro c hc
  have heq : LftVarConstraint.openFree (βs'.map some) (LftVarConstraint.substLifetimes ρ C) =
      LftOptConstraint.substLifetimes ρ
        (LftVarConstraint.openFree ((βs'.map ρ.symm).map some) C) := by
    rw [LftVarConstraint.substLifetimes_openFree]
    simp only [List.map_map, Function.comp_def, Equiv.apply_symm_apply, List.map_id']
  rw [heq] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc
  rw [← LftCtx.extend_openFree_rename]
  exact LftLe.substLifetimes ρ (hsat c₀ hc₀)

end

/-- `Fresh.exists_perm`, with a permutation of finite support. -/
theorem Fresh.exists_perm_supp {n : Nat} {βs βs' : List Lifetime} {X : Finset Lifetime}
    (h : Fresh n βs X) (h' : Fresh n βs' X) :
    ∃ ρ : Equiv.Perm Lifetime, βs.map ρ = βs' ∧ (∀ x ∈ X, ρ x = x) ∧
      ∃ S : Finset Lifetime, ∀ x, x ∉ S → ρ x = x := by
  obtain ⟨γs, hlen, hnd, hγ⟩ :=
    Lifetime.exists_fresh_list (X ∪ βs.toFinset ∪ βs'.toFinset) n
  have hγX : ∀ γ ∈ γs, γ ∉ X := fun γ hγs hX => hγ γ hγs (by simp [hX])
  have hγβ : ∀ γ ∈ γs, γ ∉ βs := fun γ hγs hβ => hγ γ hγs (by simp [hβ])
  have hγβ' : ∀ γ ∈ γs, γ ∉ βs' := fun γ hγs hβ => hγ γ hγs (by simp [hβ])
  have hfix : ∀ x, x ∉ βs → x ∉ βs' → x ∉ γs →
      ((Lifetime.swapList βs γs).trans (Lifetime.swapList γs βs')) x = x := by
    intro x hxβ hxβ' hxγ
    simp only [Equiv.trans_apply]
    rw [Lifetime.swapList_fix hxβ hxγ, Lifetime.swapList_fix hxγ hxβ']
  refine ⟨(Lifetime.swapList βs γs).trans (Lifetime.swapList γs βs'), ?_, ?_,
    βs.toFinset ∪ βs'.toFinset ∪ γs.toFinset, fun x hx => ?_⟩
  · have hmap : βs.map ((Lifetime.swapList βs γs).trans (Lifetime.swapList γs βs')) =
        (βs.map (Lifetime.swapList βs γs)).map (Lifetime.swapList γs βs') := by
      simp only [Equiv.coe_trans, List.map_map]
    rw [hmap, Lifetime.swapList_map h.2.1 hnd (fun β hβ hγs => hγβ β hγs hβ)
        (by rw [h.1, hlen]),
      Lifetime.swapList_map hnd h'.2.1 hγβ' (by rw [h'.1, hlen])]
  · intro x hx
    exact hfix x (fun hβ => h.not_mem hβ hx) (fun hβ => h'.not_mem hβ hx)
      (fun hγs => hγX x hγs hx)
  · simp only [Finset.mem_union, List.mem_toFinset, not_or] at hx
    exact hfix x hx.1.1 hx.1.2 hx.2

/-- Mapping the free lifetimes does not change closedness. -/
theorem LftVarConstraint.closed_mapFree_iff (g : Option Lifetime → Option Lifetime)
    (C : List LftVarConstraint) :
    LftVarConstraint.Closed (LftVarConstraint.mapFree g C) ↔ LftVarConstraint.Closed C := by
  have hv : ∀ x : Option LftVar, LftVar.ClosedIn [] (LftVar.mapFree g x) ↔ LftVar.ClosedIn [] x := by
    intro x
    rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
    · simp only [LftVar.mapFree]
      rcases g none with _ | a
      · simp [LftVar.ofOpt, LftVar.ClosedIn]
      · simp [LftVar.ofOpt, LftVar.ClosedIn]
    · simp only [LftVar.mapFree]
      rcases g (some γ) with _ | a
      · simp [LftVar.ofOpt, LftVar.ClosedIn]
      · simp [LftVar.ofOpt, LftVar.ClosedIn]
    · simp [LftVar.mapFree]
  simp only [LftVarConstraint.Closed, LftVarConstraint.ClosedIn, LftVarConstraint.mapFree,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hv]

/-- Two fresh openings of a function-pointer premise are exchanged by a
    permutation fixing the context and the pointers. -/
theorem fnPtr_rechoose {Γ : LftCtx} {m : Nat} {C' : List LftVarConstraint} {X : Finset Lifetime}
    {β₀ βs : List Lifetime} (hX : ∀ x ∈ LftVarConstraint.lifetimes C', x ∈ X)
    (h₀ : Fresh m β₀ (Γ.lifetimes ∪ X)) (h₁ : Fresh m βs (Γ.lifetimes ∪ X)) :
    ∃ ρ : Equiv.Perm Lifetime,
      (Γ.extend β₀ (LftVarConstraint.openFree (β₀.map some) C')).substLifetimes ρ =
        Γ.extend βs (LftVarConstraint.openFree (βs.map some) C') ∧
      ∀ x : Ty, (∀ y ∈ x.fullLifetimes, y ∈ X) →
        (x.open (β₀.map some)).substLifetimes ρ = x.open (βs.map some) := by
  obtain ⟨ρ, hmap, hfix⟩ := h₀.exists_perm h₁
  refine ⟨ρ, ?_, fun x hx => ?_⟩
  · rw [LftCtx.extend_substLifetimes, LftVarConstraint.substLifetimes_openFree, hmap,
      LftCtx.substLifetimes_eq_self ρ (fun y hy => hfix y (Finset.mem_union_left _ hy)),
      LftVarConstraint.substLifetimes_eq_self
        (fun y hy => hfix y (Finset.mem_union_right _ (hX y hy)))]
  · rw [Ty.substLifetimes_openBody, hmap,
      Ty.substLifetimes_eq_self (fun y hy => hfix y (Finset.mem_union_right _ (hx y hy)))]

/-- `Γ' = Γ.freshBelow γ` keeps the lifetimes of `Γ`. -/
theorem LftCtx.lifetimes_subset_freshBelow (Γ : LftCtx) (γ : Lifetime) :
    Γ.lifetimes ⊆ (Γ.freshBelow γ).lifetimes := by
  intro x hx
  simp only [LftCtx.lifetimes, LftCtx.freshBelow, Finset.mem_union,
    Finset.mem_insert] at hx ⊢
  tauto

/-- A map fixing the live lifetimes of `Γ` commutes with `replace_dead(Γ, ·)`: the
    replaced lifetimes are live or the replacing one. -/
theorem LftCtx.substDead_map_of_fix {ρ : Lifetime → Lifetime} {Γ : LftCtx} (γ₀ : Lifetime)
    (hfix : ∀ x ∈ Γ.live, ρ x = x) (a : Option Lifetime) :
    Option.map ρ (Γ.replaceDead γ₀ a) = Γ.replaceDead (ρ γ₀) a := by
  unfold LftCtx.replaceDead
  by_cases hd : LftDead Γ a
  · simp only [ite_eq_left hd, Option.map_some]
  · rw [ite_eq_right hd, ite_eq_right hd]
    rcases a with _ | x
    · exact absurd (LftDead.emptyDead rfl) hd
    · have hx : x ∈ Γ.live := by
        by_contra hn
        exact hd (.dead rfl hn)
      simp only [Option.map_some, hfix x hx]

/-- A map fixing the live lifetimes of `Γ` sends a value with its dead lifetimes replaced
    by `γ₀` to the same value with its dead lifetimes replaced by the image of `γ₀`,
    whatever its other (layout-annotation) lifetimes. -/
theorem Ty.substLifetimes_mapOpt_substDead_of_fix {ρ : Lifetime → Lifetime} {Γ : LftCtx}
    (γ₀ : Lifetime) (hfix : ∀ x ∈ Γ.live, ρ x = x) (v : Ty) :
    (v.mapOptLifetimes (Γ.replaceDead γ₀)).substLifetimes ρ =
      v.mapOptLifetimes (Γ.replaceDead (ρ γ₀)) := by
  rw [Ty.substLifetimes_eq_mapOpt, Ty.mapOptLifetimes_comp]
  congr 1
  funext a
  exact LftCtx.substDead_map_of_fix γ₀ hfix a

/-- `Ty.substLifetimes_mapOpt_substDead_of_fix` on constraint lists. -/
theorem LftVarConstraint.substLifetimes_mapFree_substDead_of_fix {ρ : Lifetime → Lifetime}
    {Γ : LftCtx} (γ₀ : Lifetime) (hfix : ∀ x ∈ Γ.live, ρ x = x)
    (C : List LftVarConstraint) :
    LftVarConstraint.substLifetimes ρ (LftVarConstraint.mapFree (Γ.replaceDead γ₀) C) =
      LftVarConstraint.mapFree (Γ.replaceDead (ρ γ₀)) C := by
  rw [LftVarConstraint.substLifetimes_eq_mapFree, LftVarConstraint.mapFree_comp]
  congr 1
  funext a
  exact LftCtx.substDead_map_of_fix γ₀ hfix a

/-- Two fresh choices `(γ₀, β⃗₀)`, `(γ, β⃗)` of a function-pointer premise (new FnPtr
    rule: replaced components, opened at `Γ'`) are exchanged by a permutation fixing the
    context and the pointers. -/
theorem fnPtr_rechoose_γ {Γ : LftCtx} {m : Nat} {C' : List LftVarConstraint}
    {X : Finset Lifetime} {γ₀ γ : Lifetime} {β₀ βs : List Lifetime}
    (hγ₀ : γ₀ ∉ Γ.lifetimes ∪ X) (hγ : γ ∉ Γ.lifetimes ∪ X)
    (h₀ : Fresh m β₀ ((Γ.freshBelow γ₀).lifetimes ∪ X))
    (h₁ : Fresh m βs ((Γ.freshBelow γ).lifetimes ∪ X)) :
    ∃ ρ : Equiv.Perm Lifetime,
      ((Γ.freshBelow γ₀).extend β₀ (LftVarConstraint.openFree (β₀.map some)
          (LftVarConstraint.mapFree (Γ.replaceDead γ₀) C'))).substLifetimes ρ =
        (Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.replaceDead γ) C')) ∧
      (∀ x : Ty,
        ((x.mapOptLifetimes (Γ.replaceDead γ₀)).open (β₀.map some)).substLifetimes ρ =
          (x.mapOptLifetimes (Γ.replaceDead γ)).open (βs.map some)) ∧
      β₀.map ρ = βs ∧
      (∀ C₀ : List LftVarConstraint,
        LftVarConstraint.substLifetimes ρ (LftVarConstraint.mapFree (Γ.replaceDead γ₀) C₀) =
          LftVarConstraint.mapFree (Γ.replaceDead γ) C₀) ∧
      (∀ x : Ty,
        (x.mapOptLifetimes (Γ.replaceDead γ₀)).substLifetimes ρ =
          x.mapOptLifetimes (Γ.replaceDead γ)) ∧
      ∃ S : Finset Lifetime, ∀ x, x ∉ S → ρ x = x := by
  have hsub : ∀ δ, Γ.lifetimes ∪ X ⊆ (Γ.freshBelow δ).lifetimes ∪ X := fun δ y hy => by
    rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.mem_union_left _ (LftCtx.lifetimes_subset_freshBelow Γ δ hy)
    · exact Finset.mem_union_right _ hy
  have hF : ∀ δ bs, δ ∉ Γ.lifetimes ∪ X → Fresh m bs ((Γ.freshBelow δ).lifetimes ∪ X) →
      Fresh (m + 1) (δ :: bs) (Γ.lifetimes ∪ X) := fun δ bs hδ h => by
    refine Fresh.of_forall (by simp [h.1]) (List.nodup_cons.mpr ⟨fun hm => h.not_mem hm
      (Finset.mem_union_left _ (LftCtx.mem_lifetimes_freshBelow Γ δ)), h.2.1⟩)
      (fun β hβ => ?_)
    rcases List.mem_cons.mp hβ with rfl | hβ
    · exact hδ
    · exact fun hm => h.not_mem hβ (hsub δ hm)
  obtain ⟨ρ, hmap, hfix, hsupp⟩ := (hF γ₀ β₀ hγ₀ h₀).exists_perm_supp (hF γ βs hγ h₁)
  simp only [List.map_cons, List.cons.injEq] at hmap
  obtain ⟨hργ, hmap⟩ := hmap
  have hΓρ : Γ.substLifetimes ρ = Γ :=
    LftCtx.substLifetimes_eq_self ρ (fun y hy => hfix y (Finset.mem_union_left _ hy))
  have hfb : (Γ.freshBelow γ₀).substLifetimes ρ = Γ.freshBelow γ := by
    rw [LftCtx.freshBelow_substLifetimesR, hΓρ, hργ]
  have hlive : ∀ x ∈ Γ.live, ρ x = x := fun x hx => hfix x (Finset.mem_union_left _
    (by simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hx))
  have hCs : ∀ C₀ : List LftVarConstraint,
      LftVarConstraint.substLifetimes ρ (LftVarConstraint.mapFree (Γ.replaceDead γ₀) C₀) =
        LftVarConstraint.mapFree (Γ.replaceDead γ) C₀ := fun C₀ => by
    rw [LftVarConstraint.substLifetimes_mapFree_substDead_of_fix γ₀ hlive, hργ]
  have hunopen : ∀ x : Ty,
      (x.mapOptLifetimes (Γ.replaceDead γ₀)).substLifetimes ρ =
        x.mapOptLifetimes (Γ.replaceDead γ) := fun x => by
    rw [Ty.substLifetimes_mapOpt_substDead_of_fix γ₀ hlive, hργ]
  refine ⟨ρ, ?_, fun x => ?_, hmap, hCs, hunopen, hsupp⟩
  · rw [LftCtx.extend_substLifetimes, LftVarConstraint.substLifetimes_openFree, hmap, hfb,
      hCs C']
  · rw [Ty.substLifetimes_openBody, hmap, hunopen x]

end BorrowCheck.BC

end
