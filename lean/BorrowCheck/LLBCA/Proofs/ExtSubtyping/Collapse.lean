/-
  BorrowCheck.LLBCA.Proofs.ExtSubtyping.Collapse — extended subtyping is preserved by the
  collapse morphisms of extended lifetime contexts (`ExtMorph`).

  The extended analogue of `BC/Proofs/SubtypingCollapse.lean`: a derivation in an
  extended context `Γ = ⟨Ξ, H, R, Y⟩` maps along `σ` to a derivation in
  `Γ' = ⟨Ξ', H', R', Y'⟩` whenever `σ` is a collapse morphism `Ξ → Ξ'` (`LftMorph`) that
  reflects the forbidden lifetimes, sends `H` into `H'` and `R` into `R'` injectively, and
  sends the live lifetimes of `H ∪ R` to live lifetimes of `Ξ'` constraining nothing
  (`ExtMorph`). Context weakening, renaming, adding a live lifetime and growing the hide
  set are instances. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.SubtypingCollapse
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Erase

@[expose] public section

open scoped Classical

namespace BorrowCheck.BC

variable {μ : LLBCA.ExtMode}

/-! ### Unconstrained lifetimes -/

/-- `z` is live in `Ξ` and the shorter end of no constraint of `Ξ` but the reflexive
    `z ≤ z`. Proof-only. -/
def LftCtx.Unconstrained (Ξ : LftCtx) (z : Lifetime) : Prop :=
  z ∈ Ξ.live ∧ ∀ c ∈ Ξ.constraints, c.shorter = z → c.longer = z

/-- A lifetime that is the shorter end of no constraint is unconstrained. -/
theorem LftCtx.Unconstrained.of_ne {Ξ : LftCtx} {z : Lifetime} (hz : z ∈ Ξ.live)
    (hc : ∀ c ∈ Ξ.constraints, c.shorter ≠ z) : Ξ.Unconstrained z :=
  ⟨hz, fun c hc' he => absurd he (hc c hc')⟩

/-- An unconstrained lifetime only outlives itself. -/
theorem LftCtx.Unconstrained.le_eq {Ξ : LftCtx} {z : Lifetime} (hz : Ξ.Unconstrained z)
    {b : Option Lifetime} (hle : LftLe Ξ (some z) b) : b = some z := by
  suffices ∀ a b, LftLe Ξ a b → a = some z → b = some z from this _ _ hle rfl
  intro a b h
  induction h with
  | refl heq => intro ha; rw [← heq, ha]
  | assum hc =>
      intro ha
      cases ha
      exact congrArg some (hz.2 _ hc rfl)
  | trans _ _ ih₁ ih₂ => intro ha; exact ih₂ (ih₁ ha)
  | deadLe hd =>
      intro ha
      subst ha
      exact absurd hz.1 (LftDead.some_iff.mp hd)

/-- Killing another lifetime keeps an unconstrained lifetime unconstrained. -/
theorem LftCtx.Unconstrained.kill {Ξ : LftCtx} {z : Lifetime} (hz : Ξ.Unconstrained z)
    {α : Option Lifetime} (hα : α ≠ some z) : (Ξ.kill α).Unconstrained z := by
  rcases α with _ | a
  · exact hz
  · refine ⟨?_, fun c hc => hz.2 c (Finset.mem_filter.mp hc).1⟩
    simp only [LftCtx.kill, LftCtx.killSet, Finset.mem_filter, Finset.mem_singleton,
      exists_eq_left]
    exact ⟨hz.1, fun hle => hα (hz.le_eq hle)⟩

/-! ### Opening no binder -/

namespace LftMorph

variable {g : Option Lifetime → Option Lifetime} {Γ Γ' : LftCtx}

/-- **Adding constraints.** `LftMorph.extend` with no opened lifetime, without its
    hypothesis that the live lifetimes of the source map to live lifetimes. -/
theorem extendNil (h : LftMorph g Γ Γ') (E : List LftOptConstraint) :
    LftMorph g (Γ.extend [] E) (Γ'.extend [] (E.map (optMap g))) := by
  set P := Γ.extendPre [] E
  set P' := Γ'.extendPre [] (E.map (optMap g))
  have hPP' : Ctx.Le P' (Γ'.extend [] (E.map (optMap g))) := by
    rw [LftCtx.extend_eq_killSet]; exact Ctx.Le.killSet_self _ _
  have hdeadP : ∀ a, LftDead P a → LftDead P' (g a) := by
    intro a ha
    cases ha with
    | empty => rw [h.none]; exact .empty
    | mem hn =>
        rename_i x
        have hxΓ : x ∉ Γ.live := fun hx => hn (LftCtx.mem_extendPre_live.mpr (Or.inl hx))
        have hd := h.dead x hxΓ
        rcases hgx : g (some x) with _ | y
        · exact .empty
        · rw [hgx] at hd
          cases hd with
          | mem hyn =>
              refine .mem (fun hy => ?_)
              rcases LftCtx.mem_extendPre_live.mp hy with hy | hy
              · exact hyn hy
              · simp at hy
  have hkill : ∀ e ∈ E, ∀ y, (optMap g e).shorter = some y → y ∈ P'.live →
      LftDead P' (optMap g e).longer →
      LftDead (Γ'.extend [] (E.map (optMap g))) (some y) := by
    intro e he y hy hyl hd
    rw [LftCtx.extend_eq_killSet]
    exact LftDead.killSet_mem _ (LftCtx.mem_extendKilled.mpr
      ⟨hyl, optMap g e, List.mem_map_of_mem he, hy, hd⟩)
  have hm : LftMorph g P (Γ'.extend [] (E.map (optMap g))) := by
    refine ⟨fun k hk => ?_, fun x hx => hPP'.lftDead (hdeadP _ (.mem hx)), h.none, h.cofin⟩
    obtain ⟨u, v⟩ := k
    rcases LftCtx.mem_extendPre_constraints hk with hk | ⟨⟨e, he, hu, hv⟩, -, -⟩
    · rcases LftLe.dead_or_of_constraints_subset (Γ' := P')
          (fun k hk => Finset.mem_union_left _ hk) (h.le _ hk) with hd | hle
      · refine .deadLe (hPP'.lftDead ?_)
        rcases hgu : g (some u) with _ | y
        · exact .empty
        · rw [hgu] at hd
          refine .mem fun hy => ?_
          rcases LftCtx.mem_extendPre_live.mp hy with hy | hy
          · exact LftDead.some_iff.mp hd hy
          · simp at hy
      · exact hPP'.lftLe hle
    · rcases hgu : g (some u) with _ | y
      · exact .deadLe .empty
      · by_cases hy : y ∈ P'.live
        · rcases hgv : g (some v) with _ | z
          · exact .deadLe (hkill e he y (by simp only [optMap, hu, hgu]) hy
              (by simp only [optMap, hv, hgv]; exact .empty))
          · by_cases hz : z ∈ P'.live
            · exact hPP'.lftLe (.assum (LftCtx.mem_extendPre_constraints_of
                (List.mem_map_of_mem he) (by simp only [optMap, hu, hgu])
                (by simp only [optMap, hv, hgv]) hy hz))
            · exact .deadLe (hkill e he y (by simp only [optMap, hu, hgu]) hy
                (by simp only [optMap, hv, hgv]; exact .mem hz))
        · exact .deadLe (hPP'.lftDead (.mem hy))
  rw [LftCtx.extend_eq_killSet Γ]
  refine hm.killSet (fun k hk => ?_)
  obtain ⟨-, e, he, hk, hd⟩ := LftCtx.mem_extendKilled.mp hk
  rcases hgk : g (some k) with _ | y
  · exact .empty
  · by_cases hy : y ∈ P'.live
    · exact hkill e he y (by simp only [optMap, hk, hgk]) hy
        (by simpa only [optMap] using hdeadP _ hd)
    · exact hPP'.lftDead (.mem hy)

end LftMorph

/-- Adding constraints none of which starts at an unconstrained lifetime keeps it
    unconstrained. -/
theorem LftCtx.Unconstrained.extendNil {Ξ : LftCtx} {z : Lifetime} (hz : Ξ.Unconstrained z)
    {C : List LftOptConstraint} (hC : ∀ c ∈ C, c.shorter ≠ some z) :
    (Ξ.extend [] C).Unconstrained z := by
  have hzP : (Ξ.extendPre [] C).Unconstrained z := by
    refine ⟨LftCtx.mem_extendPre_live.mpr (Or.inl hz.1), fun c hc => ?_⟩
    obtain ⟨u, v⟩ := c
    rcases LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨e, he, hu, -⟩, -, -⟩
    · exact hz.2 _ hc
    · rintro rfl
      exact absurd hu (hC e he)
  rw [LftCtx.extend_eq_killSet]
  refine ⟨?_, fun c hc => hzP.2 c (Finset.mem_filter.mp hc).1⟩
  simp only [LftCtx.killSet, Finset.mem_filter]
  refine ⟨hzP.1, fun ⟨k, hk, hle⟩ => ?_⟩
  have hkz := hzP.le_eq hle
  cases hkz
  obtain ⟨-, e, he, hk, -⟩ := LftCtx.mem_extendKilled.mp hk
  exact hC e he hk

/-! ### Lifetimes of renamed types -/

theorem Values.foldl_lifetimes_substLifetimes (f : Lifetime → Lifetime) (τs : List BC.Value)
    (ih : ∀ τ ∈ τs, (τ.substLifetimes f).lifetimes = τ.lifetimes.image f) :
    (τs.map (BC.Value.substLifetimes f)).foldl
        (fun (acc : Finset Lifetime) (τ : BC.Value) => acc ∪ τ.lifetimes) ∅ =
      (τs.foldl (fun (acc : Finset Lifetime) (τ : BC.Value) => acc ∪ τ.lifetimes) ∅).image f := by
  have gen : ∀ (τs : List BC.Value) (acc : Finset Lifetime),
      (∀ τ ∈ τs, (τ.substLifetimes f).lifetimes = τ.lifetimes.image f) →
      (τs.map (BC.Value.substLifetimes f)).foldl
          (fun (acc : Finset Lifetime) (τ : BC.Value) => acc ∪ τ.lifetimes) (acc.image f) =
        (τs.foldl (fun (acc : Finset Lifetime) (τ : BC.Value) => acc ∪ τ.lifetimes) acc).image f := by
    intro τs
    induction τs with
    | nil => intro acc _; rfl
    | cons τ τs ihs =>
        intro acc h
        simp only [List.map_cons, List.foldl_cons]
        rw [h τ (List.mem_cons_self ..), ← Finset.image_union]
        exact ihs _ (fun τ' hτ' => h τ' (List.mem_cons_of_mem _ hτ'))
  simpa using gen τs ∅ ih

/-- Renaming the lifetimes of a BC type renames its non-layout lifetimes. -/
theorem Value.lifetimes_substLifetimes (f : Lifetime → Lifetime) (τ : BC.Value) :
    (τ.substLifetimes f).lifetimes = τ.lifetimes.image f := by
  induction τ using BC.Value.induct_open with
  | lit => simp [BC.Value.substLifetimes, BC.Value.lifetimes]
  | var => simp [BC.Value.substLifetimes, BC.Value.lifetimes]
  | symbolic => simp [BC.Value.substLifetimes, BC.Value.lifetimes]
  | tuple τs ih =>
      simp only [BC.Value.substLifetimes, BC.Value.lifetimes]
      exact BC.Values.foldl_lifetimes_substLifetimes f τs ih
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.substLifetimes, BC.Value.lifetimes, ihp, ihc,
        BC.LftVar.freeLifetimes_map_rename, Finset.image_union]
  | shrBorrow α τ ih =>
      simp only [BC.Value.substLifetimes, BC.Value.lifetimes, ih, BC.LftVar.freeLifetimes_map_rename,
        Finset.image_union]
  | mutLoan α τ ih =>
      simp only [BC.Value.substLifetimes, BC.Value.lifetimes, ih, BC.LftVar.freeLifetimes_map_rename,
        Finset.image_union]
  | shrLoan α τ ih =>
      simp only [BC.Value.substLifetimes, BC.Value.lifetimes, ih, BC.LftVar.freeLifetimes_map_rename,
        Finset.image_union]
  | resLoan α p c β fr ihp ihc ihf =>
      simp only [BC.Value.substLifetimes, BC.Value.lifetimes, ihp, ihc, ihf,
        BC.LftVar.freeLifetimes_map_rename, Finset.image_union]
  | resBorrow α p β fr ihp ihf =>
      simp only [BC.Value.substLifetimes, BC.Value.lifetimes, ihp, ihf,
        BC.LftVar.freeLifetimes_map_rename, Finset.image_union]
  | box τ ih => simp only [BC.Value.substLifetimes, BC.Value.lifetimes, ih]
  | bot τ ih => simp [BC.Value.substLifetimes, BC.Value.lifetimes]
  | adt T αs τs ih =>
      simp only [BC.Value.substLifetimes, BC.Value.lifetimes, Finset.image_union,
        BC.Values.foldl_lifetimes_substLifetimes f τs ih]
      congr 1
      ext x
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨α, hα, rfl⟩, hx⟩
        rcases α with _ | ⟨a⟩ | b
        · simp [BC.LftVar.toFree?] at hx
        · simp only [Option.map_some, BC.LftVar.rename, BC.LftVar.toFree?, Option.toList_some,
            List.mem_singleton] at hx
          subst hx
          exact ⟨a, ⟨some (BC.LftVar.free a), hα, by simp [BC.LftVar.toFree?]⟩, rfl⟩
        · simp [BC.LftVar.rename, BC.LftVar.toFree?] at hx
      · rintro ⟨y, ⟨α, hα, hy⟩, rfl⟩
        rcases α with _ | ⟨a⟩ | b
        · simp [BC.LftVar.toFree?] at hy
        · simp only [BC.LftVar.toFree?, Option.toList_some, List.mem_singleton] at hy
          subst hy
          exact ⟨_, ⟨some (BC.LftVar.free y), hα, rfl⟩, by simp [BC.LftVar.rename, BC.LftVar.toFree?]⟩
        · simp [BC.LftVar.toFree?] at hy
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Value.substLifetimes, BC.Value.lifetimes,
        BC.Values.foldl_lifetimes_substLifetimes f υs ihυ]
  | fnPtr n C τs τ ihs ih _ =>
      rw [BC.Value.substLifetimes_fnPtr]
      simp only [BC.Value.lifetimes, Finset.image_union, ih,
        BC.Values.foldl_lifetimes_substLifetimes f τs ihs,
        BC.LftVarConstraint.lifetimes_substLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.substLifetimes, BC.Value.lifetimes, ih₀, ih₁, Finset.image_union]


/-! ### Morphisms of extended contexts -/

/-- `σ` maps the extended context `Γ = ⟨Ξ, H, R, Y⟩` into `Γ' = ⟨Ξ', H', R', Y'⟩`:
    it is a collapse morphism `Ξ → Ξ'`, the preimages of `Y'`, `H'` and `R'` are in `Y`,
    `H ∪ Y` and `R ∪ Y` (so `σ` reflects the forbidden lifetimes), `σ` sends `H` into
    `H'` and `R` into `R'` injectively, the live lifetimes of `H ∪ R` to lifetimes live in
    `Ξ'` and constraining nothing, and `H ∪ R ⊆ lifetimes(Γ)`. Proof-only. -/
structure ExtMorph (σ : Lifetime → Lifetime) (Γ Γ' : ExtLftCtx) : Prop where
  ctx : LftMorph (Option.map σ) Γ.ctx Γ'.ctx
  consumed : ∀ x, σ x ∈ Γ'.consumed → x ∈ Γ.consumed
  hide_inv : ∀ x, σ x ∈ Γ'.hide → x ∈ Γ.hide ∨ x ∈ Γ.consumed
  reveal_inv : ∀ x, σ x ∈ Γ'.reveal → x ∈ Γ.reveal ∨ x ∈ Γ.consumed
  hide : ∀ x ∈ Γ.hide, σ x ∈ Γ'.hide
  reveal : ∀ x ∈ Γ.reveal, σ x ∈ Γ'.reveal
  inj : ∀ x ∈ Γ.exists, ∀ y ∈ Γ.exists, σ x = σ y → x = y
  uncon : ∀ x ∈ Γ.exists, LftLive Γ.ctx x → Γ'.ctx.Unconstrained (σ x)
  lifetimes : ∀ x ∈ Γ.exists, x ∈ Γ.lifetimes

/-- The image of the shared-loan index `Α` is in `Α'`, up to lifetimes dead in `Ξ'`.
    Proof-only. -/
def ExtMorph.AlphaRel (σ : Lifetime → Lifetime) (Ξ' : LftCtx) (Α Α' : LftSet) : Prop :=
  ∀ β ∈ Α, LftDead Ξ' (β.map σ) ∨ β.map σ ∈ Α'

namespace ExtMorph

variable {σ : Lifetime → Lifetime} {Γ Γ' : ExtLftCtx}

theorem exists_inv (h : ExtMorph σ Γ Γ') {x : Lifetime} (hx : σ x ∈ Γ'.exists) :
    x ∈ Γ.exists ∨ x ∈ Γ.consumed := by
  simp only [ExtLftCtx.exists, Finset.mem_union] at hx ⊢
  rcases hx with hx | hx
  · rcases h.hide_inv x hx with hx | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
  · rcases h.reveal_inv x hx with hx | hx
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx

/-- `σ` reflects the forbidden lifetimes. -/
theorem forbidden (h : ExtMorph σ Γ Γ') {x : Lifetime} (hx : σ x ∈ Γ'.forbidden) :
    x ∈ Γ.forbidden := by
  simp only [ExtLftCtx.forbidden, Finset.mem_union] at hx ⊢
  rcases hx with hx | hx
  · exact h.exists_inv hx
  · exact Or.inr (h.consumed x hx)

theorem exists_map (h : ExtMorph σ Γ Γ') {x : Lifetime} (hx : x ∈ Γ.exists) :
    σ x ∈ Γ'.exists := by
  simp only [ExtLftCtx.exists, Finset.mem_union] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl (h.hide x hx)
  · exact Or.inr (h.reveal x hx)

theorem noForbidden (h : ExtMorph σ Γ Γ') {τ : Value} (hτ : Γ.NoForbidden τ) :
    Γ'.NoForbidden (τ.substLifetimes σ) := by
  unfold ExtLftCtx.NoForbidden at hτ ⊢
  rw [Value.lifetimes_substLifetimes, Finset.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy₁
  exact (Finset.eq_empty_iff_forall_notMem.mp hτ) x
    (Finset.mem_inter.mpr ⟨hx, h.forbidden hy₂⟩)

theorem notForbidden (h : ExtMorph σ Γ Γ') {α : Option Lifetime} (hα : Γ.NotForbidden α) :
    Γ'.NotForbidden (α.map σ) := by
  intro a ha hm
  rcases α with _ | x
  · cases ha
  · simp only [Option.map_some, Option.some.injEq] at ha
    subst ha
    exact hα x rfl (h.forbidden hm)

/-- A non-forbidden lifetime is not identified with a lifetime of `H ∪ R`. -/
theorem ne_of_notForbidden (h : ExtMorph σ Γ Γ') {α : Option Lifetime}
    (hα : Γ.NotForbidden α) {x : Lifetime} (hx : x ∈ Γ.exists) : α.map σ ≠ some (σ x) := by
  intro he
  rcases α with _ | a
  · cases he
  · simp only [Option.map_some, Option.some.injEq] at he
    have hm : σ a ∈ Γ'.forbidden := by
      rw [he]
      exact Finset.mem_union_left _ (h.exists_map hx)
    exact hα a rfl (h.forbidden hm)

theorem alphaRel_image (Ξ' : LftCtx) (Α : LftSet) :
    AlphaRel σ Ξ' Α (Α.image (Option.map σ)) :=
  fun _ hβ => Or.inr (Finset.mem_image_of_mem _ hβ)

theorem alphaRel_insert {Ξ' : LftCtx} {Α Α' : LftSet} (hΑ : AlphaRel σ Ξ' Α Α')
    (β : Option Lifetime) : AlphaRel σ Ξ' (insert β Α) (insert (β.map σ) Α') := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with rfl | hγ
  · exact Or.inr (Finset.mem_insert_self _ _)
  · rcases hΑ γ hγ with hd | hm
    · exact Or.inl hd
    · exact Or.inr (Finset.mem_insert_of_mem hm)

theorem alphaRel_empty (Ξ' : LftCtx) (Α' : LftSet) : AlphaRel σ Ξ' ∅ Α' :=
  fun _ hβ => absurd hβ (Finset.notMem_empty _)

theorem alphaRel_ctxLe {Ξ' Ξ'' : LftCtx} {Α Α' : LftSet} (hΑ : AlphaRel σ Ξ' Α Α')
    (hle : Ctx.Le Ξ' Ξ'') : AlphaRel σ Ξ'' Α Α' := by
  intro β hβ
  rcases hΑ β hβ with hd | hm
  · exact Or.inl (hle.lftDead hd)
  · exact Or.inr hm

theorem alphaRel_filterLe (h : ExtMorph σ Γ Γ') {Α Α' : LftSet}
    (hΑ : AlphaRel σ Γ'.ctx Α Α') (μ : Option Lifetime) :
    AlphaRel σ Γ'.ctx (LftSet.filterLe Γ.ctx μ Α) (LftSet.filterLe Γ'.ctx (μ.map σ) Α') := by
  intro β hβ
  obtain ⟨-, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  by_cases hd : LftDead Γ'.ctx (β.map σ)
  · exact Or.inl hd
  · refine Or.inr (LftSet.mem_filterLe.mpr ⟨?_, h.ctx.lftLe hle, ?_⟩)
    · rcases hb : β.map σ with _ | b
      · rw [hb] at hd; exact absurd .empty hd
      · rw [hb] at hd
        exact by_contra fun hn => hd (.mem hn)
    · rcases hΑ γ hγ with hdγ | hmγ
      · exact absurd (LftDead.leDead hdγ (h.ctx.lftLe hβγ)) hd
      · exact ⟨γ.map σ, hmγ, h.ctx.lftLe hβγ⟩

end ExtMorph

/-! ### Closure of `ExtMorph` under the context operations of the rules -/

namespace ExtMorph

variable {σ : Lifetime → Lifetime} {Γ Γ' : ExtLftCtx}

/-- A morphism between contexts without hide nor reveal. -/
theorem of_sealed (hctx : LftMorph (Option.map σ) Γ.ctx Γ'.ctx)
    (hY : ∀ x, σ x ∈ Γ'.consumed → x ∈ Γ.consumed) (hH : Γ.hide = ∅) (hR : Γ.reveal = ∅)
    (hH' : Γ'.hide = ∅) (hR' : Γ'.reveal = ∅) : ExtMorph σ Γ Γ' := by
  have hE : Γ.exists = ∅ := by simp [ExtLftCtx.exists, hH, hR]
  refine ⟨hctx, hY, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hH'] at hx; exact absurd hx (Finset.notMem_empty _)
  · rw [hR'] at hx; exact absurd hx (Finset.notMem_empty _)
  · rw [hH] at hx; exact absurd hx (Finset.notMem_empty _)
  · rw [hR] at hx; exact absurd hx (Finset.notMem_empty _)
  · rw [hE] at hx; exact absurd hx (Finset.notMem_empty _)
  · rw [hE] at hx; exact absurd hx (Finset.notMem_empty _)
  · rw [hE] at hx; exact absurd hx (Finset.notMem_empty _)

theorem toSeal (h : ExtMorph σ Γ Γ') : ExtMorph σ Γ.seal Γ'.seal :=
  of_sealed h.ctx (fun _ hx => h.forbidden hx) rfl rfl rfl rfl

/-- `σ` commutes with `seal_if_dead_μ`, since it maps `∅` to `∅` and named lifetimes to named
    lifetimes. -/
theorem sealIfDead (h : ExtMorph σ Γ Γ') (μ : LLBCA.ExtMode) (α β : Option Lifetime) :
    ExtMorph σ (μ.sealIfDead Γ α β) (μ.sealIfDead Γ' (α.map σ) (β.map σ)) := by
  cases μ with
  | permissive => exact h
  | strict =>
    simp only [LLBCA.ExtMode.sealIfDead, ExtLftCtx.sealIfDead, Option.map_eq_none_iff]
    by_cases hd : α = none ∨ β = none
    · rw [if_pos hd, if_pos hd]; exact h.toSeal
    · rw [if_neg hd, if_neg hd]; exact h

theorem sealKill (h : ExtMorph σ Γ Γ') (α : Option Lifetime) :
    ExtMorph σ (Γ.seal.kill α) (Γ'.seal.kill (α.map σ)) :=
  of_sealed (h.ctx.kill α) (fun _ hx => h.forbidden hx)
    (by simp [ExtLftCtx.kill, ExtLftCtx.seal]) (by simp [ExtLftCtx.kill, ExtLftCtx.seal])
    (by simp [ExtLftCtx.kill, ExtLftCtx.seal]) (by simp [ExtLftCtx.kill, ExtLftCtx.seal])

theorem live_of_kill {Ξ : LftCtx} {α : Option Lifetime} {x : Lifetime}
    (hx : LftLive (Ξ.kill α) x) : LftLive Ξ x := by
  rcases α with _ | a
  · exact hx
  · exact (Finset.mem_filter.mp hx).1

/-- **Killing a non-forbidden lifetime.** -/
theorem kill (h : ExtMorph σ Γ Γ') {α : Option Lifetime} (hα : Γ.NotForbidden α) :
    ExtMorph σ (Γ.kill α) (Γ'.kill (α.map σ)) := by
  have hm : LftMorph (Option.map σ) (Γ.ctx.kill α) (Γ'.ctx.kill (α.map σ)) := h.ctx.kill α
  -- a lifetime live in the killed target comes from one live in the killed source
  have hlive : ∀ x, LftLive (Γ'.ctx.kill (α.map σ)) (σ x) → LftLive (Γ.ctx.kill α) x := by
    intro x hx
    by_contra hn
    have hd := hm.dead x hn
    exact LftDead.some_iff.mp (by simpa only [Option.map_some] using hd) hx
  -- the image of a live lifetime of `H ∪ R` stays live and unconstrained
  have hun : ∀ x ∈ Γ.exists, LftLive Γ.ctx x →
      (Γ'.ctx.kill (α.map σ)).Unconstrained (σ x) :=
    fun x hx hl => (h.uncon x hx hl).kill (h.ne_of_notForbidden hα hx)
  have hEk : ∀ x, x ∈ (Γ.kill α).exists → x ∈ Γ.exists ∧ LftLive (Γ.ctx.kill α) x := by
    intro x hx
    simp only [ExtLftCtx.kill, ExtLftCtx.exists, Finset.mem_union, Finset.mem_inter] at hx
    rcases hx with ⟨hx, hl⟩ | ⟨hx, hl⟩
    · exact ⟨Finset.mem_union_left _ hx, hl⟩
    · exact ⟨Finset.mem_union_right _ hx, hl⟩
  refine ⟨hm, h.consumed, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx y hy hxy => h.inj x (hEk x hx).1 y (hEk y hy).1 hxy,
    fun x hx _ => hun x (hEk x hx).1 (live_of_kill (hEk x hx).2), fun x hx => ?_⟩
  · simp only [ExtLftCtx.kill, Finset.mem_inter] at hx ⊢
    rcases h.hide_inv x hx.1 with hx' | hx'
    · exact Or.inl ⟨hx', hlive x hx.2⟩
    · exact Or.inr hx'
  · simp only [ExtLftCtx.kill, Finset.mem_inter] at hx ⊢
    rcases h.reveal_inv x hx.1 with hx' | hx'
    · exact Or.inl ⟨hx', hlive x hx.2⟩
    · exact Or.inr hx'
  · simp only [ExtLftCtx.kill, Finset.mem_inter] at hx ⊢
    exact ⟨h.hide x hx.1, (hun x (Finset.mem_union_left _ hx.1) (live_of_kill hx.2)).1⟩
  · simp only [ExtLftCtx.kill, Finset.mem_inter] at hx ⊢
    exact ⟨h.reveal x hx.1, (hun x (Finset.mem_union_right _ hx.1) (live_of_kill hx.2)).1⟩
  · simp only [ExtLftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (hEk x hx).2))

/-- The kill-step context of ExtForgettable-MutableBorrow. -/
theorem forgetKill (h : ExtMorph σ Γ Γ') {β : Option Lifetime} (hβ : Γ.NotForbidden β) :
    ExtMorph σ ⟨(Γ.kill β).ctx, (Γ.kill β).hide, ∅, Γ.consumed ∪ Γ.reveal⟩
      ⟨(Γ'.kill (β.map σ)).ctx, (Γ'.kill (β.map σ)).hide, ∅, Γ'.consumed ∪ Γ'.reveal⟩ := by
  have hk := h.kill hβ
  refine ⟨hk.ctx, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => hk.hide x hx,
    fun x hx => absurd hx (Finset.notMem_empty _), fun x hx y hy hxy => ?_,
    fun x hx hl => ?_, fun x hx => ?_⟩
  · simp only [Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (h.consumed x hx)
    · rcases h.reveal_inv x hx with hx | hx
      · exact Or.inr hx
      · exact Or.inl hx
  · rcases hk.hide_inv x hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Finset.mem_union_left _ hx)
  · exact absurd hx (Finset.notMem_empty _)
  · have hx' : x ∈ (Γ.kill β).exists := by
      simp only [ExtLftCtx.exists, Finset.union_empty] at hx; exact Finset.mem_union_left _ hx
    have hy' : y ∈ (Γ.kill β).exists := by
      simp only [ExtLftCtx.exists, Finset.union_empty] at hy; exact Finset.mem_union_left _ hy
    exact hk.inj x hx' y hy' hxy
  · have hx' : x ∈ (Γ.kill β).exists := by
      simp only [ExtLftCtx.exists, Finset.union_empty] at hx; exact Finset.mem_union_left _ hx
    exact hk.uncon x hx' hl
  · have hx' : x ∈ (Γ.kill β).exists := by
      simp only [ExtLftCtx.exists, Finset.union_empty] at hx; exact Finset.mem_union_left _ hx
    have := hk.lifetimes x hx'
    simp only [ExtLftCtx.lifetimes, ExtLftCtx.kill, Finset.mem_union] at this ⊢
    rcases this with hl | hl
    · exact Or.inl hl
    · exact Or.inr (Or.inl hl)

/-- Removing bound lifetimes from the hide set (ExtSubtype-Cons-Adt,
    ExtForgettable-Cons-Exists). -/
theorem withHide (h : ExtMorph σ Γ Γ') {γs : List Lifetime} (hγ : γs.toFinset ⊆ Γ.hide) :
    ExtMorph σ (Γ.withHide (Γ.hide \ γs.toFinset))
      (Γ'.withHide (Γ'.hide \ (γs.map σ).toFinset)) := by
  have hE : ∀ x, x ∈ (Γ.withHide (Γ.hide \ γs.toFinset)).exists → x ∈ Γ.exists := by
    intro x hx
    simp only [ExtLftCtx.withHide, ExtLftCtx.exists, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl hx.1
    · exact Or.inr hx
  refine ⟨h.ctx, h.consumed, fun x hx => ?_, h.reveal_inv, fun x hx => ?_, h.reveal,
    fun x hx y hy => h.inj x (hE x hx) y (hE y hy), fun x hx => h.uncon x (hE x hx),
    fun x hx => h.lifetimes x (hE x hx)⟩
  · simp only [ExtLftCtx.withHide, Finset.mem_sdiff, List.mem_toFinset, List.mem_map] at hx ⊢
    rcases h.hide_inv x hx.1 with hx' | hx'
    · exact Or.inl ⟨hx', fun hg => hx.2 ⟨x, hg, rfl⟩⟩
    · exact Or.inr hx'
  · simp only [ExtLftCtx.withHide, Finset.mem_sdiff, List.mem_toFinset, List.mem_map] at hx ⊢
    refine ⟨h.hide x hx.1, fun ⟨g, hg, hgx⟩ => hx.2 ?_⟩
    have hg' : g ∈ Γ.hide := hγ (List.mem_toFinset.mpr hg)
    rw [h.inj g (Finset.mem_union_left _ hg') x (Finset.mem_union_left _ hx.1) hgx] at hg
    exact hg

/-- Removing bound lifetimes from the reveal set (ExtSubtype-Adt-Struct). -/
theorem withReveal (h : ExtMorph σ Γ Γ') {γs : List Lifetime} (hγ : γs.toFinset ⊆ Γ.reveal) :
    ExtMorph σ (Γ.withReveal (Γ.reveal \ γs.toFinset))
      (Γ'.withReveal (Γ'.reveal \ (γs.map σ).toFinset)) := by
  have hE : ∀ x, x ∈ (Γ.withReveal (Γ.reveal \ γs.toFinset)).exists → x ∈ Γ.exists := by
    intro x hx
    simp only [ExtLftCtx.withReveal, ExtLftCtx.exists, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr hx.1
  refine ⟨h.ctx, h.consumed, h.hide_inv, fun x hx => ?_, h.hide, fun x hx => ?_,
    fun x hx y hy => h.inj x (hE x hx) y (hE y hy), fun x hx => h.uncon x (hE x hx),
    fun x hx => h.lifetimes x (hE x hx)⟩
  · simp only [ExtLftCtx.withReveal, Finset.mem_sdiff, List.mem_toFinset, List.mem_map] at hx ⊢
    rcases h.reveal_inv x hx.1 with hx' | hx'
    · exact Or.inl ⟨hx', fun hg => hx.2 ⟨x, hg, rfl⟩⟩
    · exact Or.inr hx'
  · simp only [ExtLftCtx.withReveal, Finset.mem_sdiff, List.mem_toFinset, List.mem_map] at hx ⊢
    refine ⟨h.reveal x hx.1, fun ⟨g, hg, hgx⟩ => hx.2 ?_⟩
    have hg' : g ∈ Γ.reveal := hγ (List.mem_toFinset.mpr hg)
    rw [h.inj g (Finset.mem_union_right _ hg') x (Finset.mem_union_right _ hx.1) hgx] at hg
    exact hg

end ExtMorph

namespace ExtMorph

variable {σ : Lifetime → Lifetime} {Γ Γ' : ExtLftCtx}

/-- The child of the target split corresponding to a child `Θ` of the source split:
    the images of its hide and reveal sets. Proof-only. -/
def splitImage (σ : Lifetime → Lifetime) (Γ' Θ : ExtLftCtx) : ExtLftCtx :=
  ⟨Γ'.ctx, Θ.hide.image σ, Θ.reveal.image σ,
    Γ'.consumed ∪ (Γ'.exists \ (Θ.hide.image σ ∪ Θ.reveal.image σ))⟩

theorem Split.hide_sub {Γs : List ExtLftCtx} (hs : Γ.Split Γs) (k : Nat) (hk : k < Γs.length) :
    Γs[k].hide ⊆ Γ.hide := fun _ hx =>
  hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hx⟩)

theorem Split.reveal_sub {Γs : List ExtLftCtx} (hs : Γ.Split Γs) (k : Nat)
    (hk : k < Γs.length) : Γs[k].reveal ⊆ Γ.reveal := fun _ hx =>
  hs.2.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hx⟩)

theorem Split.exists_sub {Γs : List ExtLftCtx} (hs : Γ.Split Γs) (k : Nat)
    (hk : k < Γs.length) : Γs[k].exists ⊆ Γ.exists := by
  intro x hx
  simp only [ExtLftCtx.exists, Finset.mem_union] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl (Split.hide_sub hs k hk hx)
  · exact Or.inr (Split.reveal_sub hs k hk hx)

/-- The children of a split are mapped to the children of the image split. -/
theorem split_child (h : ExtMorph σ Γ Γ') {Γs : List ExtLftCtx} (hs : Γ.Split Γs) (k : Nat)
    (hk : k < Γs.length) : ExtMorph σ Γs[k] (splitImage σ Γ' Γs[k]) := by
  have hctx : Γs[k].ctx = Γ.ctx := hs.1 ⟨k, hk⟩
  have hcons : Γs[k].consumed = Γ.consumed ∪ (Γ.exists \ Γs[k].exists) := hs.2.2.2.2 ⟨k, hk⟩
  have hEk := Split.exists_sub hs k hk
  refine ⟨by rw [hctx]; exact h.ctx, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => Finset.mem_image_of_mem _ hx, fun x hx => Finset.mem_image_of_mem _ hx,
    fun x hx y hy => h.inj x (hEk hx) y (hEk hy), fun x hx hl => ?_, fun x hx => ?_⟩
  · rw [hcons]
    simp only [splitImage, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    rcases hx with hx | ⟨hx, hnk⟩
    · exact Or.inl (h.consumed x hx)
    · rcases h.exists_inv hx with hx' | hx'
      · refine Or.inr ⟨hx', fun hxk => hnk ?_⟩
        simp only [ExtLftCtx.exists, Finset.mem_union] at hxk
        rcases hxk with hxk | hxk
        · exact Or.inl (Finset.mem_image_of_mem _ hxk)
        · exact Or.inr (Finset.mem_image_of_mem _ hxk)
      · exact Or.inl hx'
  · obtain ⟨g, hg, hgx⟩ := Finset.mem_image.mp hx
    have hgE : g ∈ Γ.exists := hEk (Finset.mem_union_left _ hg)
    rcases h.hide_inv x (hgx ▸ h.hide g (Split.hide_sub hs k hk hg)) with hxH | hxY
    · rw [h.inj x (Finset.mem_union_left _ hxH) g hgE hgx.symm]
      exact Or.inl hg
    · rw [hcons]; exact Or.inr (Finset.mem_union_left _ hxY)
  · obtain ⟨g, hg, hgx⟩ := Finset.mem_image.mp hx
    have hgE : g ∈ Γ.exists := hEk (Finset.mem_union_right _ hg)
    rcases h.reveal_inv x (hgx ▸ h.reveal g (Split.reveal_sub hs k hk hg)) with hxR | hxY
    · rw [h.inj x (Finset.mem_union_right _ hxR) g hgE hgx.symm]
      exact Or.inl hg
    · rw [hcons]; exact Or.inr (Finset.mem_union_left _ hxY)
  · rw [hctx] at hl
    exact h.uncon x (hEk hx) hl
  · have := h.lifetimes x (hEk hx)
    simp only [ExtLftCtx.lifetimes, Finset.mem_union] at this ⊢
    rw [hctx, hcons]
    rcases this with hl | hl
    · exact Or.inl hl
    · exact Or.inr (Finset.mem_union_left _ hl)

/-- The image split. -/
theorem split (h : ExtMorph σ Γ Γ') {Γs : List ExtLftCtx} (hs : Γ.Split Γs) :
    Γ'.Split (Γs.map (splitImage σ Γ')) := by
  refine ⟨fun k => ?_, ?_, ?_, fun k j hkj => ?_, fun k => ?_⟩
  · simp only [Fin.getElem_fin, List.getElem_map, splitImage]
  · intro y hy
    obtain ⟨⟨k, hk⟩, -, hy⟩ := Finset.mem_biUnion.mp hy
    simp only [Fin.getElem_fin, List.getElem_map, splitImage] at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact h.hide x (Split.hide_sub hs k (by simpa only [List.length_map] using hk) hx)
  · intro y hy
    obtain ⟨⟨k, hk⟩, -, hy⟩ := Finset.mem_biUnion.mp hy
    simp only [Fin.getElem_fin, List.getElem_map, splitImage] at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact h.reveal x (Split.reveal_sub hs k (by simpa only [List.length_map] using hk) hx)
  · obtain ⟨k, hk⟩ := k
    obtain ⟨j, hj⟩ := j
    have hk' : k < Γs.length := by simpa only [List.length_map] using hk
    have hj' : j < Γs.length := by simpa only [List.length_map] using hj
    have hdisj := hs.2.2.2.1 ⟨k, hk'⟩ ⟨j, hj'⟩ (fun he => hkj (Fin.ext (Fin.mk.inj he)))
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    simp only [Fin.getElem_fin, List.getElem_map, splitImage, ExtLftCtx.exists,
      Finset.mem_inter, Finset.mem_union, Finset.mem_image] at hy
    have hmem : ∀ i (hi : i < Γs.length), (∃ a, a ∈ Γs[i].hide ∧ σ a = y) ∨
        (∃ a, a ∈ Γs[i].reveal ∧ σ a = y) → ∃ a ∈ Γs[i].exists, σ a = y := by
      intro i hi hyi
      rcases hyi with ⟨a, ha, hay⟩ | ⟨a, ha, hay⟩
      · exact ⟨a, Finset.mem_union_left _ ha, hay⟩
      · exact ⟨a, Finset.mem_union_right _ ha, hay⟩
    obtain ⟨a, ha, hay⟩ := hmem k hk' hy.1
    obtain ⟨b, hb, hby⟩ := hmem j hj' hy.2
    have hab := h.inj a (Split.exists_sub hs k hk' ha) b (Split.exists_sub hs j hj' hb)
      (hay.trans hby.symm)
    subst hab
    exact (Finset.eq_empty_iff_forall_notMem.mp hdisj) a (Finset.mem_inter.mpr ⟨ha, hb⟩)
  · simp only [Fin.getElem_fin, List.getElem_map, splitImage, ExtLftCtx.exists]

theorem live_of_extendNil {Ξ : LftCtx} {C : List LftOptConstraint} {x : Lifetime}
    (hx : LftLive (Ξ.extend [] C) x) : LftLive Ξ x := by
  rw [LftCtx.extend_eq_killSet] at hx
  rcases LftCtx.mem_extendPre_live.mp (Finset.mem_filter.mp hx).1 with hx | hx
  · exact hx
  · simp at hx

/-- **Adding constraints** whose shorter ends are not forbidden
    (ExtForgettable-Cons-Exists). -/
theorem extendC (h : ExtMorph σ Γ Γ') {C : List LftOptConstraint}
    (hC : ∀ c ∈ C, Γ.NotForbidden c.shorter) :
    ExtMorph σ (Γ.extendC C) (Γ'.extendC (C.map (LftMorph.optMap (Option.map σ)))) := by
  have hm : LftMorph (Option.map σ) (Γ.ctx.extend [] C)
      (Γ'.ctx.extend [] (C.map (LftMorph.optMap (Option.map σ)))) := h.ctx.extendNil C
  have hlive : ∀ x, LftLive (Γ'.ctx.extend [] (C.map (LftMorph.optMap (Option.map σ)))) (σ x) →
      LftLive (Γ.ctx.extend [] C) x := by
    intro x hx
    by_contra hn
    have hd := hm.dead x hn
    exact LftDead.some_iff.mp (by simpa only [Option.map_some] using hd) hx
  have hun : ∀ x ∈ Γ.exists, LftLive Γ.ctx x →
      (Γ'.ctx.extend [] (C.map (LftMorph.optMap (Option.map σ)))).Unconstrained (σ x) := by
    intro x hx hl
    refine (h.uncon x hx hl).extendNil fun c hc => ?_
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact h.ne_of_notForbidden (hC c₀ hc₀) hx
  have hEk : ∀ x, x ∈ (Γ.extendC C).exists → x ∈ Γ.exists ∧ LftLive (Γ.ctx.extend [] C) x := by
    intro x hx
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.exists, Finset.mem_union,
      Finset.mem_inter] at hx
    rcases hx with ⟨hx, hl⟩ | ⟨hx, hl⟩
    · exact ⟨Finset.mem_union_left _ hx, hl⟩
    · exact ⟨Finset.mem_union_right _ hx, hl⟩
  refine ⟨hm, h.consumed, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx y hy hxy => h.inj x (hEk x hx).1 y (hEk y hy).1 hxy,
    fun x hx _ => hun x (hEk x hx).1 (live_of_extendNil (hEk x hx).2), fun x hx => ?_⟩
  · simp only [ExtLftCtx.extendC, ExtLftCtx.extend, Finset.mem_inter] at hx ⊢
    rcases h.hide_inv x hx.1 with hx' | hx'
    · exact Or.inl ⟨hx', hlive x hx.2⟩
    · exact Or.inr hx'
  · simp only [ExtLftCtx.extendC, ExtLftCtx.extend, Finset.mem_inter] at hx ⊢
    rcases h.reveal_inv x hx.1 with hx' | hx'
    · exact Or.inl ⟨hx', hlive x hx.2⟩
    · exact Or.inr hx'
  · simp only [ExtLftCtx.extendC, ExtLftCtx.extend, Finset.mem_inter] at hx ⊢
    exact ⟨h.hide x hx.1,
      (hun x (Finset.mem_union_left _ hx.1) (live_of_extendNil hx.2)).1⟩
  · simp only [ExtLftCtx.extendC, ExtLftCtx.extend, Finset.mem_inter] at hx ⊢
    exact ⟨h.reveal x hx.1,
      (hun x (Finset.mem_union_right _ hx.1) (live_of_extendNil hx.2)).1⟩
  · simp only [ExtLftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (hEk x hx).2))

end ExtMorph

/-! ### The statements -/

/-- The extended collapse of an extended subtyping derivation. Proof-only. -/
def _root_.BorrowCheck.LLBCA.ExtSubtype.Collapses
    (μ : LLBCA.ExtMode) (D : DeclCtx) (Δ : TyVarCtx) (Γ : ExtLftCtx) (Α : LftSet)
    (m : SubtypeMode) (τ τ' : Value) : Prop :=
  ∀ ⦃σ : Lifetime → Lifetime⦄ ⦃Γ' : ExtLftCtx⦄, ExtMorph σ Γ Γ' →
    ∀ ⦃Α' : LftSet⦄, ExtMorph.AlphaRel σ Γ'.ctx Α Α' →
      LLBCA.ExtSubtype μ D Δ Γ' Α' m (τ.substLifetimes σ) (τ'.substLifetimes σ)

/-- The extended collapse of a variance-indexed derivation. Proof-only. -/
def _root_.BorrowCheck.LLBCA.ExtSubtypeV.Collapses
    (μ : LLBCA.ExtMode) (D : DeclCtx) (Δ : TyVarCtx) (Γ : ExtLftCtx) (m : SubtypeMode)
    (p : Variance) (τ τ' : Value) : Prop :=
  ∀ ⦃σ : Lifetime → Lifetime⦄ ⦃Γ' : ExtLftCtx⦄, ExtMorph σ Γ Γ' →
    LLBCA.ExtSubtypeV μ D Δ Γ' m p (τ.substLifetimes σ) (τ'.substLifetimes σ)

/-- The extended collapse of an extended forgettability derivation, whose borrow
    lifetime is not forbidden. Proof-only. -/
def _root_.BorrowCheck.LLBCA.ExtForgettable.Collapses
    (μ : LLBCA.ExtMode) (D : DeclCtx) (Δ : TyVarCtx) (Γ : ExtLftCtx)
    (α : Option Lifetime) (Α : LftSet) (inside : Bool) (τ : Value) : Prop :=
  Γ.NotForbidden α → ∀ ⦃σ : Lifetime → Lifetime⦄ ⦃Γ' : ExtLftCtx⦄, ExtMorph σ Γ Γ' →
    ∀ ⦃Α' : LftSet⦄, ExtMorph.AlphaRel σ Γ'.ctx Α Α' →
      LLBCA.ExtForgettable μ D Δ Γ' (α.map σ) Α' inside (τ.substLifetimes σ)

theorem ExtLftCtx.Split.forbidden_sub {Γ : ExtLftCtx} {Γs : List ExtLftCtx} (hs : Γ.Split Γs)
    (k : Nat) (hk : k < Γs.length) : Γs[k].forbidden ⊆ Γ.forbidden := by
  intro x hx
  have hcons : Γs[k].consumed = Γ.consumed ∪ (Γ.exists \ Γs[k].exists) := hs.2.2.2.2 ⟨k, hk⟩
  simp only [ExtLftCtx.forbidden, Finset.mem_union] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl (ExtMorph.Split.exists_sub hs k hk hx)
  · rw [hcons] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Or.inr hx
    · exact Or.inl (Finset.mem_sdiff.mp hx).1

theorem ExtLftCtx.NotForbidden.mono {Γ Γ₁ : ExtLftCtx} {α : Option Lifetime}
    (h : Γ.NotForbidden α) (hsub : Γ₁.forbidden ⊆ Γ.forbidden) : Γ₁.NotForbidden α :=
  fun a ha hm => h a ha (hsub hm)

theorem ExtLftCtx.seal_forbidden (Γ : ExtLftCtx) : Γ.seal.forbidden = Γ.forbidden := by
  simp [ExtLftCtx.seal, ExtLftCtx.forbidden, ExtLftCtx.exists]

/-! ### Cases of extended subtyping -/

section

open LLBCA.ExtSubtype

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode}
  {v₀ v₁ : Value}

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_refl
    {τ : Value} (h₀ : v₀ = τ) (h₁ : v₁ = τ) (hnf : Γ.NoForbidden τ) :
    Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' _
  subst h₀ h₁
  exact .refl rfl rfl (h.noForbidden hnf)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_literalValue
    {lit : Literal.Val} (h₀ : v₀ = .lit (.val lit))
    (h₁ : v₁ = lit.toType) : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' _ Α' _
  subst h₀ h₁
  simpa [Value.substLifetimes, Literal.Val.toType] using
    (literalValue (D := D) (Δ := Δ) (Γ := Γ') (Α := Α') (m := m) rfl rfl)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_transRule
    {v₂ : Value} (ih₀ : Collapses μ D Δ Γ.seal Α m v₀ v₁)
    (ih₁ : Collapses μ D Δ Γ.seal Α m v₁ v₂) : Collapses μ D Δ Γ Α m v₀ v₂ := by
  intro σ Γ' h Α' hΑ
  exact .transRule (ih₀ h.toSeal hΑ) (ih₁ h.toSeal hΑ)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_mutBorrow
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (h₀ : v₀ = .mutBorrow α τ_p τ_c) (h₁ : v₁ = .mutBorrow β τ'_p τ'_c)
    (hle : LftGe Γ.ctx α β) (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden β)
    (ihp : Collapses μ D Δ Γ.seal ∅ m τ'_p τ_p)
    (ihc : Collapses μ D Δ (μ.sealIfDead Γ α β) (LftSet.filterLe Γ.ctx α Α) m τ_c τ'_c) :
    Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  have hc := ihc (h.sealIfDead μ α β) (Α' := LftSet.filterLe Γ'.ctx (α.map σ) Α')
    (by rw [LLBCA.ExtMode.sealIfDead_ctx]; exact h.alphaRel_filterLe hΑ α)
  exact .mutBorrow rfl rfl (h.ctx.lftLe hle) ⟨h.notForbidden hnf.1, h.notForbidden hnf.2⟩
    (ihp h.toSeal (ExtMorph.alphaRel_empty _ _)) hc

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_shrBorrow
    {α β : Option Lifetime} {τ τ' : Value}
    (h₀ : v₀ = .shrBorrow α τ) (h₁ : v₁ = .shrBorrow β τ')
    (hle : LftGe Γ.ctx α β) (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden β)
    (ihs : Collapses μ D Δ Γ.seal ∅ m.share τ τ') : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' _
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .shrBorrow rfl rfl (h.ctx.lftLe hle) ⟨h.notForbidden hnf.1, h.notForbidden hnf.2⟩
    (ihs h.toSeal (ExtMorph.alphaRel_empty _ _))

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_mutLoan {α β : Option Lifetime} {τ τ' : Value}
    (h₀ : v₀ = .mutLoan α τ) (h₁ : v₁ = .mutLoan β τ')
    (hle : LftLe Γ.ctx α β) (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden β)
    (ih : Collapses μ D Δ Γ.seal Α m τ τ') : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .mutLoan rfl rfl (h.ctx.lftLe hle) ⟨h.notForbidden hnf.1, h.notForbidden hnf.2⟩
    (ih h.toSeal hΑ)

end

section

open LLBCA.ExtSubtype

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode}
  {v₀ v₁ : Value}

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_resBorrow
    {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value}
    (h₀ : v₀ = .resBorrow α τ_p β τ_f) (h₁ : v₁ = .resBorrow α' τ'_p β' τ'_f)
    (ha : LftLe Γ.ctx α α') (hb : LftGe Γ.ctx β β')
    (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden α' ∧ Γ.NotForbidden β ∧ Γ.NotForbidden β')
    (ihp : Collapses μ D Δ Γ.seal (LftSet.filterLe Γ.ctx β Α) m τ_p τ'_p)
    (ihf : Collapses μ D Δ Γ.seal ∅ m τ'_f τ_f) : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .resBorrow rfl rfl (h.ctx.lftLe ha) (h.ctx.lftLe hb)
    ⟨h.notForbidden hnf.1, h.notForbidden hnf.2.1, h.notForbidden hnf.2.2.1,
      h.notForbidden hnf.2.2.2⟩
    (ihp h.toSeal (h.alphaRel_filterLe hΑ β)) (ihf h.toSeal (ExtMorph.alphaRel_empty _ _))

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_resBorrowActivate
    {α β : Option Lifetime} {τ_p τ_f : Value}
    (h₀ : v₀ = .resBorrow α τ_p β τ_f) (h₁ : v₁ = .mutBorrow β τ_f τ_p) (hne : m ≠ .fnptr)
    (hd : LftDead Γ.ctx α) (hnf : Γ.NotForbidden β) : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' _
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .resBorrowActivate rfl rfl hne (h.ctx.lftDead hd) (h.notForbidden hnf)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_resBorrowRight
    {α β : Option Lifetime} {τ_p τ_f : Value}
    (h₀ : v₀ = .mutBorrow β τ_f τ_p) (h₁ : v₁ = .resBorrow α τ_p β τ_f)
    (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden β) : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' _
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .resBorrowRight rfl rfl ⟨h.notForbidden hnf.1, h.notForbidden hnf.2⟩

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_resLoan {α α' β β' : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
    (h₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (h₁ : v₁ = .resLoan α' τ'_p τ'_c β' τ'_f)
    (ha : LftGe Γ.ctx α α') (hb : LftLe Γ.ctx β β')
    (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden α' ∧ Γ.NotForbidden β ∧ Γ.NotForbidden β')
    (ihp : Collapses μ D Δ Γ.seal ∅ m τ'_p τ_p)
    (ihc : Collapses μ D Δ (μ.sealIfDead Γ α α') (LftSet.filterLe Γ.ctx α Α) m τ_c τ'_c)
    (ihf : Collapses μ D Δ Γ.seal Α m τ_f τ'_f) : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  have hc := ihc (h.sealIfDead μ α α') (Α' := LftSet.filterLe Γ'.ctx (α.map σ) Α')
    (by rw [LLBCA.ExtMode.sealIfDead_ctx]; exact h.alphaRel_filterLe hΑ α)
  exact .resLoan rfl rfl (h.ctx.lftLe ha) (h.ctx.lftLe hb)
    ⟨h.notForbidden hnf.1, h.notForbidden hnf.2.1, h.notForbidden hnf.2.2.1,
      h.notForbidden hnf.2.2.2⟩
    (ihp h.toSeal (ExtMorph.alphaRel_empty _ _)) hc (ihf h.toSeal hΑ)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_resLoanActivate
    {α β β' : Option Lifetime} {τ_p τ_c τ_f τ'_f : Value}
    (h₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (h₁ : v₁ = .mutLoan β' τ'_f) (hne : m ≠ .fnptr)
    (hd : LftDead Γ.ctx α) (hle : LftLe Γ.ctx β β')
    (hnf : Γ.NotForbidden β ∧ Γ.NotForbidden β') (hcf : Compat D τ_c τ_f)
    (ihfg : LLBCA.ExtForgettable.Collapses μ D Δ Γ none ∅ false (.mutBorrow α τ_p τ_c))
    (ihf : Collapses μ D Δ Γ.seal Α m τ_f τ'_f) : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  have hfg := ihfg (fun _ ha => by cases ha) h (ExtMorph.alphaRel_empty _ (∅ : LftSet))
  simp only [Value.substLifetimes, LftVar.map_rename_bind, Option.map_none] at hfg ⊢
  exact .resLoanActivate rfl rfl hne (h.ctx.lftDead hd) (h.ctx.lftLe hle)
    ⟨h.notForbidden hnf.1, h.notForbidden hnf.2⟩ (Compat.substLifetimes σ hcf) hfg
    (ihf h.toSeal hΑ)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_resLoanDeadRight
    {α β : Option Lifetime} {τ_p τ_c τ_f : Value}
    (h₀ : v₀ = .mutLoan β τ_f) (h₁ : v₁ = .resLoan α τ_p τ_c β τ_f) (hne : m ≠ .fnptr)
    (hd : LftDead Γ.ctx α) (hnf : Γ.NotForbidden β) (hnp : Γ.NoForbidden τ_p)
    (hnc : Γ.NoForbidden τ_c) (hpc : Compat D τ_p τ_c) (hcf : Compat D τ_c τ_f) :
    Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' _
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .resLoanDeadRight rfl rfl hne (h.ctx.lftDead hd) (h.notForbidden hnf)
    (h.noForbidden hnp) (h.noForbidden hnc) (Compat.substLifetimes σ hpc)
    (Compat.substLifetimes σ hcf)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_shrLoan {α β : Option Lifetime} {τ τ' : Value}
    (h₀ : v₀ = .shrLoan α τ) (h₁ : v₁ = .shrLoan β τ')
    (hle : LftLe Γ.ctx α β) (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden β)
    (ih : Collapses μ D Δ Γ.seal (insert β Α) m τ τ') : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .shrLoan rfl rfl (h.ctx.lftLe hle) ⟨h.notForbidden hnf.1, h.notForbidden hnf.2⟩
    (ih h.toSeal (ExtMorph.alphaRel_insert hΑ β))

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_shrLoanSubsumed
    {α β : Option Lifetime} {τ τ' : Value}
    (h₀ : v₀ = .shrLoan α τ) (h₁ : v₁ = τ') (hne : m ≠ .fnptr) (hβ : β ∈ Α)
    (hle : LftLe Γ.ctx α β) (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden β)
    (ih : Collapses μ D Δ Γ.seal Α m τ τ') : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  rcases hΑ β hβ with hd | hm
  · exact .shrLoanDeadLeft rfl rfl hne (LftDead.leDead hd (h.ctx.lftLe hle)) (ih h.toSeal hΑ)
  · exact .shrLoanSubsumed rfl rfl hne hm (h.ctx.lftLe hle)
      ⟨h.notForbidden hnf.1, h.notForbidden hnf.2⟩ (ih h.toSeal hΑ)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_box
    {τ τ' : Value} (h₀ : v₀ = .box τ) (h₁ : v₁ = .box τ')
    (ih : Collapses μ D Δ Γ Α m τ τ') : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes]
  exact .box rfl rfl (ih h hΑ)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_bot
    {τ τ_b : Value} (h₀ : v₀ = τ) (h₁ : v₁ = .bot τ_b)
    (ihf : LLBCA.ExtForgettable.Collapses μ D Δ Γ none Α false τ) (hc : Compat D τ_b τ)
    (hbot : m = .fnptr → ∃ τ'', τ = .bot τ'') : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes]
  refine .bot rfl rfl (ihf (fun _ ha => by cases ha) h hΑ) (Compat.substLifetimes σ hc)
    fun hm => ?_
  obtain ⟨τ'', rfl⟩ := hbot hm
  exact ⟨τ''.substLifetimes σ, by simp only [Value.substLifetimes]⟩

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_mutLoanDeadLeft
    {α : Option Lifetime} {τ τ' : Value}
    (h₀ : v₀ = .mutLoan α τ) (h₁ : v₁ = τ') (hne : m ≠ .fnptr) (hd : LftDead Γ.ctx α)
    (ih : Collapses μ D Δ Γ Α m τ τ') : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .mutLoanDeadLeft rfl rfl hne (h.ctx.lftDead hd) (ih h hΑ)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_shrLoanDeadLeft
    {α : Option Lifetime} {τ τ' : Value}
    (h₀ : v₀ = .shrLoan α τ) (h₁ : v₁ = τ') (hne : m ≠ .fnptr) (hd : LftDead Γ.ctx α)
    (ih : Collapses μ D Δ Γ.seal Α m τ τ') : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .shrLoanDeadLeft rfl rfl hne (h.ctx.lftDead hd) (ih h.toSeal hΑ)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_mutLoanRight
    {α : Option Lifetime} {τ τ' : Value}
    (h₀ : v₀ = τ) (h₁ : v₁ = .mutLoan α τ') (hne : m ≠ .fnptr) (hnf : Γ.NotForbidden α)
    (ih : Collapses μ D Δ (Γ.seal.kill α) Α m τ τ')
    (ihf : LLBCA.ExtForgettable.Collapses μ D Δ Γ none Α true τ) : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .mutLoanRight rfl rfl hne (h.notForbidden hnf)
    (ih (h.sealKill α) (ExtMorph.alphaRel_ctxLe hΑ (Ctx.Le.kill_self _ _)))
    (ihf (fun _ ha => by cases ha) h hΑ)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_mutLoanSame
    {α : Option Lifetime} {τ τ' : Value}
    (h₀ : v₀ = τ) (h₁ : v₁ = .mutLoan α τ') (hnf : Γ.NotForbidden α)
    (ih : Collapses μ D Δ Γ.seal Α m τ τ') : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .mutLoanSame rfl rfl (h.notForbidden hnf) (ih h.toSeal hΑ)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_shrLoanRight
    {α : Option Lifetime} {τ τ' : Value}
    (h₀ : v₀ = τ) (h₁ : v₁ = .shrLoan α τ') (hnf : Γ.NotForbidden α)
    (ih : Collapses μ D Δ Γ.seal (insert α Α) m τ τ') : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .shrLoanRight rfl rfl (h.notForbidden hnf) (ih h.toSeal (ExtMorph.alphaRel_insert hΑ α))

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_symbolicElim
    {s : SymbolId} {τ_lit : Literal.Ty}
    (h₀ : v₀ = .symbolic s τ_lit) (h₁ : v₁ = .lit τ_lit) (hne : m ≠ .fnptr) :
    Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' _ Α' _
  subst h₀ h₁
  simp only [Value.substLifetimes]
  exact .symbolicElim rfl rfl hne

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_symbolicSubtype
    {s : SymbolId} {τ_lit τ'_lit : Literal.Ty}
    (h₀ : v₀ = .symbolic s τ_lit) (h₁ : v₁ = .symbolic s τ'_lit) (hne : m ≠ .fnptr)
    (ih : Collapses μ D Δ Γ Α m (.lit τ_lit) (.lit τ'_lit)) : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  have ih := ih h hΑ
  simp only [Value.substLifetimes] at ih ⊢
  exact .symbolicSubtype rfl rfl hne ih

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_ifThenElse
    {τ₀ τ₁ τ'₀ τ'₁ : Value} {s : SymbolId}
    (h₀ : v₀ = .ifThenElse s τ₀ τ₁) (h₁ : v₁ = .ifThenElse s τ'₀ τ'₁)
    (ih₀ : Collapses μ D Δ Γ Α m τ₀ τ'₀) (ih₁ : Collapses μ D Δ Γ Α m τ₁ τ'₁) :
    Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes]
  exact .ifThenElse rfl rfl (ih₀ h hΑ) (ih₁ h hΑ)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_sharedShrLoanLeft
    {α : Option Lifetime} {τ τ' : Value} (hm : m = .shared)
    (h₀ : v₀ = .shrLoan α τ) (h₁ : v₁ = τ') (ih : Collapses μ D Δ Γ.seal Α .shared τ τ') :
    Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .sharedShrLoanLeft hm rfl rfl (ih h.toSeal hΑ)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_sharedBot
    {τ τ_p : Value} (hm : m = .shared) (h₀ : v₀ = τ)
    (h₁ : v₁ = .bot τ_p) (hc : Compat D τ τ_p) : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' _ Α' _
  subst h₀ h₁
  simp only [Value.substLifetimes]
  exact .sharedBot hm rfl rfl (Compat.substLifetimes σ hc)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_sharedMutLoanRight
    {α : Option Lifetime} {τ τ' : Value} (hm : m = .shared)
    (h₀ : v₀ = τ) (h₁ : v₁ = .mutLoan α τ') (hnf : Γ.NotForbidden α)
    (ih : Collapses μ D Δ (Γ.seal.kill α) Α .shared τ τ') : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .sharedMutLoanRight hm rfl rfl (h.notForbidden hnf)
    (ih (h.sealKill α) (ExtMorph.alphaRel_ctxLe hΑ (Ctx.Le.kill_self _ _)))

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_sharedResLoan {α α' β β' : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value} (hm : m = .shared)
    (h₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (h₁ : v₁ = .resLoan α' τ'_p τ'_c β' τ'_f)
    (ha : LftGe Γ.ctx α α') (hb : LftLe Γ.ctx β β')
    (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden α' ∧ Γ.NotForbidden β ∧ Γ.NotForbidden β')
    (hpc : Compat D τ_p τ'_p)
    (ihc : Collapses μ D Δ (μ.sealIfDead Γ α α') (LftSet.filterLe Γ.ctx α Α) .shared τ_c τ'_c)
    (ihf : Collapses μ D Δ Γ.seal Α .shared τ_f τ'_f) : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  have hc := ihc (h.sealIfDead μ α α') (Α' := LftSet.filterLe Γ'.ctx (α.map σ) Α')
    (by rw [LLBCA.ExtMode.sealIfDead_ctx]; exact h.alphaRel_filterLe hΑ α)
  exact .sharedResLoan hm rfl rfl (h.ctx.lftLe ha) (h.ctx.lftLe hb)
    ⟨h.notForbidden hnf.1, h.notForbidden hnf.2.1, h.notForbidden hnf.2.2.1,
      h.notForbidden hnf.2.2.2⟩ (Compat.substLifetimes σ hpc) hc (ihf h.toSeal hΑ)

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_sharedResLoanActivate
    {α β : Option Lifetime} {τ_p τ_c τ_f : Value}
    (hm : m = .shared) (h₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (h₁ : v₁ = .mutLoan β τ_f)
    (hd : LftDead Γ.ctx α) (hnf : Γ.NotForbidden β) (hpc : Compat D τ_p τ_c)
    (hcf : Compat D τ_c τ_f) : Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' _
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .sharedResLoanActivate hm rfl rfl (h.ctx.lftDead hd) (h.notForbidden hnf)
    (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hcf)

end

section

open LLBCA.ExtSubtype

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode}
  {v₀ v₁ : Value}

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_tuple
    {τs τs' : List Value} {Γs : List ExtLftCtx}
    (h₀ : v₀ = .tuple τs) (h₁ : v₁ = .tuple τs') (hlen : τs.length = τs'.length)
    (hs : Γ.Split Γs) (hlenΓ : Γs.length = τs.length)
    (ih : ∀ i (hi : i < τs.length), Collapses μ D Δ Γs[i] Α m τs[i] τs'[i]) :
    Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes]
  refine .tuple rfl rfl (by simpa using hlen) (h.split hs) (by simpa using hlenΓ)
    fun i hi => ?_
  have hi' : i < τs.length := by simpa using hi
  have hcomp := ih i hi' (h.split_child hs i (by omega)) (Α' := Α') hΑ
  simpa only [List.getElem_map] using hcomp

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_adt
    {T : String} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value}
    (h₀ : v₀ = .adt T (αs.map LftVar.ofOpt) τs) (h₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs')
    (hd : D.HasTypeDecl T T_d) (hlenα : αs.length = αs'.length)
    (hlenτ : τs.length = τs'.length)
    (hlft : ∀ i (hi : i < αs.length), LftComp Γ.ctx (T_d.lftVariance i) αs[i] αs'[i])
    (hnfα : ∀ i (hi : i < αs.length), Γ.NotForbidden αs[i] ∧ Γ.NotForbidden αs'[i])
    (hnfτ : ∀ j (hj : j < τs.length), Γ.NoForbidden τs[j] ∧ Γ.NoForbidden τs'[j])
    (ih : ∀ j (hj : j < τs.length), LLBCA.ExtSubtypeV.Collapses μ D Δ Γ.seal (T_d.adtMode j m)
      (T_d.tyVarVariance j) τs[j] τs'[j]) :
    Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' _
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
  refine .adt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
    (fun i hi => ?_) (fun j hj => ?_) (fun j hj => ?_)
  · have hi' : i < αs.length := by simpa using hi
    simpa only [List.getElem_map] using h.ctx.lftComp (hlft i hi')
  · have hi' : i < αs.length := by simpa using hi
    simp only [List.getElem_map]
    exact ⟨h.notForbidden (hnfα i hi').1, h.notForbidden (hnfα i hi').2⟩
  · have hj' : j < τs.length := by simpa using hj
    simp only [List.getElem_map]
    exact ⟨h.noForbidden (hnfτ j hj').1, h.noForbidden (hnfτ j hj').2⟩
  · have hj' : j < τs.length := by simpa using hj
    simpa only [List.getElem_map] using ih j hj' h.toSeal

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_cons
    {T : String} {n : Nat} {τs τs' υs υs' : List Value}
    {Γs : List ExtLftCtx}
    (h₀ : v₀ = .cons T n τs υs) (h₁ : v₁ = .cons T n τs' υs')
    (hlenτ : τs.length = τs'.length) (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlenυ : υs.length = υs'.length) (hs : Γ.Split Γs) (hlenΓ : Γs.length = υs.length)
    (ih : ∀ k (hk : k < υs.length), Collapses μ D Δ Γs[k] Α m υs[k] υs'[k]) :
    Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes]
  refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
    (h.split hs) (by simpa using hlenΓ) fun k hk => ?_
  · have hj' : j < τs.length := by simpa using hj
    simpa only [List.getElem_map] using Compat.substLifetimes σ (hc j hj')
  · have hk' : k < υs.length := by simpa using hk
    have hfield := ih k hk' (h.split_child hs k (by omega)) (Α' := Α') hΑ
    simpa only [List.getElem_map] using hfield

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_consAdt {T : String} {T_d : TypeDecl} {n : Nat}
    {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value} {γs : List Lifetime}
    {Γs : List ExtLftCtx}
    (h₀ : v₀ = .cons T n τs υs) (h₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs')
    (hd : D.HasTypeDecl T T_d) (hlenα : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length) (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hn : n < T_d.constructors.length) (hlenγ : γs.length = (T_d.ctorExists n).length)
    (hγ : γs.toFinset ⊆ Γ.hide) (hnd : γs.Nodup)
    (hnfα : ∀ i (hi : i < αs'.length), Γ.NotForbidden αs'[i])
    (hnfτ : ∀ j (hj : j < τs'.length), Γ.NoForbidden τs'[j])
    (hτf : T_d.fieldTypes n αs' τs' (γs.map some) = τf)
    (hlenυ : υs.length = (T_d.ctor n).fields.length)
    (hs : (Γ.withHide (Γ.hide \ γs.toFinset)).Split Γs) (hlenΓ : Γs.length = υs.length)
    (ih : ∀ k (hk : k < υs.length) (hk' : k < τf.length),
      Collapses μ D Δ Γs[k] Α m υs[k] τf[k]) :
    Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
  have hW := h.withHide hγ
  have hτf' : T_d.fieldTypes n (αs'.map (Option.map σ)) (τs'.map (Value.substLifetimes σ))
      ((γs.map σ).map some) = τf.map (Value.substLifetimes σ) := by
    have := TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf
    simpa only [List.map_map, Function.comp_def, Option.map_some] using this
  have hγE : ∀ x ∈ γs, x ∈ Γ.exists := fun x hx =>
    Finset.mem_union_left _ (hγ (List.mem_toFinset.mpr hx))
  refine .consAdt (γs := γs.map σ) rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
    (fun j hj => ?_) hn (by simpa using hlenγ) (fun y hy => ?_)
    (List.Nodup.map_on (fun x hx y hy hxy => h.inj x (hγE x hx) y (hγE y hy) hxy) hnd)
    (fun i hi => ?_) (fun j hj => ?_) hτf' (by simpa using hlenυ) (hW.split hs)
    (by simpa using hlenΓ) fun k hk hk' => ?_
  · have hj' : j < τs.length := by simpa using hj
    simpa only [List.getElem_map] using Compat.substLifetimes σ (hc j hj')
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact h.hide x (hγ (List.mem_toFinset.mpr hx))
  · have hi' : i < αs'.length := by simpa using hi
    simp only [List.getElem_map]
    exact h.notForbidden (hnfα i hi')
  · have hj' : j < τs'.length := by simpa using hj
    simp only [List.getElem_map]
    exact h.noForbidden (hnfτ j hj')
  · have hk₀ : k < υs.length := by simpa using hk
    have hk₁ : k < τf.length := by simpa using hk'
    have hfield := ih k hk₀ hk₁ (hW.split_child hs k (by omega)) (Α' := Α') hΑ
    simpa only [List.getElem_map] using hfield

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_adtStruct {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs τs' υs τf : List Value} {γs : List Lifetime}
    {Γs : List ExtLftCtx}
    (h₀ : v₀ = .adt T (αs.map LftVar.ofOpt) τs) (h₁ : v₁ = .cons T 0 τs' υs)
    (hd : D.HasTypeDecl T T_d) (hlenα : αs.length = T_d.lifetimes.length)
    (hone : T_d.constructors.length = 1)
    (hlenτ : τs.length = τs'.length) (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlenγ : γs.length = (T_d.ctorExists 0).length)
    (hγ : γs.toFinset ⊆ Γ.reveal) (hnd : γs.Nodup)
    (hnfα : ∀ i (hi : i < αs.length), Γ.NotForbidden αs[i])
    (hnfτ : ∀ j (hj : j < τs.length), Γ.NoForbidden τs[j])
    (hτf : T_d.fieldTypes 0 αs τs (γs.map some) = τf)
    (hlenυ : υs.length = (T_d.ctor 0).fields.length)
    (hs : (Γ.withReveal (Γ.reveal \ γs.toFinset)).Split Γs) (hlenΓ : Γs.length = υs.length)
    (ih : ∀ k (hk : k < υs.length) (hk' : k < τf.length),
      Collapses μ D Δ Γs[k] Α m τf[k] υs[k]) :
    Collapses μ D Δ Γ Α m v₀ v₁ := by
  intro σ Γ' h Α' hΑ
  subst h₀ h₁
  simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
  have hW := h.withReveal hγ
  have hτf' : T_d.fieldTypes 0 (αs.map (Option.map σ)) (τs.map (Value.substLifetimes σ))
      ((γs.map σ).map some) = τf.map (Value.substLifetimes σ) := by
    have := TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf
    simpa only [List.map_map, Function.comp_def, Option.map_some] using this
  have hγE : ∀ x ∈ γs, x ∈ Γ.exists := fun x hx =>
    Finset.mem_union_right _ (hγ (List.mem_toFinset.mpr hx))
  refine .adtStruct (γs := γs.map σ) rfl rfl hd (by simpa using hlenα) hone
    (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenγ) (fun y hy => ?_)
    (List.Nodup.map_on (fun x hx y hy hxy => h.inj x (hγE x hx) y (hγE y hy) hxy) hnd)
    (fun i hi => ?_) (fun j hj => ?_) hτf' (by simpa using hlenυ) (hW.split hs)
    (by simpa using hlenΓ) fun k hk hk' => ?_
  · have hj' : j < τs.length := by simpa using hj
    simpa only [List.getElem_map] using Compat.substLifetimes σ (hc j hj')
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact h.reveal x (hγ (List.mem_toFinset.mpr hx))
  · have hi' : i < αs.length := by simpa using hi
    simp only [List.getElem_map]
    exact h.notForbidden (hnfα i hi')
  · have hj' : j < τs.length := by simpa using hj
    simp only [List.getElem_map]
    exact h.noForbidden (hnfτ j hj')
  · have hk₀ : k < υs.length := by simpa using hk
    have hk₁ : k < τf.length := by simpa using hk'
    have hfield := ih k hk₀ hk₁ (hW.split_child hs k (by omega)) (Α' := Α') hΑ
    simpa only [List.getElem_map] using hfield

end

section

open LLBCA.ExtSubtypeV

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {m : SubtypeMode} {τ τ' : Value}

theorem _root_.BorrowCheck.LLBCA.ExtSubtypeV.collapse_covariant
    (ih : LLBCA.ExtSubtype.Collapses μ D Δ Γ ∅ m τ τ') :
    Collapses μ D Δ Γ m .covariant τ τ' :=
  fun _ _ h => .covariant (ih h (ExtMorph.alphaRel_empty _ _))

theorem _root_.BorrowCheck.LLBCA.ExtSubtypeV.collapse_contravariant
    (ih : LLBCA.ExtSubtype.Collapses μ D Δ Γ ∅ m τ' τ) :
    Collapses μ D Δ Γ m .contravariant τ τ' :=
  fun _ _ h => .contravariant (ih h (ExtMorph.alphaRel_empty _ _))

theorem _root_.BorrowCheck.LLBCA.ExtSubtypeV.collapse_invariant
    (ih : LLBCA.ExtSubtype.Collapses μ D Δ Γ ∅ m τ τ')
    (ih' : LLBCA.ExtSubtype.Collapses μ D Δ Γ ∅ m τ' τ) : Collapses μ D Δ Γ m .invariant τ τ' :=
  fun _ _ h => .invariant (ih h (ExtMorph.alphaRel_empty _ _)) (ih' h (ExtMorph.alphaRel_empty _ _))

end

section

open LLBCA.ExtForgettable

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet}
  {inside : Bool} {v : Value}

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_subtype
    {Γ₁ Γ₂ : ExtLftCtx} {τ' : Value} (hs : Γ.Split [Γ₁, Γ₂])
    (ihs : LLBCA.ExtSubtype.Collapses μ D Δ Γ₁ Α .regular v τ')
    (ihf : Collapses μ D Δ Γ₂ α Α inside τ') : Collapses μ D Δ Γ α Α inside v := by
  intro hα σ Γ' h Α' hΑ
  have h₁ := h.split_child hs 0 (by simp)
  have h₂ := h.split_child hs 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h₁ h₂
  have hf₂ : (Γ₂).forbidden ⊆ Γ.forbidden := by
    simpa using ExtLftCtx.Split.forbidden_sub hs 1 (by simp)
  exact .subtype (h.split hs) (ihs h₁ hΑ) (ihf (hα.mono hf₂) h₂ hΑ)

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_var
    {a : String} (hv : v = .var a) (hc : TyVarForget Δ a) :
    Collapses μ D Δ Γ α Α inside v := by
  intro _ σ Γ' _ Α' _
  subst hv
  simp only [Value.substLifetimes]
  exact .var rfl hc

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_box
    {τ : Value} (hv : v = .box τ) (ih : Collapses μ D Δ Γ α Α true τ) :
    Collapses μ D Δ Γ α Α inside v := by
  intro hα σ Γ' h Α' hΑ
  subst hv
  simp only [Value.substLifetimes]
  exact .box rfl (ih hα h hΑ)

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_lit
    {τ_lit : Literal.Ty} (hv : v = .lit τ_lit) :
    Collapses μ D Δ Γ α Α inside v := by
  intro _ σ Γ' _ Α' _
  subst hv
  simp only [Value.substLifetimes]
  exact .lit rfl

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_shrBorrow
    {β : Option Lifetime} {τ : Value} (hv : v = .shrBorrow β τ)
    (hnf : Γ.NoForbidden (.shrBorrow β τ)) : Collapses μ D Δ Γ α Α inside v := by
  intro _ σ Γ' h Α' _
  subst hv
  have hn := h.noForbidden hnf
  simp only [Value.substLifetimes, LftVar.map_rename_bind] at hn ⊢
  exact .shrBorrow rfl hn

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_bot
    {τ : Value} (hv : v = .bot τ) : Collapses μ D Δ Γ α Α inside v := by
  intro _ σ Γ' _ Α' _
  subst hv
  simp only [Value.substLifetimes]
  exact .bot rfl

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_fnPtr
    {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (hv : v = .fnPtr n C τs τ) (hnf : Γ.NoForbidden (.fnPtr n C τs τ)) :
    Collapses μ D Δ Γ α Α inside v := by
  intro _ σ Γ' h Α' _
  subst hv
  have hn := h.noForbidden hnf
  simp only [Value.substLifetimes] at hn ⊢
  exact .fnPtr rfl hn

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_tuple
    {τs : List Value} {Γs : List ExtLftCtx} (hv : v = .tuple τs)
    (hs : Γ.Split Γs) (hlenΓ : Γs.length = τs.length)
    (ih : ∀ i (hi : i < τs.length), Collapses μ D Δ Γs[i] α Α inside τs[i]) :
    Collapses μ D Δ Γ α Α inside v := by
  intro hα σ Γ' h Α' hΑ
  subst hv
  simp only [Value.substLifetimes]
  refine .tuple rfl (h.split hs) (by simpa using hlenΓ) fun i hi => ?_
  have hi' : i < τs.length := by simpa using hi
  have hcomp := ih i hi' (hα.mono (ExtLftCtx.Split.forbidden_sub hs i (by omega)))
    (h.split_child hs i (by omega)) (Α' := Α') hΑ
  simpa only [List.getElem_map] using hcomp

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_mutLoan
    {β : Option Lifetime} {τ : Value} (hv : v = .mutLoan β τ)
    (hnf : Γ.NotForbidden β) (ih : Collapses μ D Δ Γ.seal α Α inside τ)
    (hside : inside = true ∨ LftDead Γ.ctx β) : Collapses μ D Δ Γ α Α inside v := by
  intro hα σ Γ' h Α' hΑ
  subst hv
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  exact .mutLoan rfl (h.notForbidden hnf)
    (ih (hα.mono (ExtLftCtx.seal_forbidden Γ).subset) h.toSeal hΑ)
    (hside.imp_right h.ctx.lftDead)

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_shrLoan
    {β : Option Lifetime} {τ : Value} (hv : v = .shrLoan β τ)
    (hnf : Γ.NotForbidden β) (ih : Collapses μ D Δ Γ.seal α (insert β Α) inside τ)
    (hside : inside = true ∨ LftDead Γ.ctx β ∨
      ∃ γ ∈ Α, Γ.NotForbidden γ ∧ LftLe Γ.ctx β γ) : Collapses μ D Δ Γ α Α inside v := by
  intro hα σ Γ' h Α' hΑ
  subst hv
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  refine .shrLoan rfl (h.notForbidden hnf)
    (ih (hα.mono (ExtLftCtx.seal_forbidden Γ).subset) h.toSeal
      (ExtMorph.alphaRel_insert hΑ β)) ?_
  rcases hside with hin | hd | ⟨γ, hγ, hnγ, hle⟩
  · exact Or.inl hin
  · exact Or.inr (Or.inl (h.ctx.lftDead hd))
  · rcases hΑ γ hγ with hdγ | hmγ
    · exact Or.inr (Or.inl (LftDead.leDead hdγ (h.ctx.lftLe hle)))
    · exact Or.inr (Or.inr ⟨γ.map σ, hmγ, h.notForbidden hnγ, h.ctx.lftLe hle⟩)

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_mutBorrow
    {β : Option Lifetime} {τ_p τ_c : Value}
    (hv : v = .mutBorrow β τ_p τ_c) (hnf : Γ.NotForbidden β) (hnp : Γ.NoForbidden τ_p)
    (ihs : LLBCA.ExtSubtype.Collapses μ D Δ (μ.sealIfDead ⟨(Γ.kill β).ctx, (Γ.kill β).hide, ∅,
      Γ.consumed ∪ Γ.reveal⟩ β β) ∅ .regular τ_c τ_p)
    (ihf : Collapses μ D Δ (μ.sealIfDead Γ β β) β (LftSet.filterLe Γ.ctx β Α) true τ_c) :
    Collapses μ D Δ Γ α Α inside v := by
  intro _ σ Γ' h Α' hΑ
  subst hv
  simp only [Value.substLifetimes, LftVar.map_rename_bind]
  have hnf' : (μ.sealIfDead Γ β β).NotForbidden β :=
    hnf.mono fun x hx => by rwa [LLBCA.ExtMode.sealIfDead_forbidden] at hx
  have hf := ihf hnf' (h.sealIfDead μ β β) (Α' := LftSet.filterLe Γ'.ctx (β.map σ) Α')
    (by rw [LLBCA.ExtMode.sealIfDead_ctx]; exact h.alphaRel_filterLe hΑ β)
  exact .mutBorrow rfl (h.notForbidden hnf) (h.noForbidden hnp)
    (ihs ((h.forgetKill hnf).sealIfDead μ β β) (ExtMorph.alphaRel_empty _ _)) hf

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_resBorrow
    {α' β : Option Lifetime} {τ_p τ_f : Value}
    (hv : v = .resBorrow α' τ_p β τ_f)
    (ih : Collapses μ D Δ Γ α Α inside (.mutBorrow β τ_f τ_p)) :
    Collapses μ D Δ Γ α Α inside v := by
  intro hα σ Γ' h Α' hΑ
  subst hv
  have ih := ih hα h hΑ
  simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
  exact .resBorrow rfl ih

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_resLoan
    {α' β : Option Lifetime} {τ_p τ_c τ_f : Value}
    (hv : v = .resLoan α' τ_p τ_c β τ_f)
    (ihb : Collapses μ D Δ Γ α Α inside (.mutBorrow α' τ_p τ_c))
    (ihl : Collapses μ D Δ Γ α Α inside (.mutLoan β τ_f)) :
    Collapses μ D Δ Γ α Α inside v := by
  intro hα σ Γ' h Α' hΑ
  subst hv
  have ihb := ihb hα h hΑ
  have ihl := ihl hα h hΑ
  simp only [Value.substLifetimes, LftVar.map_rename_bind] at ihb ihl ⊢
  exact .resLoan rfl ihb ihl

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_adt
    {T : String} {T_d : TypeDecl} {αs' : List (Option Lifetime)}
    {τs : List Value} (hv : v = .adt T (αs'.map LftVar.ofOpt) τs)
    (hd : D.HasTypeDecl T T_d) (hlenα : T_d.lifetimes.length = αs'.length)
    (hlenτ : T_d.typeVars.length = τs.length)
    (hnfα : ∀ i (hi : i < αs'.length), Γ.NotForbidden αs'[i])
    (hnfτ : ∀ j (hj : j < τs.length), Γ.NoForbidden τs[j])
    (hlft : AdtLftForgettable D Γ.ctx T αs')
    (ih : ∀ j (hj : j < τs.length), T_d.forget[j]? = some true →
      Collapses μ D Δ Γ.seal none ∅ false τs[j]) :
    Collapses μ D Δ Γ α Α inside v := by
  intro _ σ Γ' h Α' _
  subst hv
  simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
  refine .adt rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
    (fun j hj => ?_) (h.ctx.adtLftForgettable hlft) (fun j hj hf => ?_)
  · have hi' : i < αs'.length := by simpa using hi
    simp only [List.getElem_map]
    exact h.notForbidden (hnfα i hi')
  · have hj' : j < τs.length := by simpa using hj
    simp only [List.getElem_map]
    exact h.noForbidden (hnfτ j hj')
  · have hj' : j < τs.length := by simpa using hj
    simpa only [List.getElem_map, Option.map_none] using
      ih j hj' hf (fun _ ha => by cases ha) h.toSeal (ExtMorph.alphaRel_empty _ _)

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_cons
    {T : String} {T_d : TypeDecl} {n : Nat} {τs υs : List Value}
    {Γs : List ExtLftCtx} (hv : v = .cons T n τs υs) (hd : D.HasTypeDecl T T_d)
    (hlenτ : T_d.typeVars.length = τs.length) (hn : n < T_d.constructors.length)
    (hlenυ : υs.length = (T_d.ctor n).fields.length) (hs : Γ.Split Γs)
    (hlenΓ : Γs.length = υs.length)
    (ih : ∀ k (hk : k < υs.length), Collapses μ D Δ Γs[k] α Α inside υs[k]) :
    Collapses μ D Δ Γ α Α inside v := by
  intro hα σ Γ' h Α' hΑ
  subst hv
  simp only [Value.substLifetimes]
  refine .cons rfl hd (by simpa using hlenτ) hn (by simpa using hlenυ) (h.split hs)
    (by simpa using hlenΓ) fun k hk => ?_
  have hk' : k < υs.length := by simpa using hk
  have hfield := ih k hk' (hα.mono (ExtLftCtx.Split.forbidden_sub hs k (by omega)))
    (h.split_child hs k (by omega)) (Α' := Α') hΑ
  simpa only [List.getElem_map] using hfield

theorem LftOptConstraint.leEach_map (σ : Lifetime → Lifetime) (α : Option Lifetime)
    (γs : List Lifetime) :
    (LftOptConstraint.leEach α γs).map (LftMorph.optMap (Option.map σ)) =
      LftOptConstraint.leEach (α.map σ) (γs.map σ) := by
  simp only [LftOptConstraint.leEach, List.map_map, Function.comp_def, LftMorph.optMap,
    Option.map_some]

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_consExists
    {Γ₁ : ExtLftCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {τs υs : List Value} {γs : List Lifetime} {Γs : List ExtLftCtx}
    (hv : v = .cons T n τs υs) (hd : D.HasTypeDecl T T_d)
    (hlenτ : T_d.typeVars.length = τs.length) (hn : n < T_d.constructors.length)
    (hlenυ : υs.length = (T_d.ctor n).fields.length)
    (hlenγ : γs.length = (T_d.ctorExists n).length) (hγ : γs.toFinset ⊆ Γ.hide)
    (hnd : γs.Nodup)
    (hΓ₁ : Γ₁ = (Γ.withHide (Γ.hide \ γs.toFinset)).extendC (LftOptConstraint.leEach α γs))
    (hs : Γ₁.Split Γs) (hlenΓ : Γs.length = υs.length)
    (ih : ∀ k (hk : k < υs.length), Collapses μ D Δ Γs[k] α Α inside υs[k]) :
    Collapses μ D Δ Γ α Α inside v := by
  intro hα σ Γ' h Α' hΑ
  subst hv hΓ₁
  simp only [Value.substLifetimes]
  have hfW : (Γ.withHide (Γ.hide \ γs.toFinset)).forbidden ⊆ Γ.forbidden := by
    intro x hx
    simp only [ExtLftCtx.withHide, ExtLftCtx.forbidden, ExtLftCtx.exists, Finset.mem_union,
      Finset.mem_sdiff] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl hx.1)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  have hfE : ((Γ.withHide (Γ.hide \ γs.toFinset)).extendC
      (LftOptConstraint.leEach α γs)).forbidden ⊆ Γ.forbidden := by
    intro x hx
    refine hfW ?_
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.forbidden, ExtLftCtx.exists,
      Finset.mem_union, Finset.mem_inter] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl hx.1)
    · exact Or.inl (Or.inr hx.1)
    · exact Or.inr hx
  have hC : ∀ c ∈ LftOptConstraint.leEach α γs,
      (Γ.withHide (Γ.hide \ γs.toFinset)).NotForbidden c.shorter := by
    intro c hc
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hc
    exact hα.mono hfW
  have hM := (h.withHide hγ).extendC hC
  rw [LftOptConstraint.leEach_map] at hM
  have hγE : ∀ x ∈ γs, x ∈ Γ.exists := fun x hx =>
    Finset.mem_union_left _ (hγ (List.mem_toFinset.mpr hx))
  have hΑ' : ExtMorph.AlphaRel σ (Γ'.ctx.extend [] (LftOptConstraint.leEach (α.map σ)
      (γs.map σ))) Α Α' := by
    intro β hβ
    rcases hΑ β hβ with hd | hm
    · refine Or.inl ?_
      rcases hb : β.map σ with _ | b
      · exact .empty
      · rw [hb] at hd
        exact .mem fun hl => LftDead.some_iff.mp hd (ExtMorph.live_of_extendNil hl)
    · exact Or.inr hm
  refine .consExists (γs := γs.map σ) rfl hd (by simpa using hlenτ) hn (by simpa using hlenυ)
    (by simpa using hlenγ) (fun y hy => ?_)
    (List.Nodup.map_on (fun x hx y hy hxy => h.inj x (hγE x hx) y (hγE y hy) hxy) hnd) rfl
    (hM.split hs) (by simpa using hlenΓ) fun k hk => ?_
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact h.hide x (hγ (List.mem_toFinset.mpr hx))
  · have hk' : k < υs.length := by simpa using hk
    have hfield := ih k hk'
      (hα.mono ((ExtLftCtx.Split.forbidden_sub hs k (by omega)).trans hfE))
      (hM.split_child hs k (by omega)) (Α' := Α') hΑ'
    simpa only [List.getElem_map] using hfield

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_struct
    {T : String} {T_d : TypeDecl} {αs' : List (Option Lifetime)}
    {τs τf : List Value} {Γs : List ExtLftCtx}
    (hv : v = .adt T (αs'.map LftVar.ofOpt) τs) (hd : D.HasTypeDecl T T_d)
    (hlenα : T_d.lifetimes.length = αs'.length) (hlenτ : T_d.typeVars.length = τs.length)
    (hone : T_d.constructors.length = 1) (hex : T_d.ctorExists 0 = [])
    (hnfα : ∀ i (hi : i < αs'.length), Γ.NotForbidden αs'[i])
    (hnfτ : ∀ j (hj : j < τs.length), Γ.NoForbidden τs[j])
    (hτf : T_d.fieldTypes 0 αs' τs [] = τf) (hs : Γ.Split Γs)
    (hlenΓ : Γs.length = (T_d.ctor 0).fields.length)
    (ih : ∀ k (hk : k < Γs.length) (hk' : k < τf.length),
      Collapses μ D Δ Γs[k] α Α inside τf[k]) :
    Collapses μ D Δ Γ α Α inside v := by
  intro hα σ Γ' h Α' hΑ
  subst hv
  simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
  have hτf' : T_d.fieldTypes 0 (αs'.map (Option.map σ)) (τs.map (Value.substLifetimes σ)) [] =
      τf.map (Value.substLifetimes σ) := by
    simpa only [List.map_nil] using TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf
  refine .struct rfl hd (by simpa using hlenα) (by simpa using hlenτ) hone hex
    (fun i hi => ?_) (fun j hj => ?_) hτf' (h.split hs) (by simpa using hlenΓ)
    fun k hk hk' => ?_
  · have hi' : i < αs'.length := by simpa using hi
    simp only [List.getElem_map]
    exact h.notForbidden (hnfα i hi')
  · have hj' : j < τs.length := by simpa using hj
    simp only [List.getElem_map]
    exact h.noForbidden (hnfτ j hj')
  · have hk₀ : k < Γs.length := by simpa using hk
    have hk₁ : k < τf.length := by simpa using hk'
    have hfield := ih k hk₀ hk₁ (hα.mono (ExtLftCtx.Split.forbidden_sub hs k hk₀))
      (h.split_child hs k hk₀) (Α' := Α') hΑ
    simpa only [List.getElem_map] using hfield

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_symbolic
    {s : SymbolId} {τ_lit : Literal.Ty} (hv : v = .symbolic s τ_lit) :
    Collapses μ D Δ Γ α Α inside v := by
  intro _ σ Γ' _ Α' _
  subst hv
  simp only [Value.substLifetimes]
  exact .symbolic rfl

theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapse_ifThenElse
    {τ₀ τ₁ : Value} {s : SymbolId} (hv : v = .ifThenElse s τ₀ τ₁)
    (ih₀ : Collapses μ D Δ Γ α Α inside τ₀) (ih₁ : Collapses μ D Δ Γ α Α inside τ₁) :
    Collapses μ D Δ Γ α Α inside v := by
  intro hα σ Γ' h Α' hΑ
  subst hv
  simp only [Value.substLifetimes]
  exact .ifThenElse rfl (ih₀ hα h hΑ) (ih₁ hα h hΑ)

end

section

open LLBCA.ExtSubtype

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : SubtypeMode}

theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapse_fnPtr
    {Γ₁ Γ₂ Γ₃ : ExtLftCtx} {τ_fn τ'_fn : Value} {γ δ : Lifetime}
    {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    {βs ιs : List Lifetime}
    (hnf₀ : Γ.NoForbidden τ_fn) (hnf₁ : Γ.NoForbidden τ'_fn)
    (hγ : γ ∉ Γ.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes)
    (hΓ₁ : Γ₁ = Γ.seal.freshBelow γ)
    (hv₀ : Value.replaceDead Γ.ctx γ τ_fn = .fnPtr n C τs τ)
    (hv₁ : Value.replaceDead Γ.ctx γ τ'_fn = .fnPtr n' C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n' βs (Γ₁.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hΓ₂ : Γ₂ = Γ₁.extend βs (LftVarConstraint.openFree (βs.map some) C'))
    (hδ : δ ∉ Γ₂.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes)
    (hΓ₃ : Γ₃ = Γ₂.freshBelow δ) (hιlen : ιs.length = n)
    (hιlive : ∀ ι ∈ ιs, LftLive Γ₃.ctx ι)
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) C))
    (hsat : Γ₃.ctx.SatisfiesList (LftVarConstraint.openFree (ιs.map some) C))
    (ihargs : ∀ k (hk : k < τs.length), Collapses μ D Δ Γ₃ ∅ .fnptr
      (τs'[k].openBody (βs.map some)) (τs[k].openBody (ιs.map some)))
    (ihret : Collapses μ D Δ Γ₃ ∅ .fnptr (τ.openBody (ιs.map some))
      (τ'.openBody (βs.map some))) :
    Collapses μ D Δ Γ Α m τ_fn τ'_fn := by
  intro σ Γ' h Α' _
  subst hΓ₁ hΓ₂ hΓ₃
  unfold Value.replaceDead at hv₀ hv₁
  -- the plain freshness side conditions, and the source choices avoid `Γ.forbidden`
  have hsub : ∀ (Θ : ExtLftCtx) (X Y : Finset Lifetime),
      Θ.ctx.lifetimes ∪ X ∪ Y ⊆ Θ.lifetimes ∪ X ∪ Y :=
    fun Θ X Y => Finset.union_subset_union_left
      (Finset.union_subset_union_left Finset.subset_union_left)
  have hcons : ∀ (Θ : ExtLftCtx) x, x ∈ Θ.consumed → x ∈ Θ.lifetimes :=
    fun Θ x hx => Finset.mem_union_right _ hx
  have hγZ : γ ∉ Γ.forbidden := by
    intro hm
    simp only [ExtLftCtx.forbidden, Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact hγ (Finset.mem_union_left _ (Finset.mem_union_left _ (h.lifetimes γ hm)))
    · exact hγ (Finset.mem_union_left _ (Finset.mem_union_left _ (hcons Γ γ hm)))
  have hβZ : ∀ β ∈ βs, β ∉ Γ.forbidden := fun β hβ hm =>
    hfr.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_left _
      (hcons (Γ.seal.freshBelow γ) β hm)))
  have hδZ : δ ∉ Γ.forbidden := fun hm =>
    hδ (Finset.mem_union_left _ (Finset.mem_union_left _ (hcons _ δ hm)))
  have hγp : γ ∉ Γ.ctx.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes :=
    fun hm => hγ (hsub Γ _ _ hm)
  have hfrp : Fresh n' βs ((Γ.ctx.freshBelow γ).lifetimes ∪ τ_fn.allLifetimes ∪
      τ'_fn.allLifetimes) :=
    hfr.mono (hsub (Γ.seal.freshBelow γ) _ _)
  have hδp : δ ∉ ((Γ.ctx.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪ τ_fn.allLifetimes ∪
      τ'_fn.allLifetimes :=
    fun hm => hδ (hsub ((Γ.seal.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')) _ _ hm)
  have hιp : ∀ ι ∈ ιs, LftLive (((Γ.ctx.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ι := hιlive
  have hsatp : (((Γ.ctx.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).SatisfiesList
      (LftVarConstraint.openFree (ιs.map some) C) := hsat
  obtain ⟨γ', δ', βs', σ₂, C₂, C₂', τs₂, τs₂', τ₂, τ₂', hγ', hw₀, hw₁, hfr', hcl', hδ', hm,
    hlive', hclι, hsat', hlen₀, hlen₁, hτs', hτs, hτ', hτ, hγ'Z', hβ'Z', hδ'Z', hσ₂⟩ :=
    h.ctx.fnPtr_inst_step hγp hv₀ hv₁ hfrp hC' hδp hιp hsatp
      Γ.forbidden Γ'.forbidden hγZ hβZ hδZ
  -- the premise contexts
  have hM : ExtMorph σ₂ (((Γ.seal.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
      (((Γ'.seal.freshBelow γ').extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') := by
    refine ExtMorph.of_sealed hm (fun x hx => ?_)
      (by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal])
      (by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal])
      (by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal])
      (by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal])
    change x ∈ Γ.forbidden
    change σ₂ x ∈ Γ'.forbidden at hx
    by_contra hxF
    rcases hσ₂ x hxF with he | ⟨y, hyF, he⟩
    · rw [he] at hx
      exact hγ'Z' hx
    · rw [he] at hx
      exact hyF (h.forbidden hx)
  have hlt : ∀ (Θ : ExtLftCtx) x, x ∉ Θ.ctx.lifetimes → x ∉ Θ.consumed → x ∉ Θ.lifetimes :=
    fun Θ x h₁ h₂ hm => by
      rcases Finset.mem_union.mp hm with hm | hm
      · exact h₁ hm
      · exact h₂ hm
  have hγt : γ' ∉ Γ'.lifetimes ∪ (τ_fn.substLifetimes σ).allLifetimes ∪
      (τ'_fn.substLifetimes σ).allLifetimes := by
    simp only [Finset.mem_union, not_or] at hγ' ⊢
    exact ⟨⟨hlt Γ' γ' hγ'.1.1 fun hm => hγ'Z' (Finset.mem_union_right _ hm), hγ'.1.2⟩, hγ'.2⟩
  have hfrt : Fresh n' βs' ((Γ'.seal.freshBelow γ').lifetimes ∪
      (τ_fn.substLifetimes σ).allLifetimes ∪ (τ'_fn.substLifetimes σ).allLifetimes) := by
    refine Fresh.of_forall hfr'.1 hfr'.2.1 fun β hβ hm => ?_
    rcases Finset.mem_union.mp hm with hm | hm
    · rcases Finset.mem_union.mp hm with hm | hm
      · rcases Finset.mem_union.mp hm with hm | hm
        · exact hfr'.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
        · exact hβ'Z' β hβ hm
      · exact hfr'.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
    · exact hfr'.not_mem hβ (Finset.mem_union_right _ hm)
  have hδt : δ' ∉ ((Γ'.seal.freshBelow γ').extend βs'
      (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪
      (τ_fn.substLifetimes σ).allLifetimes ∪ (τ'_fn.substLifetimes σ).allLifetimes := by
    simp only [Finset.mem_union, not_or] at hδ' ⊢
    exact ⟨⟨hlt _ δ' hδ'.1.1 hδ'Z', hδ'.1.2⟩, hδ'.2⟩
  have hargs : ∀ k (hk : k < τs₂.length), LLBCA.ExtSubtype μ D Δ
      (((Γ'.seal.freshBelow γ').extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') ∅ .fnptr
      (τs₂'[k]'(by omega) |>.openBody (βs'.map some))
      (τs₂[k].openBody ((ιs.map σ₂).map some)) := by
    intro k hk
    have hk₀ : k < τs.length := by omega
    have hk₁ : k < τs'.length := by omega
    have ih := ihargs k hk₀ hM (ExtMorph.alphaRel_empty _ (∅ : LftSet))
    rw [hτs' k hk₁ (by omega), hτs k hk₀ hk] at ih
    exact ih
  have hret : LLBCA.ExtSubtype μ D Δ
      (((Γ'.seal.freshBelow γ').extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') ∅ .fnptr
      (τ₂.openBody ((ιs.map σ₂).map some)) (τ₂'.openBody (βs'.map some)) := by
    have ih := ihret hM (ExtMorph.alphaRel_empty _ (∅ : LftSet))
    rw [hτ, hτ'] at ih
    exact ih
  have hlen₂ : τs₂.length = τs₂'.length := by omega
  have hιlen₂ : (ιs.map σ₂).length = n := by simp only [List.length_map, hιlen]
  exact .fnPtr (Γ' := Γ'.seal.freshBelow γ')
    (Γ'' := (Γ'.seal.freshBelow γ').extend βs' (LftVarConstraint.openFree (βs'.map some) C₂'))
    (Γ''' := ((Γ'.seal.freshBelow γ').extend βs'
      (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ')
    (ιs := ιs.map σ₂) (h.noForbidden hnf₀) (h.noForbidden hnf₁) hγt rfl hw₀ hw₁
    hlen₂ hfrt hcl' rfl hδt rfl hιlen₂ hlive' (hclι hC) hsat' hargs hret

end

/-! ### The extended collapse -/

open LLBCA.ExtSubtype LLBCA.ExtForgettable in
mutual

/-- **Extended collapse.** Extended subtyping is preserved by a morphism of extended
    contexts (`ExtMorph`), the shared-loan index following `σ` up to dead lifetimes. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.collapses
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : SubtypeMode} {τ τ' : Value} (h : LLBCA.ExtSubtype μ D Δ Γ Α m τ τ') :
    LLBCA.ExtSubtype.Collapses μ D Δ Γ Α m τ τ' := by
  match h with
  | .refl h₀ h₁ hnf => exact collapse_refl h₀ h₁ hnf
  | .literalValue h₀ h₁ => exact collapse_literalValue h₀ h₁
  | .transRule h₀ h₁ => exact collapse_transRule h₀.collapses h₁.collapses
  | .mutBorrow h₀ h₁ hle hnf hp hc =>
      exact LLBCA.ExtSubtype.collapse_mutBorrow h₀ h₁ hle hnf hp.collapses hc.collapses
  | .shrBorrow h₀ h₁ hle hnf hs =>
      exact LLBCA.ExtSubtype.collapse_shrBorrow h₀ h₁ hle hnf hs.collapses
  | .mutLoan h₀ h₁ hle hnf hs => exact LLBCA.ExtSubtype.collapse_mutLoan h₀ h₁ hle hnf hs.collapses
  | .resBorrow h₀ h₁ ha hb hnf hp hf =>
      exact LLBCA.ExtSubtype.collapse_resBorrow h₀ h₁ ha hb hnf hp.collapses hf.collapses
  | .resBorrowActivate h₀ h₁ hm hd hnf => exact collapse_resBorrowActivate h₀ h₁ hm hd hnf
  | .resBorrowRight h₀ h₁ hnf => exact collapse_resBorrowRight h₀ h₁ hnf
  | .resLoan h₀ h₁ ha hb hnf hp hc hf =>
      exact LLBCA.ExtSubtype.collapse_resLoan h₀ h₁ ha hb hnf hp.collapses hc.collapses hf.collapses
  | .resLoanActivate h₀ h₁ hm hd hle hnf hcf hfg hf =>
      exact collapse_resLoanActivate h₀ h₁ hm hd hle hnf hcf hfg.collapses hf.collapses
  | .resLoanDeadRight h₀ h₁ hm hd hnf hnp hnc hpc hcf =>
      exact collapse_resLoanDeadRight h₀ h₁ hm hd hnf hnp hnc hpc hcf
  | .shrLoan h₀ h₁ hle hnf hs => exact LLBCA.ExtSubtype.collapse_shrLoan h₀ h₁ hle hnf hs.collapses
  | .shrLoanSubsumed h₀ h₁ hm hβ hle hnf hs =>
      exact collapse_shrLoanSubsumed h₀ h₁ hm hβ hle hnf hs.collapses
  | .box h₀ h₁ hs => exact LLBCA.ExtSubtype.collapse_box h₀ h₁ hs.collapses
  | .bot h₀ h₁ hf hc hm => exact LLBCA.ExtSubtype.collapse_bot h₀ h₁ hf.collapses hc hm
  | .mutLoanDeadLeft h₀ h₁ hm hd hs => exact collapse_mutLoanDeadLeft h₀ h₁ hm hd hs.collapses
  | .shrLoanDeadLeft h₀ h₁ hm hd hs => exact collapse_shrLoanDeadLeft h₀ h₁ hm hd hs.collapses
  | .mutLoanRight h₀ h₁ hm hnf hs hf =>
      exact collapse_mutLoanRight h₀ h₁ hm hnf hs.collapses hf.collapses
  | .mutLoanSame h₀ h₁ hnf hs => exact collapse_mutLoanSame h₀ h₁ hnf hs.collapses
  | .shrLoanRight h₀ h₁ hnf hs => exact collapse_shrLoanRight h₀ h₁ hnf hs.collapses
  | .tuple h₀ h₁ hlen hsplit hlenΓ hall =>
      exact LLBCA.ExtSubtype.collapse_tuple h₀ h₁ hlen hsplit hlenΓ
        fun i hi => (hall i hi).collapses
  | .adt h₀ h₁ hd hlenα hlenτ hα hnfα hnfτ hτ =>
      exact LLBCA.ExtSubtype.collapse_adt h₀ h₁ hd hlenα hlenτ hα hnfα hnfτ
        fun j hj => (hτ j hj).collapses
  | .cons h₀ h₁ hlenτ hc hlenυ hsplit hlenΓ hall =>
      exact LLBCA.ExtSubtype.collapse_cons h₀ h₁ hlenτ hc hlenυ hsplit hlenΓ
        fun k hk => (hall k hk).collapses
  | .consAdt h₀ h₁ hd hlenα hlenτ hc hn hlenγ hγ hnd hnfα hnfτ hτf hlenυ hsplit hlenΓ hall =>
      exact collapse_consAdt h₀ h₁ hd hlenα hlenτ hc hn hlenγ hγ hnd hnfα hnfτ hτf hlenυ hsplit
        hlenΓ fun k hk hk' => (hall k hk hk').collapses
  | .adtStruct h₀ h₁ hd hlenα hone hlenτ hc hlenγ hγ hnd hnfα hnfτ hτf hlenυ hsplit hlenΓ
      hall =>
      exact collapse_adtStruct h₀ h₁ hd hlenα hone hlenτ hc hlenγ hγ hnd hnfα hnfτ hτf hlenυ
        hsplit hlenΓ fun k hk hk' => (hall k hk hk').collapses
  | .fnPtr hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat hargs hret =>
      exact LLBCA.ExtSubtype.collapse_fnPtr hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen hfr hC' hΓ₂ hδ hΓ₃ hιlen
        hιlive hC hsat (fun k hk => (hargs k hk).collapses) hret.collapses
  | .symbolicElim h₀ h₁ hm => exact collapse_symbolicElim h₀ h₁ hm
  | .symbolicSubtype h₀ h₁ hm hs => exact collapse_symbolicSubtype h₀ h₁ hm hs.collapses
  | .ifThenElse h₀ h₁ hs₀ hs₁ =>
      exact LLBCA.ExtSubtype.collapse_ifThenElse h₀ h₁ hs₀.collapses hs₁.collapses
  | .sharedShrLoanLeft hm h₀ h₁ hs => exact collapse_sharedShrLoanLeft hm h₀ h₁ hs.collapses
  | .sharedBot hm h₀ h₁ hc => exact collapse_sharedBot hm h₀ h₁ hc
  | .sharedMutLoanRight hm h₀ h₁ hnf hs =>
      exact collapse_sharedMutLoanRight hm h₀ h₁ hnf hs.collapses
  | .sharedResLoan hm h₀ h₁ ha hb hnf hpc hc hf =>
      exact collapse_sharedResLoan hm h₀ h₁ ha hb hnf hpc hc.collapses hf.collapses
  | .sharedResLoanActivate hm h₀ h₁ hd hnf hpc hcf =>
      exact collapse_sharedResLoanActivate hm h₀ h₁ hd hnf hpc hcf

/-- Extended collapse of the variance-indexed judgement. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtypeV.collapses
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {m : SubtypeMode}
    {p : Variance} {τ τ' : Value} (h : LLBCA.ExtSubtypeV μ D Δ Γ m p τ τ') :
    LLBCA.ExtSubtypeV.Collapses μ D Δ Γ m p τ τ' := by
  match h with
  | .covariant hs => exact LLBCA.ExtSubtypeV.collapse_covariant hs.collapses
  | .contravariant hs => exact LLBCA.ExtSubtypeV.collapse_contravariant hs.collapses
  | .invariant hs hs' => exact LLBCA.ExtSubtypeV.collapse_invariant hs.collapses hs'.collapses

/-- **Extended collapse** of extended forgettability. -/
theorem _root_.BorrowCheck.LLBCA.ExtForgettable.collapses
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {α : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (h : LLBCA.ExtForgettable μ D Δ Γ α Α inside τ) : LLBCA.ExtForgettable.Collapses μ D Δ Γ α Α
        inside τ := by
  match h with
  | .subtype hsplit hs hf => exact collapse_subtype hsplit hs.collapses hf.collapses
  | .var hv ht => exact collapse_var hv ht
  | .box hv hf => exact LLBCA.ExtForgettable.collapse_box hv hf.collapses
  | .lit hv => exact collapse_lit hv
  | .shrBorrow hv hnf => exact LLBCA.ExtForgettable.collapse_shrBorrow hv hnf
  | .bot hv => exact LLBCA.ExtForgettable.collapse_bot hv
  | .fnPtr hv hnf => exact collapse_fnPtr hv hnf
  | .tuple hv hsplit hlenΓ hall =>
      exact LLBCA.ExtForgettable.collapse_tuple hv hsplit hlenΓ fun i hi => (hall i hi).collapses
  | .mutLoan hv hnf hf hside =>
      exact LLBCA.ExtForgettable.collapse_mutLoan hv hnf hf.collapses hside
  | .shrLoan hv hnf hf hside =>
      exact LLBCA.ExtForgettable.collapse_shrLoan hv hnf hf.collapses hside
  | .mutBorrow hv hnf hnp hs hf =>
      exact LLBCA.ExtForgettable.collapse_mutBorrow hv hnf hnp hs.collapses hf.collapses
  | .resBorrow hv hf => exact LLBCA.ExtForgettable.collapse_resBorrow hv hf.collapses
  | .resLoan hv hb hl => exact LLBCA.ExtForgettable.collapse_resLoan hv hb.collapses hl.collapses
  | .adt hv hd hlenα hlenτ hnfα hnfτ hlft hsel =>
      exact LLBCA.ExtForgettable.collapse_adt hv hd hlenα hlenτ hnfα hnfτ hlft
        fun j hj hfj => (hsel j hj hfj).collapses
  | .cons hv hd hlenτ hn hlenυ hsplit hlenΓ hall =>
      exact LLBCA.ExtForgettable.collapse_cons hv hd hlenτ hn hlenυ hsplit hlenΓ
        fun k hk => (hall k hk).collapses
  | .consExists hv hd hlenτ hn hlenυ hlenγ hγ hnd hΓ' hsplit hlenΓ hall =>
      exact collapse_consExists hv hd hlenτ hn hlenυ hlenγ hγ hnd hΓ' hsplit hlenΓ
        fun k hk => (hall k hk).collapses
  | .struct hv hd hlenα hlenτ hone hex hnfα hnfτ hτf hsplit hlenΓ hall =>
      exact collapse_struct hv hd hlenα hlenτ hone hex hnfα hnfτ hτf hsplit hlenΓ
        fun k hk hk' => (hall k hk hk').collapses
  | .symbolic hv => exact collapse_symbolic hv
  | .ifThenElse hv h₀ h₁ =>
      exact LLBCA.ExtForgettable.collapse_ifThenElse hv h₀.collapses h₁.collapses

end

/-! ### Instances: weakening the lifetime context, growing the hide set -/

/-- **Weakening** the lifetime context of an extended context `⟨Ξ, H, R, Y⟩`, when the
    live lifetimes of `H ∪ R` stay live and constrain nothing in the weaker context, and
    `H ∪ R ⊆ lifetimes(⟨Ξ, H, R, Y⟩)`. Without these hypotheses the statement is false
    (`report-proof-w3a-o7.md`, F4). -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.mono_of {D : DeclCtx} {Δ : TyVarCtx} {Ξ Ξ' : LftCtx}
    {H R Y : Finset Lifetime} {Α : LftSet} {m : SubtypeMode} {τ τ' : Value}
    (hle : Ctx.Le Ξ Ξ') (hlt : ∀ x ∈ H ∪ R, x ∈ Ξ.lifetimes ∪ Y)
    (hun : ∀ x ∈ H ∪ R, LftLive Ξ x → Ξ'.Unconstrained x)
    (h : LLBCA.ExtSubtype μ D Δ ⟨Ξ, H, R, Y⟩ Α m τ τ') : LLBCA.ExtSubtype μ D Δ ⟨Ξ', H, R, Y⟩ Α m
        τ τ' := by
  have hm : LftMorph (Option.map id) Ξ Ξ' := by
    rw [Option.map_id]; exact LftMorph.of_ctxLe hle
  have hM : ExtMorph id ⟨Ξ, H, R, Y⟩ ⟨Ξ', H, R, Y⟩ :=
    ⟨hm, fun _ hx => hx, fun _ hx => Or.inl hx, fun _ hx => Or.inl hx, fun _ hx => hx,
      fun _ hx => hx, fun _ _ _ _ hxy => hxy, hun, hlt⟩
  have h' := h.collapses hM (Α' := Α) fun β hβ => Or.inr (by rw [Option.map_id]; exact hβ)
  rwa [Value.substLifetimes_id, Value.substLifetimes_id] at h'

/-- **Growing the hide set (M1).** The new lifetimes `X` must avoid the forbidden
    lifetimes, the endpoints and the shared-loan index, and be the longer end of no
    constraint; then the derivation collapses `X` onto a fresh dead lifetime. -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.hide_mono {D : DeclCtx} {Δ : TyVarCtx} {Ξ : LftCtx}
    {H X Y : Finset Lifetime} {Α : LftSet} {m : SubtypeMode} {τ τ' : Value}
    (hXc : ∀ c ∈ Ξ.constraints, c.longer ∉ X) (hXH : ∀ x ∈ X, x ∉ H ∧ x ∉ Y)
    (hXτ : ∀ x ∈ X, x ∉ τ.allLifetimes ∧ x ∉ τ'.allLifetimes) (hXΑ : ∀ x ∈ X, some x ∉ Α)
    (hlt : ∀ x ∈ H, x ∈ Ξ.lifetimes ∪ Y) (hun : ∀ x ∈ H, LftLive Ξ x → Ξ.Unconstrained x)
    (h : LLBCA.ExtSubtype μ D Δ ⟨Ξ, H, ∅, Y⟩ Α m τ τ') :
    LLBCA.ExtSubtype μ D Δ ⟨Ξ, H ∪ X, ∅, Y⟩ Α m τ τ' := by
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset (Ξ.lifetimes ∪ H ∪ X ∪ Y)
  simp only [Finset.mem_union, not_or] at hd
  obtain ⟨⟨⟨hdΞ, hdH⟩, hdX⟩, hdY⟩ := hd
  set σ : Lifetime → Lifetime := fun z => if z ∈ X then d else z with hσ
  have hσX : ∀ z ∈ X, σ z = d := fun z hz => if_pos hz
  have hσn : ∀ z, z ∉ X → σ z = z := fun z hz => if_neg hz
  have hdl : ¬ LftLive Ξ d := fun hl => hdΞ (Finset.mem_union_left _ (Finset.mem_union_left _ hl))
  have hm : LftMorph (Option.map σ) Ξ Ξ := by
    refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ⟨insert d X, fun x hx => ?_⟩⟩
    · simp only [Option.map_some]
      rw [hσn _ (hXc k hk)]
      by_cases hs : k.shorter ∈ X
      · rw [hσX _ hs]; exact .deadLe (.mem hdl)
      · rw [hσn _ hs]; exact .assum hk
    · simp only [Option.map_some]
      by_cases hxX : x ∈ X
      · rw [hσX _ hxX]; exact .mem hdl
      · rw [hσn _ hxX]; exact .mem hx
    · simp only [Finset.mem_insert, not_or] at hx
      refine ⟨by simp only [Option.map_some, hσn _ hx.2], fun a ha => ?_⟩
      rcases a with _ | a
      · cases ha
      · simp only [Option.map_some, Option.some.injEq] at ha
        by_cases haX : a ∈ X
        · rw [hσX _ haX] at ha; exact absurd ha.symm hx.1
        · rw [hσn _ haX] at ha; rw [ha]
  have hσH : ∀ x ∈ H, σ x = x := fun x hx => hσn x (fun hX => (hXH x hX).1 hx)
  have hM : ExtMorph σ ⟨Ξ, H, ∅, Y⟩ ⟨Ξ, H ∪ X, ∅, Y⟩ := by
    refine ⟨hm, fun x hx => ?_, fun x hx => ?_, fun x hx => absurd hx (Finset.notMem_empty _),
      fun x hx => ?_, fun x hx => absurd hx (Finset.notMem_empty _), fun x hx y hy hxy => ?_,
      fun x hx hl => ?_, fun x hx => ?_⟩
    · change σ x ∈ Y at hx
      by_cases hxX : x ∈ X
      · rw [hσX _ hxX] at hx; exact absurd hx hdY
      · rw [hσn _ hxX] at hx; exact hx
    · change σ x ∈ H ∪ X at hx
      by_cases hxX : x ∈ X
      · rw [hσX _ hxX] at hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact absurd hx hdH
        · exact absurd hx hdX
      · rw [hσn _ hxX] at hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Or.inl hx
        · exact absurd hx hxX
    · change x ∈ H at hx
      change σ x ∈ H ∪ X
      rw [hσH x hx]; exact Finset.mem_union_left _ hx
    · simp only [ExtLftCtx.exists, Finset.union_empty] at hx hy
      rwa [hσH x hx, hσH y hy] at hxy
    · simp only [ExtLftCtx.exists, Finset.union_empty] at hx
      change Ξ.Unconstrained (σ x)
      rw [hσH x hx]; exact hun x hx hl
    · simp only [ExtLftCtx.exists, Finset.union_empty] at hx
      exact hlt x hx
  have hfix : ∀ v : Value, (∀ x ∈ X, x ∉ v.allLifetimes) → v.substLifetimes σ = v :=
    fun v hv => Value.substLifetimes_eq_self fun y hy => hσn y fun hyX => hv y hyX hy
  have h' := h.collapses hM (Α' := Α) fun β hβ => by
    refine Or.inr ?_
    rcases β with _ | b
    · exact hβ
    · have hbX : b ∉ X := fun hb => hXΑ b hb hβ
      simp only [Option.map_some, hσn b hbX]
      exact hβ
  rwa [hfix τ fun x hx => (hXτ x hx).1, hfix τ' fun x hx => (hXτ x hx).2] at h'

/-- `ExtMorph id` between two extended contexts that differ only by a smaller consumed set. -/
private theorem ExtMorph.consumedAnti {Ξ : LftCtx} {H R Y Y' : Finset Lifetime}
    (hY : Y' ⊆ Y) (hlt : ∀ x ∈ H ∪ R, x ∈ Ξ.lifetimes ∪ Y)
    (hun : ∀ x ∈ H ∪ R, LftLive Ξ x → Ξ.Unconstrained x) :
    ExtMorph id ⟨Ξ, H, R, Y⟩ ⟨Ξ, H, R, Y'⟩ := by
  have hm : LftMorph (Option.map id) Ξ Ξ := by
    rw [Option.map_id]; exact LftMorph.of_ctxLe (Ctx.Le.refl Ξ)
  exact ⟨hm, fun _ hx => hY hx, fun _ hx => Or.inl hx, fun _ hx => Or.inl hx, fun _ hx => hx,
    fun _ hx => hx, fun _ _ _ _ hxy => hxy, hun, hlt⟩

/-- **Shrinking the consumed set.** Consumed lifetimes are only forbidden, so an extended
    derivation stays valid with fewer of them (given the side conditions of `ExtMorph` on the
    lifetimes that may be bound). -/
theorem _root_.BorrowCheck.LLBCA.ExtSubtype.consumed_anti {D : DeclCtx} {Δ : TyVarCtx} {Ξ : LftCtx}
    {H R Y Y' : Finset Lifetime} {Α : LftSet} {m : SubtypeMode} {τ τ' : Value}
    (hY : Y' ⊆ Y) (hlt : ∀ x ∈ H ∪ R, x ∈ Ξ.lifetimes ∪ Y)
    (hun : ∀ x ∈ H ∪ R, LftLive Ξ x → Ξ.Unconstrained x)
    (h : LLBCA.ExtSubtype μ D Δ ⟨Ξ, H, R, Y⟩ Α m τ τ') : LLBCA.ExtSubtype μ D Δ ⟨Ξ, H, R, Y'⟩ Α m
        τ τ' := by
  have h' := h.collapses (ExtMorph.consumedAnti hY hlt hun) (Α' := Α)
    fun β hβ => Or.inr (by rw [Option.map_id]; exact hβ)
  rwa [Value.substLifetimes_id, Value.substLifetimes_id] at h'

/-- `LLBCA.ExtSubtype.consumed_anti` for extended forgettability. -/
theorem _root_.BorrowCheck.LLBCA.ExtForgettable.consumed_anti
    {D : DeclCtx} {Δ : TyVarCtx} {Ξ : LftCtx}
    {H R Y Y' : Finset Lifetime} {α : Option Lifetime} {Α : LftSet} {inside : Bool}
    {τ : Value} (hY : Y' ⊆ Y) (hlt : ∀ x ∈ H ∪ R, x ∈ Ξ.lifetimes ∪ Y)
    (hun : ∀ x ∈ H ∪ R, LftLive Ξ x → Ξ.Unconstrained x)
    (hα : ExtLftCtx.NotForbidden ⟨Ξ, H, R, Y⟩ α)
    (h : LLBCA.ExtForgettable μ D Δ ⟨Ξ, H, R, Y⟩ α Α inside τ) :
    LLBCA.ExtForgettable μ D Δ ⟨Ξ, H, R, Y'⟩ α Α inside τ := by
  have h' := h.collapses hα (ExtMorph.consumedAnti hY hlt hun) (Α' := Α)
    fun β hβ => Or.inr (by rw [Option.map_id]; exact hβ)
  rwa [Value.substLifetimes_id, Option.map_id, id] at h'

end BorrowCheck.BC

end
