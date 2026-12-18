module

public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.BC.Proofs.SigRename
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

/-!
# Forgettability under a fresh lifetime placed below the live ones

The γ-clause of the LLBCα function-pointer invariant checks forget clauses in the
extension `Γ.extend βs C` by the opened constraints, with a fresh `γ` then placed below
every live lifetime (`LftCtx.freshBelow`). This file collects the forgettability
transports for such contexts: adding `γ` (`Forgettable.freshBelow`), changing the
context below `γ` (`Forgettable.freshBelow_keep`), adding a live sink before the
extension (`LftCtx.extend_addSink_rel`, `Forgettable.extend_addSink`), and re-choosing
the opened lifetimes (`Forgettable.extend_rechoose`,
`Forgettable.extend_freshBelow_rechoose`).
-/

namespace BorrowCheck.BC

/-- The lifetimes of a context are its live lifetimes: frozen lifetimes and the
    endpoints of the constraints are live. -/
theorem LftCtx.mem_lifetimes_iff_live (Γ : LftCtx) {x : Lifetime} :
    x ∈ Γ.lifetimes ↔ x ∈ Γ.live := by
  simp only [LftCtx.lifetimes, Finset.mem_union]
  exact ⟨fun h => h.elim id fun h => Γ.frozenLive h, Or.inl⟩

/-- A type avoids a lifetime exactly when every one of its inspected lifetimes
    differs from it (`Ty.lifetimes` and `Ty.LftsSat` inspect the same
    positions). -/
theorem Ty.lftsSat_ne_free_iff {a : Lifetime} :
    ∀ τ : Ty, τ.LftsSat (· ≠ some (.free a)) ↔ a ∉ τ.lifetimes := by
  have hv : ∀ x : Option LftVar, x ≠ some (.free a) ↔ a ∉ LftVar.freeLifetimes x := by
    rintro (_ | (b | b))
    · simp [LftVar.freeLifetimes, LftVar.toFree?]
    · simp [LftVar.freeLifetimes, LftVar.toFree?, eq_comm]
    · simp [LftVar.freeLifetimes, LftVar.toFree?]
  have hl : ∀ τs : List Ty, (∀ τ ∈ τs, τ.LftsSat (· ≠ some (.free a)) ↔ a ∉ τ.lifetimes) →
      (Tys.LftsSat (· ≠ some (.free a)) τs ↔
        a ∉ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅) := by
    intro τs ih
    rw [Tys.lftsSat_iff, Tys.mem_foldl_lifetimes_iff]
    simp only [Finset.notMem_empty, false_or, not_exists, not_and]
    exact ⟨fun h τ hτ => (ih τ hτ).mp (h τ hτ), fun h τ hτ => (ih τ hτ).mpr (h τ hτ)⟩
  intro τ
  induction τ using Ty.induct with
  | lit l => simp [Ty.LftsSat, Ty.lifetimes]
  | var x => simp [Ty.LftsSat, Ty.lifetimes]
  | symbolic s l => simp [Ty.LftsSat, Ty.lifetimes]
  | bot τ _ => simp [Ty.LftsSat, Ty.lifetimes]
  | tuple τs ih => simp only [Ty.LftsSat, Ty.lifetimes]; exact hl τs ih
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Ty.LftsSat, Ty.lifetimes, Finset.mem_union, not_or, hv α, ihp, ihc,
        and_assoc]
  | shrBorrow α τ ih =>
      simp only [Ty.LftsSat, Ty.lifetimes, Finset.mem_union, not_or, hv α, ih]
  | mutLoan α τ ih =>
      simp only [Ty.LftsSat, Ty.lifetimes, Finset.mem_union, not_or, hv α, ih]
  | shrLoan α τ ih =>
      simp only [Ty.LftsSat, Ty.lifetimes, Finset.mem_union, not_or, hv α, ih]
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Ty.LftsSat, Ty.lifetimes, Finset.mem_union, not_or, hv α, hv β, ihp, ihf]
      tauto
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Ty.LftsSat, Ty.lifetimes, Finset.mem_union, not_or, hv α, hv β, ihp, ihc,
        ihf]
      tauto
  | box τ ih => simp only [Ty.LftsSat, Ty.lifetimes, ih]
  | adt T αs τs ih =>
      simp only [Ty.LftsSat, Ty.lifetimes, Finset.mem_union, not_or, hl τs ih]
      refine and_congr_left' ⟨fun h hm => ?_, fun h x hx => (hv x).mpr fun hm => h ?_⟩
      · simp only [List.mem_toFinset, List.mem_flatMap] at hm
        obtain ⟨x, hx, hm⟩ := hm
        exact (hv x).mp (h x hx) (by simpa [LftVar.freeLifetimes] using hm)
      · simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨x, hx, by simpa [LftVar.freeLifetimes] using hm⟩
  | cons T n τs υs _ ihυ => simp only [Ty.LftsSat, Ty.lifetimes]; exact hl υs ihυ
  | fnPtr n C τs τ ih ihτ =>
      have hC : (∀ x ∈ LftVarConstraint.lifetimes C, some (LftVar.free x) ≠ some (.free a)) ↔
          a ∉ LftVarConstraint.lifetimes C := by
        refine ⟨fun h hm => h a hm rfl, fun h x hx he => ?_⟩
        injection he with he
        injection he with he
        exact h (he ▸ hx)
      simp only [Ty.LftsSat, Ty.lifetimes]
      rw [hl τs ih, ihτ, hC]
      simp only [Finset.mem_union, not_or, and_assoc]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.LftsSat, Ty.lifetimes, Finset.mem_union, not_or, ih₀, ih₁]
  | variants T τs V _ ihV =>
      rw [Ty.LftsSat, Variants.lftsSat_iff, Ty.mem_lifetimes_variants]
      simp only [not_exists, not_and]
      exact ⟨fun h υs hm υ hυ => (ihV υs hm υ hυ).mp (h υs hm υ hυ),
        fun h υs hm υ hυ => (ihV υs hm υ hυ).mpr (h υs hm υ hυ)⟩

/-- Above a lifetime at which no stored constraint starts, only itself lies, unless
    it is dead. -/
theorem LftLe.eq_or_dead_of_not_shorter {Γ : LftCtx} {α : Lifetime}
    (hα : ∀ c ∈ Γ.constraints, c.shorter ≠ α) {a b : Option Lifetime} (h : LftLe Γ a b) :
    a = some α → b = some α ∨ LftDead Γ a := by
  induction h with
  | refl he => intro ha; exact Or.inl (he.symm.trans ha)
  | assum hc =>
      intro ha
      injection ha with ha
      exact absurd ha (hα _ hc)
  | trans _ _ ih₁ ih₂ =>
      intro ha
      rcases ih₁ ha with hm | hd
      · rcases ih₂ hm with hb | hd
        · exact Or.inl hb
        · rw [ha]; rw [hm] at hd; exact Or.inr hd
      · exact Or.inr hd
  | deadLe hd => intro _; exact Or.inr hd

/-- An ordering survives dropping the stored constraints whose longer end is `α`, a
    live lifetime at which no stored constraint starts, unless its upper end is `α`
    or its lower end is dead. -/
theorem LftLe.dead_or_of_constraints_except_sink {Γ Γ' : LftCtx} {α : Lifetime}
    (hsub : ∀ c ∈ Γ'.constraints, c ∈ Γ.constraints ∨ c.longer = α)
    (hns : ∀ c ∈ Γ'.constraints, c.shorter ≠ α) (hα : LftLive Γ' α)
    {a b : Option Lifetime} (h : LftLe Γ' a b) :
    b = some α ∨ LftDead Γ' a ∨ LftLe Γ a b := by
  induction h with
  | refl he => exact Or.inr (Or.inr (.reflOld he))
  | assum hc =>
      rcases hsub _ hc with hc | hl
      · exact Or.inr (Or.inr (.assum hc))
      · exact Or.inl (congrArg some hl)
  | deadLe hd => exact Or.inr (Or.inl hd)
  | trans h₁ h₂ ih₁ ih₂ =>
      rcases ih₁ with hm | hd | h₁'
      · rcases LftLe.eq_or_dead_of_not_shorter hns h₂ hm with hb | hd
        · exact Or.inl hb
        · rw [hm] at hd
          exact absurd hα (LftDead.some_iff.mp hd)
      · exact Or.inr (Or.inl hd)
      · rcases ih₂ with hb | hd | h₂'
        · exact Or.inl hb
        · exact Or.inr (Or.inl (hd.leDead h₁))
        · exact Or.inr (Or.inr (.trans h₁' h₂'))

open Classical in
/-- **Adding a live sink lifetime before an extension.** `Γ'` makes `α` live and may
    add constraints ending at `α`; when `α`, fresh for `Γ`, is neither opened nor
    mentioned by the constraints `C`, the extension of `Γ'` keeps every stored
    constraint and every live lifetime of the extension of `Γ`, and makes no other
    lifetime than `α` live. -/
theorem LftCtx.extend_addSink_rel {Γ Γ' : LftCtx} {α : Lifetime} {βs : List Lifetime}
    {C : List LftOptConstraint}
    (hlive : ∀ x, x ∈ Γ'.live ↔ x = α ∨ x ∈ Γ.live)
    (hsub : Γ.constraints ⊆ Γ'.constraints)
    (hsub' : ∀ c ∈ Γ'.constraints, c ∈ Γ.constraints ∨ (c.longer = α ∧ c.shorter ≠ α))
    (hαΓ : α ∉ Γ.live) (hαβ : α ∉ βs)
    (hαC : ∀ c ∈ C, c.shorter ≠ some α ∧ c.longer ≠ some α) :
    (Γ.extend βs C).constraints ⊆ (Γ'.extend βs C).constraints ∧
      (Γ.extend βs C).live ⊆ (Γ'.extend βs C).live ∧
      ∀ x, x ≠ α → x ∉ (Γ.extend βs C).live → x ∉ (Γ'.extend βs C).live := by
  have hliveP : ∀ x, x ∈ (Γ'.extendPre βs C).live ↔ x = α ∨ x ∈ (Γ.extendPre βs C).live := by
    intro x
    rw [LftCtx.mem_extendPre_live, LftCtx.mem_extendPre_live, hlive]
    tauto
  have hαA : α ∉ (Γ.extendPre βs C).live := by
    rw [LftCtx.mem_extendPre_live]
    rintro (h | h)
    · exact hαΓ h
    · exact hαβ h
  have hAB : (Γ.extendPre βs C).constraints ⊆ (Γ'.extendPre βs C).constraints := by
    rintro ⟨u, v⟩ hc
    rcases LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨c, hcC, hu, hv⟩, hul, hvl⟩
    · exact Finset.mem_union_left _ (hsub hc)
    · exact LftCtx.mem_extendPre_constraints_of hcC hu hv ((hliveP u).mpr (Or.inr hul))
        ((hliveP v).mpr (Or.inr hvl))
  have hBA : ∀ c ∈ (Γ'.extendPre βs C).constraints,
      c ∈ (Γ.extendPre βs C).constraints ∨ (c.longer = α ∧ c.shorter ≠ α) := by
    rintro ⟨u, v⟩ hc
    rcases LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨c, hcC, hu, hv⟩, hul, hvl⟩
    · rcases hsub' _ hc with hc | hs
      · exact Or.inl (Finset.mem_union_left _ hc)
      · exact Or.inr hs
    · left
      refine LftCtx.mem_extendPre_constraints_of hcC hu hv ?_ ?_
      · rcases (hliveP u).mp hul with rfl | h
        · exact absurd hu (hαC c hcC).1
        · exact h
      · rcases (hliveP v).mp hvl with rfl | h
        · exact absurd hv (hαC c hcC).2
        · exact h
  have hns : ∀ c ∈ (Γ'.extendPre βs C).constraints, c.shorter ≠ α := by
    intro c hc hs
    rcases hBA c hc with hc | ⟨-, hs'⟩
    · exact hαA (hs ▸ ((Γ.extendPre βs C).liveValid c hc).1)
    · exact hs' hs
  have hαB : LftLive (Γ'.extendPre βs C) α := (hliveP α).mpr (Or.inl rfl)
  have fwd : ∀ {a b : Option Lifetime}, LftLe (Γ.extendPre βs C) a b → a ≠ some α →
      LftLe (Γ'.extendPre βs C) a b := by
    intro a b h ha
    rcases LftLe.dead_or_of_constraints_subset hAB h with hd | h'
    · refine .deadLe ?_
      cases hd with
      | dead hdeq hn =>
          subst hdeq
          exact .dead rfl fun hm => ((hliveP _).mp hm).elim (fun he => ha (congrArg some he)) hn
      | emptyDead hdeq =>
          subst hdeq
          exact (.emptyDead rfl)
    · exact h'
  have bwd : ∀ {a b : Option Lifetime}, LftLe (Γ'.extendPre βs C) a b → b ≠ some α →
      LftLe (Γ.extendPre βs C) a b := by
    intro a b h hb
    rcases LftLe.dead_or_of_constraints_except_sink (fun c hc => (hBA c hc).imp id And.left)
        hns hαB h with he | hd | h'
    · exact absurd he hb
    · refine .deadLe ?_
      cases hd with
      | dead hdeq hn =>
          cases hdeq
          exact .dead rfl fun hm => hn ((hliveP _).mpr (Or.inr hm))
      | emptyDead hdeq =>
          cases hdeq
          exact (.emptyDead rfl)
    · exact h'
  have hK : Γ.extendKilled βs C = Γ'.extendKilled βs C := by
    ext x
    rw [LftCtx.mem_extendKilled, LftCtx.mem_extendKilled]
    constructor
    · rintro ⟨hx, c, hcC, hs, hd⟩
      refine ⟨(hliveP x).mpr (Or.inr hx), c, hcC, hs, ?_⟩
      have hl := (hαC c hcC).2
      generalize c.longer = l at hd hl
      cases hd with
      | dead hdeq hn =>
          subst hdeq
          exact .dead rfl fun hm => ((hliveP _).mp hm).elim (fun he => hl (congrArg some he)) hn
      | emptyDead hdeq =>
          subst hdeq
          exact (.emptyDead rfl)
    · rintro ⟨hx, c, hcC, hs, hd⟩
      have hxα : x ≠ α := fun he => (hαC c hcC).1 (hs.trans (congrArg some he))
      refine ⟨((hliveP x).mp hx).resolve_left hxα, c, hcC, hs, ?_⟩
      generalize c.longer = l at hd
      cases hd with
      | dead hdeq hn =>
          cases hdeq
          exact .dead rfl fun hm => hn ((hliveP _).mpr (Or.inr hm))
      | emptyDead hdeq =>
          cases hdeq
          exact (.emptyDead rfl)
  have hKα : ∀ k ∈ Γ'.extendKilled βs C, some k ≠ some α := by
    intro k hk he
    rw [← hK, LftCtx.mem_extendKilled] at hk
    exact hαA (by injection he with he; exact he ▸ hk.1)
  rw [LftCtx.extend_eq_killSet, LftCtx.extend_eq_killSet, ← hK]
  refine ⟨fun c hc => ?_, fun x hx => ?_, fun x hxα hxn hx => ?_⟩
  · simp only [LftCtx.kill, Finset.mem_filter] at hc ⊢
    refine ⟨hAB hc.1, fun ⟨k, hk, hk'⟩ => hc.2 ⟨k, hk, ?_⟩⟩
    rw [hK] at hk
    rcases hk' with h' | h'
    · exact Or.inl (bwd h' (hKα k hk))
    · exact Or.inr (bwd h' (hKα k hk))
  · simp only [LftCtx.kill, Finset.mem_filter] at hx ⊢
    refine ⟨(hliveP x).mpr (Or.inr hx.1), fun ⟨k, hk, hk'⟩ => hx.2 ⟨k, hk, ?_⟩⟩
    rw [hK] at hk
    exact bwd hk' (hKα k hk)
  · simp only [LftCtx.kill, Finset.mem_filter, not_and, not_not] at hxn hx
    have hxA := ((hliveP x).mp hx.1).resolve_left hxα
    obtain ⟨k, hk, hle⟩ := hxn hxA
    exact hx.2 ⟨k, hk, fwd hle (fun he => hxα (Option.some.inj he))⟩

open Classical in
/-- **Forgettability survives adding a live sink lifetime before an extension.**
    `Γ'` makes `α` live and may add constraints ending at `α`; `α`, fresh for `Γ`, not
    opened, absent from the constraints `C` and from `τ`, is a sink of `Γ'`, which only
    adds orderings whose upper end is `α`. -/
theorem Forgettable.extend_addSink {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {α : Lifetime} {βs : List Lifetime} {C : List LftOptConstraint}
    {inside : Bool} {τ : Ty}
    (hlive : ∀ x, x ∈ Γ'.live ↔ x = α ∨ x ∈ Γ.live)
    (hsub : Γ.constraints ⊆ Γ'.constraints)
    (hsub' : ∀ c ∈ Γ'.constraints, c ∈ Γ.constraints ∨ (c.longer = α ∧ c.shorter ≠ α))
    (hαΓ : α ∉ Γ.live) (hαβ : α ∉ βs)
    (hαC : ∀ c ∈ C, c.shorter ≠ some α ∧ c.longer ≠ some α)
    (hτα : α ∉ τ.lifetimes) (hw : τ.WellFormedL D Δ) (hc : τ.Closed)
    (h : Forgettable D Δ (Γ.extend βs C) ∅ inside τ) :
    Forgettable D Δ (Γ'.extend βs C) ∅ inside τ := by
  obtain ⟨hcon, -, hdead⟩ := LftCtx.extend_addSink_rel hlive hsub hsub' hαΓ hαβ hαC
  refine Forgettable.keep hD (F := (Γ.extend βs C).live ∪ τ.lifetimes)
    Finset.subset_union_left hcon (fun x hx hxn => hdead x ?_ hxn)
    (fun β hβ => by simp at hβ) Finset.subset_union_right hw hc h
  rintro rfl
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases LftCtx.mem_extendPre_live.mp
      (Finset.mem_filter.mp (show x ∈ ((Γ.extendPre βs C).kill _).live from hx)).1 with h | h
    · exact hαΓ h
    · exact hαβ h
  · exact hτα hx

/-- **Forgettability survives a change of context below a fresh lifetime.** If `A'`
    keeps the stored constraints and the live lifetimes of `A`, and keeps dead the
    lifetimes of `F` dead in `A`, then the forgettability of a type over `F` carries
    over from `A` to `A'` with a lifetime `γ` placed below their live lifetimes. -/
theorem Forgettable.freshBelow_keep {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {A A' : LftCtx} {γ : Lifetime} {F : Finset Lifetime} {inside : Bool} {τ : Ty}
    (hF : A.live ⊆ F) (hcon : A.constraints ⊆ A'.constraints) (hlive : A.live ⊆ A'.live)
    (hdead : ∀ x ∈ F, x ∉ A.live → x ∉ A'.live) (hτ : τ.lifetimes ⊆ F)
    (hw : τ.WellFormedL D Δ) (hc : τ.Closed)
    (h : Forgettable D Δ (A.freshBelow γ) ∅ inside τ) :
    Forgettable D Δ (A'.freshBelow γ) ∅ inside τ := by
  refine Forgettable.keep hD (F := insert γ F) ?_ ?_ ?_ (fun β hβ => by simp at hβ) ?_ hw hc h
  · intro x hx
    change x ∈ insert γ A.live at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hF hx)
  · intro c hc
    change c ∈ A.constraints ∪ A.live.image _ at hc
    change c ∈ A'.constraints ∪ A'.live.image _
    rcases Finset.mem_union.mp hc with hc | hc
    · exact Finset.mem_union_left _ (hcon hc)
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hlive hl, rfl⟩)
  · intro x hx hxA hxA'
    change x ∉ insert γ A.live at hxA
    change x ∈ insert γ A'.live at hxA'
    rcases Finset.mem_insert.mp hxA' with rfl | hxA'
    · exact hxA (Finset.mem_insert_self _ _)
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hxA (Finset.mem_insert_self _ _)
      · exact hdead x hx (fun h => hxA (Finset.mem_insert_of_mem h)) hxA'
  · exact fun x hx => Finset.mem_insert_of_mem (hτ hx)

open Classical in
/-- A lifetime neither live nor opened is not live after an extension. -/
theorem LftCtx.not_mem_extend_live {Γ : LftCtx} {βs : List Lifetime} {C : List LftOptConstraint}
    {x : Lifetime} (hx : x ∉ Γ.live) (hxβ : x ∉ βs) : x ∉ (Γ.extend βs C).live := by
  rw [LftCtx.extend_eq_killSet]
  intro hm
  rcases LftCtx.mem_extendPre_live.mp (Finset.mem_filter.mp hm).1 with h | h
  · exact hx h
  · exact hxβ h

/-- **Forgettability survives placing a fresh lifetime below the live ones.** -/
theorem Forgettable.freshBelow {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {A : LftCtx} {γ : Lifetime} {inside : Bool} {τ : Ty}
    (hγ : γ ∉ A.live) (hγτ : γ ∉ τ.lifetimes) (hw : τ.WellFormedL D Δ) (hc : τ.Closed)
    (h : Forgettable D Δ A ∅ inside τ) :
    Forgettable D Δ (A.freshBelow γ) ∅ inside τ := by
  refine Forgettable.keep hD (F := A.live ∪ τ.lifetimes) Finset.subset_union_left
    (fun c hc => Finset.mem_union_left _ hc) (fun x hx hxA hxA' => ?_)
    (fun β hβ => by simp at hβ) Finset.subset_union_right hw hc h
  change x ∈ insert γ A.live at hxA'
  rcases Finset.mem_insert.mp hxA' with rfl | hxA'
  · rcases Finset.mem_union.mp hx with hx | hx
    · exact hγ hx
    · exact hγτ hx
  · exact hxA hxA'

/-- **Forgettability in an extended context, re-opened away from given lifetimes.**
    The lifetimes opened by the extension are chosen afresh, also avoiding `Z`. -/
theorem Forgettable.extend_rechoose {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {n : Nat} {C : List LftVarConstraint} {X : Finset Lifetime} (Z : Finset Lifetime)
    {inside : Bool} {τ : Ty} {βs : List Lifetime}
    (hτX : ∀ x ∈ τ.fullLifetimes, x ∈ X) (hCX : ∀ x ∈ LftVarConstraint.lifetimes C, x ∈ X)
    (hfr : Fresh n βs (Γ.lifetimes ∪ X))
    (h : Forgettable D Δ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C)) ∅ inside τ) :
    ∃ βs', Fresh n βs' (Γ.lifetimes ∪ X ∪ Z) ∧
      Forgettable D Δ (Γ.extend βs' (LftVarConstraint.openFree (βs'.map some) C)) ∅ inside τ := by
  obtain ⟨βs', ρ, hfr', hmap, hfix, -, -⟩ :=
    Fresh.exists_swap (Y := Γ.lifetimes ∪ X ∪ Z) hfr
  have hfixΓ : ∀ x ∈ Γ.lifetimes, ρ x = x := fun x hx => hfix x (Finset.mem_union_left _ hx)
  have hfixX : ∀ x ∈ X, ρ x = x := fun x hx => hfix x (Finset.mem_union_right _ hx)
  have hρ := Forgettable.substLifetimesR ρ h
  rw [LftCtx.extend_substLifetimesR, LftVarConstraint.substLifetimes_openFree, hmap,
    LftVarConstraint.substLifetimes_eq_self (fun x hx => hfixX x (hCX x hx)),
    show LftCtx.substLifetimes ρ Γ = Γ from LftCtx.substLifetimes_eq_self ρ hfixΓ,
    Ty.substLifetimes_eq_self (fun x hx => hfixX x (hτX x hx)), Finset.image_empty] at hρ
  exact ⟨βs', hfr', hρ⟩

/-- Renaming commutes with placing a fresh lifetime below the live ones. -/
theorem LftCtx.substLifetimes_freshBelow_comm (ρ : Lifetime → Lifetime) (A : LftCtx)
    (γ : Lifetime) :
    LftCtx.substLifetimes ρ (A.freshBelow γ) = (LftCtx.substLifetimes ρ A).freshBelow (ρ γ) := by
  refine LftCtx.ext ?_ rfl ?_
  · change (insert γ A.live).image ρ = insert (ρ γ) (A.live.image ρ)
    rw [Finset.image_insert]
  · change (A.constraints ∪ A.live.image (fun l => (⟨γ, l⟩ : LftConstraint))).image
        (LftConstraint.substLifetimes ρ) =
      A.constraints.image (LftConstraint.substLifetimes ρ) ∪
        (A.live.image ρ).image (fun l => (⟨ρ γ, l⟩ : LftConstraint))
    rw [Finset.image_union, Finset.image_image, Finset.image_image]
    rfl

/-- **Re-choosing the opened lifetimes below a fresh lifetime.** The variant of
    `Forgettable.extend_rechoose` for the context of the γ-clause of the LLBCα
    function-pointer invariant: the extension, then `γ` placed below its live
    lifetimes. -/
theorem Forgettable.extend_freshBelow_rechoose {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Lifetime} {n : Nat} {C : List LftVarConstraint} {X : Finset Lifetime}
    (Z : Finset Lifetime) {inside : Bool} {τ : Ty} {βs : List Lifetime}
    (hτX : ∀ x ∈ τ.fullLifetimes, x ∈ X) (hCX : ∀ x ∈ LftVarConstraint.lifetimes C, x ∈ X)
    (hfr : Fresh n βs (Γ.lifetimes ∪ {γ} ∪ X))
    (h : Forgettable D Δ
      ((Γ.extend βs (LftVarConstraint.openFree (βs.map some) C)).freshBelow γ) ∅ inside τ) :
    ∃ βs', Fresh n βs' (Γ.lifetimes ∪ {γ} ∪ X ∪ Z) ∧
      Forgettable D Δ
        ((Γ.extend βs' (LftVarConstraint.openFree (βs'.map some) C)).freshBelow γ) ∅ inside τ := by
  obtain ⟨βs', ρ, hfr', hmap, hfix, -, -⟩ :=
    Fresh.exists_swap (Y := Γ.lifetimes ∪ {γ} ∪ X ∪ Z) hfr
  have hfixΓ : ∀ x ∈ Γ.lifetimes, ρ x = x := fun x hx =>
    hfix x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hfixγ : ρ γ = γ :=
    hfix γ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self γ)))
  have hfixX : ∀ x ∈ X, ρ x = x := fun x hx => hfix x (Finset.mem_union_right _ hx)
  have hρ := Forgettable.substLifetimesR ρ h
  rw [LftCtx.substLifetimes_freshBelow_comm, LftCtx.extend_substLifetimesR,
    LftVarConstraint.substLifetimes_openFree, hmap,
    LftVarConstraint.substLifetimes_eq_self (fun x hx => hfixX x (hCX x hx)),
    show LftCtx.substLifetimes ρ Γ = Γ from LftCtx.substLifetimes_eq_self ρ hfixΓ, hfixγ,
    Ty.substLifetimes_eq_self (fun x hx => hfixX x (hτX x hx)), Finset.image_empty] at hρ
  exact ⟨βs', hfr', hρ⟩

end BorrowCheck.BC

end
