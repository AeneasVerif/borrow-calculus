module

public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.BC.Proofs.SigRename

@[expose] public section

/-!
# Forgettability under a fresh lifetime placed below the live ones

A lifetime `γ` fresh for `Γ` and absent from the opened constraints `C` does not
interact with the extension `Γ.extend βs C`: placing `γ` below every live lifetime
of `Γ` (`LftCtx.freshBelow`) before extending only adds orderings whose lower end is
`γ`. Forgettability of a type not mentioning `γ` therefore carries over from
`Γ.extend βs C` to `(Γ.freshBelow γ).extend βs C` (`Forgettable.extend_freshBelow`).
-/

namespace BorrowCheck.BC

/-- The lifetimes of a context are its live lifetimes: frozen lifetimes and the
    endpoints of the constraints are live. -/
theorem LftCtx.mem_lifetimes_iff_live (Γ : LftCtx) {x : Lifetime} :
    x ∈ Γ.lifetimes ↔ x ∈ Γ.live := by
  simp only [LftCtx.lifetimes, LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ((h | h) | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact h
    · exact Γ.frozenLive h
    · exact (Γ.liveValid c hc).1
    · exact (Γ.liveValid c hc).2
  · exact fun h => Or.inl (Or.inl h)

/-- A type avoids a lifetime exactly when every one of its inspected lifetimes
    differs from it (`Value.lifetimes` and `Value.LftsSat` inspect the same
    positions). -/
theorem Value.lftsSat_ne_free_iff {a : Lifetime} :
    ∀ τ : Value, τ.LftsSat (· ≠ some (.free a)) ↔ a ∉ τ.lifetimes := by
  have hv : ∀ x : Option LftVar, x ≠ some (.free a) ↔ a ∉ LftVar.freeLifetimes x := by
    rintro (_ | (b | b))
    · simp [LftVar.freeLifetimes, LftVar.toFree?]
    · simp [LftVar.freeLifetimes, LftVar.toFree?, eq_comm]
    · simp [LftVar.freeLifetimes, LftVar.toFree?]
  have hl : ∀ τs : List Value, (∀ τ ∈ τs, τ.LftsSat (· ≠ some (.free a)) ↔ a ∉ τ.lifetimes) →
      (Values.LftsSat (· ≠ some (.free a)) τs ↔
        a ∉ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅) := by
    intro τs ih
    rw [Values.lftsSat_iff, Values.mem_foldl_lifetimes_iff]
    simp only [Finset.notMem_empty, false_or, not_exists, not_and]
    exact ⟨fun h τ hτ => (ih τ hτ).mp (h τ hτ), fun h τ hτ => (ih τ hτ).mpr (h τ hτ)⟩
  intro τ
  induction τ using Value.induct with
  | lit l => simp [Value.LftsSat, Value.lifetimes]
  | var x => simp [Value.LftsSat, Value.lifetimes]
  | symbolic s l => simp [Value.LftsSat, Value.lifetimes]
  | bot τ _ => simp [Value.LftsSat, Value.lifetimes]
  | tuple τs ih => simp only [Value.LftsSat, Value.lifetimes]; exact hl τs ih
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.LftsSat, Value.lifetimes, Finset.mem_union, not_or, hv α, ihp, ihc,
        and_assoc]
  | shrBorrow α τ ih =>
      simp only [Value.LftsSat, Value.lifetimes, Finset.mem_union, not_or, hv α, ih]
  | mutLoan α τ ih =>
      simp only [Value.LftsSat, Value.lifetimes, Finset.mem_union, not_or, hv α, ih]
  | shrLoan α τ ih =>
      simp only [Value.LftsSat, Value.lifetimes, Finset.mem_union, not_or, hv α, ih]
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Value.LftsSat, Value.lifetimes, Finset.mem_union, not_or, hv α, hv β, ihp, ihf]
      tauto
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Value.LftsSat, Value.lifetimes, Finset.mem_union, not_or, hv α, hv β, ihp, ihc,
        ihf]
      tauto
  | box τ ih => simp only [Value.LftsSat, Value.lifetimes, ih]
  | adt T αs τs ih =>
      simp only [Value.LftsSat, Value.lifetimes, Finset.mem_union, not_or, hl τs ih]
      refine and_congr_left' ⟨fun h hm => ?_, fun h x hx => (hv x).mpr fun hm => h ?_⟩
      · simp only [List.mem_toFinset, List.mem_flatMap] at hm
        obtain ⟨x, hx, hm⟩ := hm
        exact (hv x).mp (h x hx) (by simpa [LftVar.freeLifetimes] using hm)
      · simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨x, hx, by simpa [LftVar.freeLifetimes] using hm⟩
  | cons T n τs υs _ ihυ => simp only [Value.LftsSat, Value.lifetimes]; exact hl υs ihυ
  | fnPtr n C τs τ ih ihτ =>
      have hC : (∀ x ∈ LftVarConstraint.lifetimes C, some (LftVar.free x) ≠ some (.free a)) ↔
          a ∉ LftVarConstraint.lifetimes C := by
        refine ⟨fun h hm => h a hm rfl, fun h x hx he => ?_⟩
        injection he with he
        injection he with he
        exact h (he ▸ hx)
      simp only [Value.LftsSat, Value.lifetimes]
      rw [hl τs ih, ihτ, hC]
      simp only [Finset.mem_union, not_or, and_assoc]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.LftsSat, Value.lifetimes, Finset.mem_union, not_or, ih₀, ih₁]

/-- Below a lifetime at which no stored constraint ends, only itself and dead
    lifetimes lie. -/
theorem LftLe.eq_or_dead_of_not_longer {Γ : LftCtx} {γ : Lifetime}
    (hγ : ∀ c ∈ Γ.constraints, c.longer ≠ γ) {a b : Option Lifetime} (h : LftLe Γ a b) :
    b = some γ → a = some γ ∨ LftDead Γ a := by
  induction h with
  | refl he => intro hb; exact Or.inl (he.trans hb)
  | assum hc =>
      intro hb
      injection hb with hb
      exact absurd hb (hγ _ hc)
  | trans h₁ _ ih₁ ih₂ =>
      intro hb
      rcases ih₂ hb with hm | hd
      · exact ih₁ hm
      · exact Or.inr (hd.leDead h₁)
  | deadLe hd => intro _; exact Or.inr hd

/-- An ordering survives dropping the stored constraints whose shorter end is `γ`,
    a lifetime at which no stored constraint ends, unless its lower end is `γ` or
    dead. -/
theorem LftLe.dead_or_of_constraints_except {Γ Γ' : LftCtx} {γ : Lifetime}
    (hsub : ∀ c ∈ Γ'.constraints, c ∈ Γ.constraints ∨ c.shorter = γ)
    (hnl : ∀ c ∈ Γ'.constraints, c.longer ≠ γ)
    {a b : Option Lifetime} (h : LftLe Γ' a b) :
    a = some γ ∨ LftDead Γ' a ∨ LftLe Γ a b := by
  induction h with
  | refl he => exact Or.inr (Or.inr (.refl he))
  | assum hc =>
      rcases hsub _ hc with hc | hs
      · exact Or.inr (Or.inr (.assum hc))
      · exact Or.inl (congrArg some hs)
  | deadLe hd => exact Or.inr (Or.inl hd)
  | trans h₁ _ ih₁ ih₂ =>
      rcases ih₁ with ha | hd | h₁'
      · exact Or.inl ha
      · exact Or.inr (Or.inl hd)
      · rcases ih₂ with hm | hd | h₂'
        · exact (LftLe.eq_or_dead_of_not_longer hnl h₁ hm).imp id Or.inl
        · exact Or.inr (Or.inl (hd.leDead h₁))
        · exact Or.inr (Or.inr (.trans h₁' h₂'))

open Classical in
/-- **Forgettability survives placing a fresh lifetime below the live ones before
    an extension.** `γ`, fresh for `Γ`, not opened, absent from the constraints `C`
    and from `τ`, only adds orderings whose lower end is `γ`. -/
theorem Forgettable.extend_freshBelow {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {γ : Lifetime} {βs : List Lifetime} {C : List LftOptConstraint}
    {inside : Bool} {τ : Value}
    (hγΓ : γ ∉ Γ.live) (hγβ : γ ∉ βs)
    (hγC : ∀ c ∈ C, c.shorter ≠ some γ ∧ c.longer ≠ some γ)
    (hτγ : γ ∉ τ.lifetimes) (hw : τ.WellFormedL D Δ) (hc : τ.Closed)
    (h : Forgettable D Δ (Γ.extend βs C) ∅ inside τ) :
    Forgettable D Δ ((Γ.freshBelow γ).extend βs C) ∅ inside τ := by
  have hlive : ∀ x, x ∈ ((Γ.freshBelow γ).extendPre βs C).live ↔
      x = γ ∨ x ∈ (Γ.extendPre βs C).live := by
    intro x
    rw [LftCtx.mem_extendPre_live, LftCtx.mem_extendPre_live]
    change x ∈ insert γ Γ.live ∨ x ∈ βs ↔ _
    rw [Finset.mem_insert]
    tauto
  have hγA : γ ∉ (Γ.extendPre βs C).live := by
    rw [LftCtx.mem_extendPre_live]
    rintro (h | h)
    · exact hγΓ h
    · exact hγβ h
  have hAB : (Γ.extendPre βs C).constraints ⊆ ((Γ.freshBelow γ).extendPre βs C).constraints := by
    rintro ⟨u, v⟩ hc
    rcases LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨c, hcC, hu, hv⟩, hul, hvl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
    · exact LftCtx.mem_extendPre_constraints_of hcC hu hv ((hlive u).mpr (Or.inr hul))
        ((hlive v).mpr (Or.inr hvl))
  have hBA : ∀ c ∈ ((Γ.freshBelow γ).extendPre βs C).constraints,
      c ∈ (Γ.extendPre βs C).constraints ∨ c.shorter = γ := by
    rintro ⟨u, v⟩ hc
    rcases LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨c, hcC, hu, hv⟩, hul, hvl⟩
    · rcases Finset.mem_union.mp hc with hc | hc
      · exact Or.inl (Finset.mem_union_left _ hc)
      · obtain ⟨l, -, he⟩ := Finset.mem_image.mp hc
        cases he
        exact Or.inr rfl
    · left
      refine LftCtx.mem_extendPre_constraints_of hcC hu hv ?_ ?_
      · rcases (hlive u).mp hul with rfl | h
        · exact absurd hu (hγC c hcC).1
        · exact h
      · rcases (hlive v).mp hvl with rfl | h
        · exact absurd hv (hγC c hcC).2
        · exact h
  have hnl : ∀ c ∈ ((Γ.freshBelow γ).extendPre βs C).constraints, c.longer ≠ γ := by
    rintro ⟨u, v⟩ hc hv'
    change v = γ at hv'
    subst hv'
    rcases LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨c, hcC, -, hv⟩, -, -⟩
    · rcases Finset.mem_union.mp hc with hc | hc
      · exact hγΓ (Γ.liveValid _ hc).2
      · obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hc
        injection he with _ he
        exact hγΓ (he ▸ hl)
    · exact (hγC c hcC).2 hv
  have fwd : ∀ {a b : Option Lifetime}, LftLe (Γ.extendPre βs C) a b → a ≠ some γ →
      LftLe ((Γ.freshBelow γ).extendPre βs C) a b := by
    intro a b h ha
    rcases LftLe.dead_or_of_constraints_subset hAB h with hd | h'
    · refine .deadLe ?_
      cases hd with
      | mem hn =>
          exact .mem fun hm => ((hlive _).mp hm).elim (fun he => ha (congrArg some he)) hn
      | empty => exact .empty
    · exact h'
  have bwd : ∀ {a b : Option Lifetime}, LftLe ((Γ.freshBelow γ).extendPre βs C) a b →
      a ≠ some γ → LftLe (Γ.extendPre βs C) a b := by
    intro a b h ha
    rcases LftLe.dead_or_of_constraints_except hBA hnl h with he | hd | h'
    · exact absurd he ha
    · refine .deadLe ?_
      cases hd with
      | mem hn => exact .mem fun hm => hn ((hlive _).mpr (Or.inr hm))
      | empty => exact .empty
    · exact h'
  have hK : Γ.extendKilled βs C = (Γ.freshBelow γ).extendKilled βs C := by
    ext x
    rw [LftCtx.mem_extendKilled, LftCtx.mem_extendKilled]
    constructor
    · rintro ⟨hx, c, hcC, hs, hd⟩
      refine ⟨(hlive x).mpr (Or.inr hx), c, hcC, hs, ?_⟩
      have hl := (hγC c hcC).2
      generalize c.longer = l at hd hl
      cases hd with
      | mem hn =>
          exact .mem fun hm => ((hlive _).mp hm).elim (fun he => hl (congrArg some he)) hn
      | empty => exact .empty
    · rintro ⟨hx, c, hcC, hs, hd⟩
      have hxγ : x ≠ γ := fun he => (hγC c hcC).1 (hs.trans (congrArg some he))
      refine ⟨((hlive x).mp hx).resolve_left hxγ, c, hcC, hs, ?_⟩
      generalize c.longer = l at hd
      cases hd with
      | mem hn => exact .mem fun hm => hn ((hlive _).mpr (Or.inr hm))
      | empty => exact .empty
  rw [LftCtx.extend_eq_killSet] at h ⊢
  rw [hK] at h
  refine Forgettable.keep hD (F := (((Γ.extendPre βs C)).killSet
      ((Γ.freshBelow γ).extendKilled βs C)).live ∪ τ.lifetimes)
    Finset.subset_union_left (fun c hc => ?_) (fun x hx hxn => ?_)
    (fun β hβ => by simp at hβ) Finset.subset_union_right hw hc h
  · simp only [LftCtx.killSet, Finset.mem_filter] at hc ⊢
    have hs := (Γ.extendPre βs C).liveValid c hc.1
    have hsγ : some c.shorter ≠ some γ := fun he => hγA (by injection he with he; exact he ▸ hs.1)
    have hlγ : some c.longer ≠ some γ := fun he => hγA (by injection he with he; exact he ▸ hs.2)
    refine ⟨hAB hc.1, fun ⟨k, hk, hk'⟩ => hc.2 ⟨k, hk, ?_⟩⟩
    rcases hk' with h' | h'
    · exact Or.inl (bwd h' hsγ)
    · exact Or.inr (bwd h' hlγ)
  · have hxγ : x ≠ γ := by
      rintro rfl
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hγA (Finset.mem_filter.mp hx).1
      · exact hτγ hx
    simp only [LftCtx.killSet, Finset.mem_filter, not_and, not_not] at hxn ⊢
    intro hxB
    have hxA := ((hlive x).mp hxB).resolve_left hxγ
    obtain ⟨k, hk, hle⟩ := hxn hxA
    exact ⟨k, hk, fwd hle (fun he => hxγ (Option.some.inj he))⟩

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
  | refl he => exact Or.inr (Or.inr (.refl he))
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
/-- **Forgettability survives adding a live sink lifetime before an extension.**
    `Γ'` makes `α` live and may add constraints ending at `α`; `α`, fresh for `Γ`, not
    opened, absent from the constraints `C` and from `τ`, is a sink of `Γ'`, which only
    adds orderings whose upper end is `α`. -/
theorem Forgettable.extend_addSink {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {α : Lifetime} {βs : List Lifetime} {C : List LftOptConstraint}
    {inside : Bool} {τ : Value}
    (hlive : ∀ x, x ∈ Γ'.live ↔ x = α ∨ x ∈ Γ.live)
    (hsub : Γ.constraints ⊆ Γ'.constraints)
    (hsub' : ∀ c ∈ Γ'.constraints, c ∈ Γ.constraints ∨ (c.longer = α ∧ c.shorter ≠ α))
    (hαΓ : α ∉ Γ.live) (hαβ : α ∉ βs)
    (hαC : ∀ c ∈ C, c.shorter ≠ some α ∧ c.longer ≠ some α)
    (hτα : α ∉ τ.lifetimes) (hw : τ.WellFormedL D Δ) (hc : τ.Closed)
    (h : Forgettable D Δ (Γ.extend βs C) ∅ inside τ) :
    Forgettable D Δ (Γ'.extend βs C) ∅ inside τ := by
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
      | mem hn =>
          exact .mem fun hm => ((hliveP _).mp hm).elim (fun he => ha (congrArg some he)) hn
      | empty => exact .empty
    · exact h'
  have bwd : ∀ {a b : Option Lifetime}, LftLe (Γ'.extendPre βs C) a b → b ≠ some α →
      LftLe (Γ.extendPre βs C) a b := by
    intro a b h hb
    rcases LftLe.dead_or_of_constraints_except_sink (fun c hc => (hBA c hc).imp id And.left)
        hns hαB h with he | hd | h'
    · exact absurd he hb
    · refine .deadLe ?_
      cases hd with
      | mem hn => exact .mem fun hm => hn ((hliveP _).mpr (Or.inr hm))
      | empty => exact .empty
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
      | mem hn =>
          exact .mem fun hm => ((hliveP _).mp hm).elim (fun he => hl (congrArg some he)) hn
      | empty => exact .empty
    · rintro ⟨hx, c, hcC, hs, hd⟩
      have hxα : x ≠ α := fun he => (hαC c hcC).1 (hs.trans (congrArg some he))
      refine ⟨((hliveP x).mp hx).resolve_left hxα, c, hcC, hs, ?_⟩
      generalize c.longer = l at hd
      cases hd with
      | mem hn => exact .mem fun hm => hn ((hliveP _).mpr (Or.inr hm))
      | empty => exact .empty
  have hKα : ∀ k ∈ Γ'.extendKilled βs C, some k ≠ some α := by
    intro k hk he
    rw [← hK, LftCtx.mem_extendKilled] at hk
    exact hαA (by injection he with he; exact he ▸ hk.1)
  rw [LftCtx.extend_eq_killSet] at h ⊢
  rw [hK] at h
  refine Forgettable.keep hD (F := ((Γ.extendPre βs C).killSet
      (Γ'.extendKilled βs C)).live ∪ τ.lifetimes)
    Finset.subset_union_left (fun c hc => ?_) (fun x hx hxn => ?_)
    (fun β hβ => by simp at hβ) Finset.subset_union_right hw hc h
  · simp only [LftCtx.killSet, Finset.mem_filter] at hc ⊢
    refine ⟨hAB hc.1, fun ⟨k, hk, hk'⟩ => hc.2 ⟨k, hk, ?_⟩⟩
    rcases hk' with h' | h'
    · exact Or.inl (bwd h' (hKα k hk))
    · exact Or.inr (bwd h' (hKα k hk))
  · have hxα : x ≠ α := by
      rintro rfl
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hαA (Finset.mem_filter.mp hx).1
      · exact hτα hx
    simp only [LftCtx.killSet, Finset.mem_filter, not_and, not_not] at hxn ⊢
    intro hxB
    have hxA := ((hliveP x).mp hxB).resolve_left hxα
    obtain ⟨k, hk, hle⟩ := hxn hxA
    exact ⟨k, hk, fwd hle (fun he => hxα (Option.some.inj he))⟩

/-- **Forgettability in an extended context, re-opened away from given lifetimes.**
    The lifetimes opened by the extension are chosen afresh, also avoiding `Z`. -/
theorem Forgettable.extend_rechoose {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {n : Nat} {C : List LftVarConstraint} {X : Finset Lifetime} (Z : Finset Lifetime)
    {inside : Bool} {τ : Value} {βs : List Lifetime}
    (hτX : ∀ x ∈ τ.allLifetimes, x ∈ X) (hCX : ∀ x ∈ LftVarConstraint.lifetimes C, x ∈ X)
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
    Value.substLifetimes_eq_self (fun x hx => hfixX x (hτX x hx)), Finset.image_empty] at hρ
  exact ⟨βs', hfr', hρ⟩

end BorrowCheck.BC

end
