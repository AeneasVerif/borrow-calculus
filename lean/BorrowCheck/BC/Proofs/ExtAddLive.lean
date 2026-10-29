/-
  BorrowCheck.BC.Proofs.ExtAddLive — extended subtyping and extended forgettability survive
  adding a fresh live lifetime to the context.

  `LftCtx.AddLiveAbove α Γ Γ'`: `Γ'` is `Γ` with the lifetime `α`, absent from `Γ`, made live,
  possibly above other lifetimes (the shape reached from `Γ.addLive α` by the context operations
  of the rules: `freshBelow` places its fresh lifetime below `α` too). `ExtLftCtx.AddLive` lifts
  it to extended contexts with the same bindable and consumed lifetimes.

  The main result `ExtSubtype.addLive_all` is a mutual induction whose motive quantifies over
  the fresh lifetime and the target context. ExtSubtype-Trans may choose a middle type
  mentioning `α`, and ExtSubtype-FnPtr may choose `α` as one of its fresh lifetimes; both cases
  apply the induction hypothesis at another fresh lifetime `ε` in the renamed target
  `swap(α, ε)(Γ')`, then rename back along `swap(α, ε)` (`ExtSubtype.substLifetimes`).
  The endpoints avoid `α` in all their lifetimes (`Value.allLifetimes`, layout annotations
  included), which makes the renaming fix them. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtRename
public import BorrowCheck.BC.Proofs.ReplaceDeadLifetimes
public import BorrowCheck.BC.Proofs.HR.LayoutRename

@[expose] public section

namespace BorrowCheck.BC

/-! ### Adding a fresh live lifetime to a lifetime context -/

/-- `Γ'` is `Γ` with the lifetime `α`, absent from `Γ`, made live, possibly above other
    lifetimes: the constraints of `Γ'` are those of `Γ` and constraints `β ≤ α` with `β ≠ α`.
    Proof-only. -/
def LftCtx.AddLiveAbove (α : Lifetime) (Γ Γ' : LftCtx) : Prop :=
  α ∉ Γ.lifetimes ∧ Γ'.live = insert α Γ.live ∧ Γ'.frozen = Γ.frozen ∧
    Γ.constraints ⊆ Γ'.constraints ∧
    ∀ c ∈ Γ'.constraints, c ∈ Γ.constraints ∨ (c.longer = α ∧ c.shorter ≠ α)

namespace LftCtx.AddLiveAbove

variable {α : Lifetime} {Γ Γ' : LftCtx}

theorem not_live (h : Γ.AddLiveAbove α Γ') : α ∉ Γ.live := fun hl =>
  h.1 (by simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl))

theorem not_frozen (h : Γ.AddLiveAbove α Γ') : α ∉ Γ.frozen := fun hl =>
  h.1 (by simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inr hl))

theorem not_mem_constraint (h : Γ.AddLiveAbove α Γ') {c : LftConstraint}
    (hc : c ∈ Γ.constraints) : c.shorter ≠ α ∧ c.longer ≠ α := by
  refine ⟨fun he => h.1 ?_, fun he => h.1 ?_⟩
  · simp only [LftCtx.lifetimes, LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inl ⟨c, hc, he⟩)
  · simp only [LftCtx.lifetimes, LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inr ⟨c, hc, he⟩)

theorem live_iff (h : Γ.AddLiveAbove α Γ') (x : Lifetime) :
    x ∈ Γ'.live ↔ x = α ∨ x ∈ Γ.live := by
  rw [h.2.1, Finset.mem_insert]

theorem alpha_live (h : Γ.AddLiveAbove α Γ') : α ∈ Γ'.live :=
  (h.live_iff α).mpr (Or.inl rfl)

theorem live_of (h : Γ.AddLiveAbove α Γ') {x : Lifetime} (hx : x ∈ Γ.live) : x ∈ Γ'.live :=
  (h.live_iff x).mpr (Or.inr hx)

theorem dead_iff (h : Γ.AddLiveAbove α Γ') {a : Option Lifetime} (ha : a ≠ some α) :
    LftDead Γ' a ↔ LftDead Γ a := by
  rcases a with _ | a
  · exact ⟨fun _ => .empty, fun _ => .empty⟩
  · have hne : a ≠ α := fun he => ha (he ▸ rfl)
    constructor
    · intro hd
      cases hd with
      | mem hn => exact .mem (fun hl => hn (h.live_of hl))
    · intro hd
      cases hd with
      | mem hn => exact .mem (fun hl => ((h.live_iff a).mp hl).elim hne hn)

/-- In `Γ`, only `α` itself and the dead lifetimes are below the (dead) `α`. -/
theorem le_alpha (h : Γ.AddLiveAbove α Γ') {a : Option Lifetime} (hle : LftLe Γ a (some α)) :
    a = some α ∨ LftDead Γ a := by
  have key : ∀ {a b : Option Lifetime}, LftLe Γ a b → b = some α →
      a = some α ∨ LftDead Γ a := by
    intro a b hle
    induction hle with
    | refl he => intro hb; exact Or.inl (he.trans hb)
    | assum hc =>
        intro hb
        have hl := (Γ.liveValid _ hc).2
        simp only [Option.some.injEq] at hb
        subst hb
        exact absurd hl h.not_live
    | trans h₁ _ ih₁ ih₂ =>
        intro hb
        rcases ih₂ hb with hc | hc
        · exact ih₁ hc
        · exact Or.inr (hc.leDead h₁)
    | deadLe hd => intro _; exact Or.inr hd
  exact key hle rfl

/-- In `Γ'`, the live `α` is below nothing but itself. -/
theorem alpha_le (h : Γ.AddLiveAbove α Γ') {b : Option Lifetime}
    (hle : LftLe Γ' (some α) b) : b = some α := by
  have key : ∀ {a b : Option Lifetime}, LftLe Γ' a b → a = some α → b = some α := by
    intro a b hle
    induction hle with
    | refl he => intro ha; exact he.symm.trans ha
    | assum hc =>
        intro ha
        simp only [Option.some.injEq] at ha
        subst ha
        rcases h.2.2.2.2 _ hc with hc | ⟨hl, -⟩
        · exact absurd rfl (h.not_mem_constraint hc).1
        · simp only at hl
          rw [hl]
    | trans _ _ ih₁ ih₂ => intro ha; exact ih₂ (ih₁ ha)
    | deadLe hd =>
        intro ha
        subst ha
        cases hd with
        | mem hn => exact absurd h.alpha_live hn
  exact key hle rfl

/-- Orderings of `Γ` from a lifetime other than `α` hold in `Γ'`. -/
theorem lftLe_of (h : Γ.AddLiveAbove α Γ') {a b : Option Lifetime} (hle : LftLe Γ a b)
    (ha : a ≠ some α) : LftLe Γ' a b := by
  revert ha
  induction hle with
  | refl he => intro _; exact .refl he
  | assum hc => intro _; exact .assum (h.2.2.2.1 hc)
  | @trans a c b h₁ _ ih₁ ih₂ =>
      intro ha
      by_cases hc : c = some α
      · subst hc
        rcases h.le_alpha h₁ with he | hd
        · exact absurd he ha
        · exact .deadLe ((h.dead_iff ha).mpr hd)
      · exact .trans (ih₁ ha) (ih₂ hc)
  | deadLe hd => intro ha; exact .deadLe ((h.dead_iff ha).mpr hd)

/-- Orderings of `Γ'` between lifetimes other than `α` hold in `Γ`. -/
theorem lftLe_back (h : Γ.AddLiveAbove α Γ') {a b : Option Lifetime} (hle : LftLe Γ' a b)
    (ha : a ≠ some α) (hb : b ≠ some α) : LftLe Γ a b := by
  revert ha hb
  induction hle with
  | refl he => intro _ _; exact .refl he
  | assum hc =>
      intro _ hb
      rcases h.2.2.2.2 _ hc with hc | ⟨hl, -⟩
      · exact .assum hc
      · simp only at hl
        exact absurd (by rw [hl]) hb
  | @trans a c b _ h₂ ih₁ ih₂ =>
      intro ha hb
      by_cases hc : c = some α
      · subst hc
        exact absurd (h.alpha_le h₂) hb
      · exact .trans (ih₁ ha hc) (ih₂ hc hb)
  | deadLe hd => intro ha _; exact .deadLe ((h.dead_iff ha).mp hd)

theorem lftLe_iff (h : Γ.AddLiveAbove α Γ') {a b : Option Lifetime} (ha : a ≠ some α)
    (hb : b ≠ some α) : LftLe Γ' a b ↔ LftLe Γ a b :=
  ⟨fun hle => h.lftLe_back hle ha hb, fun hle => h.lftLe_of hle ha⟩

/-- `α` erased from an optional lifetime. -/
def erase (α : Lifetime) (a : Option Lifetime) : Option Lifetime :=
  if a = some α then none else a

theorem erase_ne (α : Lifetime) (a : Option Lifetime) : erase α a ≠ some α := by
  unfold erase
  split
  · exact fun he => by simp at he
  · assumption

theorem erase_of_ne {a : Option Lifetime} (ha : a ≠ some α) : erase α a = a := by
  unfold erase
  rw [if_neg ha]

/-- Every ordering of `Γ` holds in `Γ'` once `α` (dead in `Γ`) is erased to `∅`. -/
theorem lftLe_erase (h : Γ.AddLiveAbove α Γ') {a b : Option Lifetime} (hle : LftLe Γ a b) :
    LftLe Γ' (erase α a) (erase α b) := by
  by_cases ha : a = some α
  · rw [erase, if_pos ha]
    exact .deadLe .empty
  · rw [erase_of_ne ha]
    by_cases hb : b = some α
    · subst hb
      rcases h.le_alpha hle with he | hd
      · exact absurd he ha
      · exact .deadLe ((h.dead_iff ha).mpr hd)
    · rw [erase_of_ne hb]
      exact h.lftLe_of hle ha

theorem lifetimes_subset (h : Γ.AddLiveAbove α Γ') : Γ'.lifetimes ⊆ insert α Γ.lifetimes := by
  intro x hx
  rw [Finset.mem_insert]
  simp only [LftCtx.lifetimes, LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with (hl | hf) | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · rcases (h.live_iff x).mp hl with he | hl'
    · exact Or.inl he
    · exact Or.inr (by simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl'))
  · rw [h.2.2.1] at hf
    exact Or.inr (by simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inr hf))
  · rcases (h.live_iff _).mp (Γ'.liveValid c hc).1 with he | hl'
    · exact Or.inl he
    · exact Or.inr (by simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl'))
  · rcases (h.live_iff _).mp (Γ'.liveValid c hc).2 with he | hl'
    · exact Or.inl he
    · exact Or.inr (by simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl'))

/-- Killing a set of lifetimes not containing `α`. -/
theorem killSet (h : Γ.AddLiveAbove α Γ') {A : Finset Lifetime} (hA : α ∉ A) :
    (Γ.killSet A).AddLiveAbove α (Γ'.killSet A) := by
  have hne : ∀ a ∈ A, a ≠ α := fun a ha he => hA (he ▸ ha)
  have hiff : ∀ x : Lifetime, x ≠ α →
      ((∃ a ∈ A, LftLe Γ' (some x) (some a)) ↔ ∃ a ∈ A, LftLe Γ (some x) (some a)) := by
    intro x hx
    refine exists_congr fun a => and_congr_right fun ha => ?_
    exact h.lftLe_iff (fun he => hx (Option.some.inj he))
      (fun he => hne a ha (Option.some.inj he))
  have hα : ¬ ∃ a ∈ A, LftLe Γ' (some α) (some a) := by
    rintro ⟨a, ha, hle⟩
    exact hne a ha (Option.some.inj (h.alpha_le hle))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hm
    apply h.1
    simp only [LftCtx.lifetimes, LftConstraint.lifetimes, LftCtx.killSet, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter] at hm ⊢
    rcases hm with (hl | hf) | ⟨c, hc, he⟩ | ⟨c, hc, he⟩
    · exact Or.inl (Or.inl hl.1)
    · exact Or.inl (Or.inr hf.1)
    · exact Or.inr (Or.inl ⟨c, hc.1, he⟩)
    · exact Or.inr (Or.inr ⟨c, hc.1, he⟩)
  · ext x
    simp only [LftCtx.killSet, Finset.mem_filter, Finset.mem_insert, h.live_iff]
    by_cases hx : x = α
    · subst hx
      exact ⟨fun _ => Or.inl rfl, fun _ => ⟨Or.inl rfl, hα⟩⟩
    · rw [hiff x hx]
      constructor
      · rintro ⟨hl | hl, hk⟩
        · exact absurd hl hx
        · exact Or.inr ⟨hl, hk⟩
      · rintro (hl | ⟨hl, hk⟩)
        · exact absurd hl hx
        · exact ⟨Or.inr hl, hk⟩
  · ext x
    simp only [LftCtx.killSet, Finset.mem_filter, h.2.2.1]
    refine and_congr_right fun hf => ?_
    have hx : x ≠ α := fun he => h.not_frozen (he ▸ hf)
    rw [hiff x hx]
  · intro c hc
    simp only [LftCtx.killSet, Finset.mem_filter] at hc ⊢
    have hcα := h.not_mem_constraint hc.1
    refine ⟨h.2.2.2.1 hc.1, fun ⟨a, ha, hle⟩ => hc.2 ⟨a, ha, ?_⟩⟩
    rcases hle with hle | hle
    · exact Or.inl ((h.lftLe_iff (fun he => hcα.1 (Option.some.inj he))
        (fun he => hne a ha (Option.some.inj he))).mp hle)
    · exact Or.inr ((h.lftLe_iff (fun he => hcα.2 (Option.some.inj he))
        (fun he => hne a ha (Option.some.inj he))).mp hle)
  · intro c hc
    simp only [LftCtx.killSet, Finset.mem_filter] at hc ⊢
    rcases h.2.2.2.2 c hc.1 with hc' | hnew
    · have hcα := h.not_mem_constraint hc'
      refine Or.inl ⟨hc', fun ⟨a, ha, hle⟩ => hc.2 ⟨a, ha, ?_⟩⟩
      rcases hle with hle | hle
      · exact Or.inl (h.lftLe_of hle (fun he => hcα.1 (Option.some.inj he)))
      · exact Or.inr (h.lftLe_of hle (fun he => hcα.2 (Option.some.inj he)))
    · exact Or.inr hnew

theorem kill (h : Γ.AddLiveAbove α Γ') {a : Option Lifetime} (ha : a ≠ some α) :
    (Γ.kill a).AddLiveAbove α (Γ'.kill a) := by
  rcases a with _ | a
  · exact h
  · show (Γ.killSet {a}).AddLiveAbove α (Γ'.killSet {a})
    exact h.killSet (fun hm => ha (by rw [Finset.mem_singleton.mp hm]))

/-- `extend`'s first stage, for fresh lifetimes and constraints avoiding `α`. -/
theorem extendPre (h : Γ.AddLiveAbove α Γ') {βs : List Lifetime} {C : List LftOptConstraint}
    (hβ : α ∉ βs) (hC : ∀ c ∈ C, c.shorter ≠ some α ∧ c.longer ≠ some α) :
    (Γ.extendPre βs C).AddLiveAbove α (Γ'.extendPre βs C) := by
  refine ⟨?_, ?_, rfl.trans h.2.2.1, ?_, ?_⟩
  · intro hm
    simp only [LftCtx.lifetimes, LftConstraint.lifetimes, Finset.mem_union,
      Finset.mem_image] at hm
    rcases hm with (hl | hf) | ⟨c, hc, he⟩ | ⟨c, hc, he⟩
    · rcases LftCtx.mem_extendPre_live.mp hl with hl | hl
      · exact h.not_live hl
      · exact hβ hl
    · exact h.not_frozen hf
    · obtain ⟨u, v⟩ := c
      simp only at he
      subst he
      rcases LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨c', hc', hs, -⟩, -⟩
      · exact (h.not_mem_constraint hc).1 rfl
      · exact (hC c' hc').1 hs
    · obtain ⟨u, v⟩ := c
      simp only at he
      subst he
      rcases LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨c', hc', -, hl⟩, -⟩
      · exact (h.not_mem_constraint hc).2 rfl
      · exact (hC c' hc').2 hl
  · show Γ'.live ∪ βs.toFinset = insert α (Γ.live ∪ βs.toFinset)
    rw [h.2.1, Finset.insert_union]
  · intro c hc
    simp only [LftCtx.extendPre, Finset.mem_union, Finset.mem_filter] at hc ⊢
    rcases hc with hc | ⟨hc, hs, hl⟩
    · exact Or.inl (h.2.2.2.1 hc)
    · rw [h.2.1]
      exact Or.inr ⟨hc, hs.imp_left Finset.mem_insert_of_mem,
        hl.imp_left Finset.mem_insert_of_mem⟩
  · intro c hc
    simp only [LftCtx.extendPre, Finset.mem_union, Finset.mem_filter] at hc ⊢
    rcases hc with hc | ⟨hc, hs, hl⟩
    · rcases h.2.2.2.2 c hc with hc | hnew
      · exact Or.inl (Or.inl hc)
      · exact Or.inr hnew
    · have hc' := hc
      simp only [List.mem_toFinset, List.mem_filterMap] at hc'
      obtain ⟨c', hc'C, hm⟩ := hc'
      have hcα := hC c' hc'C
      have hends : c'.shorter = some c.shorter ∧ c'.longer = some c.longer := by
        obtain ⟨s, l⟩ := c'
        cases s with
        | none => simp at hm
        | some s =>
          cases l with
          | none => simp at hm
          | some l =>
            simp only [Option.some.injEq] at hm
            subst hm
            exact ⟨rfl, rfl⟩
      have hu : c.shorter ≠ α := fun he => hcα.1 (by rw [hends.1, he])
      have hv : c.longer ≠ α := fun he => hcα.2 (by rw [hends.2, he])
      rw [h.2.1, Finset.mem_insert] at hs hl
      exact Or.inl (Or.inr ⟨hc, hs.imp_left fun h' => h'.resolve_left hu,
        hl.imp_left fun h' => h'.resolve_left hv⟩)

theorem extendKilled_eq (h : Γ.AddLiveAbove α Γ') {βs : List Lifetime}
    {C : List LftOptConstraint} (hβ : α ∉ βs)
    (hC : ∀ c ∈ C, c.shorter ≠ some α ∧ c.longer ≠ some α) :
    Γ'.extendKilled βs C = Γ.extendKilled βs C := by
  have hp := h.extendPre hβ hC
  ext x
  simp only [LftCtx.mem_extendKilled]
  by_cases hx : x = α
  · subst hx
    constructor
    · rintro ⟨-, c, hc, hs, -⟩
      exact absurd hs (hC c hc).1
    · rintro ⟨hl, -⟩
      exact absurd hl hp.not_live
  · rw [hp.live_iff, or_iff_right hx]
    refine and_congr_right fun _ => exists_congr fun c => and_congr_right fun hc =>
      and_congr_right fun _ => ?_
    exact hp.dead_iff (hC c hc).2

theorem extend (h : Γ.AddLiveAbove α Γ') {βs : List Lifetime} {C : List LftOptConstraint}
    (hβ : α ∉ βs) (hC : ∀ c ∈ C, c.shorter ≠ some α ∧ c.longer ≠ some α) :
    (Γ.extend βs C).AddLiveAbove α (Γ'.extend βs C) := by
  rw [LftCtx.extend_eq_killSet, LftCtx.extend_eq_killSet, h.extendKilled_eq hβ hC]
  refine (h.extendPre hβ hC).killSet fun hm => ?_
  obtain ⟨-, c, hc, hs, -⟩ := LftCtx.mem_extendKilled.mp hm
  exact (hC c hc).1 hs

theorem freshBelow (h : Γ.AddLiveAbove α Γ') {γ : Lifetime} (hγ : γ ≠ α) :
    (Γ.freshBelow γ).AddLiveAbove α (Γ'.freshBelow γ) := by
  refine ⟨?_, ?_, h.2.2.1, ?_, ?_⟩
  · intro hm
    simp only [LftCtx.lifetimes, LftConstraint.lifetimes, LftCtx.freshBelow, Finset.mem_union,
      Finset.mem_image, Finset.mem_insert] at hm
    rcases hm with ((he | hl) | hf) | ⟨c, hc | ⟨l, hl, rfl⟩, he⟩ | ⟨c, hc | ⟨l, hl, rfl⟩, he⟩
    · exact hγ he.symm
    · exact h.not_live hl
    · exact h.not_frozen hf
    · exact (h.not_mem_constraint hc).1 he
    · exact hγ he
    · exact (h.not_mem_constraint hc).2 he
    · exact h.not_live (he ▸ hl)
  · show insert γ Γ'.live = insert α (insert γ Γ.live)
    rw [h.2.1, Finset.insert_comm]
  · intro c hc
    simp only [LftCtx.freshBelow, Finset.mem_union, Finset.mem_image] at hc ⊢
    rcases hc with hc | ⟨l, hl, rfl⟩
    · exact Or.inl (h.2.2.2.1 hc)
    · exact Or.inr ⟨l, h.live_of hl, rfl⟩
  · intro c hc
    simp only [LftCtx.freshBelow, Finset.mem_union, Finset.mem_image] at hc ⊢
    rcases hc with hc | ⟨l, hl, rfl⟩
    · rcases h.2.2.2.2 c hc with hc | hnew
      · exact Or.inl (Or.inl hc)
      · exact Or.inr hnew
    · rcases (h.live_iff l).mp hl with rfl | hl
      · exact Or.inr ⟨rfl, hγ⟩
      · exact Or.inl (Or.inr ⟨l, hl, rfl⟩)

theorem substLifetimes (h : Γ.AddLiveAbove α Γ') (ρ : Equiv.Perm Lifetime) :
    (Γ.substLifetimes ρ).AddLiveAbove (ρ α) (Γ'.substLifetimes ρ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [LftCtx.lifetimes_substLifetimes]
    exact Lifetime.not_mem_image_perm ρ h.1
  · simp only [LftCtx.substLifetimes_live', h.2.1, Finset.image_insert]
  · simp only [LftCtx.substLifetimes_frozen', h.2.2.1]
  · exact Finset.image_subset_image h.2.2.2.1
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    rcases h.2.2.2.2 c₀ hc₀ with hc₀ | ⟨hl, hs⟩
    · exact Or.inl (Finset.mem_image_of_mem _ hc₀)
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [LftConstraint.substLifetimes, hl]
      · simp only [LftConstraint.substLifetimes]
        exact fun he => hs (ρ.injective he)

theorem replaceDead_eq (h : Γ.AddLiveAbove α Γ') (γ : Lifetime) {τ : Value}
    (hτ : α ∉ τ.allLifetimes) : Value.replaceDead Γ' γ τ = Value.replaceDead Γ γ τ := by
  apply Value.mapOptLifetimes_congr
  · simp only [LftCtx.substDead, if_pos LftDead.empty]
  · intro x hx
    have hne : some x ≠ some α := fun he => hτ (Option.some.inj he ▸ hx)
    simp only [LftCtx.substDead, h.dead_iff hne]

end LftCtx.AddLiveAbove

/-- A context to which a fresh lifetime is added live. -/
theorem LftCtx.addLive_addLiveAbove {Γ : LftCtx} {α : Lifetime} (h : Γ.fresh α) :
    Γ.AddLiveAbove α (Γ.addLive α) := by
  refine ⟨?_, rfl, rfl, subset_rfl, fun c hc => Or.inl hc⟩
  simp only [LftCtx.lifetimes, LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image,
    not_or]
  refine ⟨⟨h.1, h.2.1⟩, ?_, ?_⟩
  · rintro ⟨c, hc, he⟩
    exact (h.2.2 c hc).1 he
  · rintro ⟨c, hc, he⟩
    exact (h.2.2 c hc).2 he

/-! ### Extended contexts -/

/-- `Γ'` is `Γ` with the fresh lifetime `α` made live (`LftCtx.AddLiveAbove`), with the same
    bindable and consumed lifetimes, none of which is `α`. Proof-only. -/
def ExtLftCtx.AddLive (α : Lifetime) (Γ Γ' : ExtLftCtx) : Prop :=
  Γ.ctx.AddLiveAbove α Γ'.ctx ∧ Γ'.exists = Γ.exists ∧ Γ'.consumed = Γ.consumed ∧
    α ∉ Γ.exists ∧ α ∉ Γ.consumed

namespace ExtLftCtx.AddLive

variable {α : Lifetime} {Γ Γ' : ExtLftCtx}

theorem forbidden_eq (h : Γ.AddLive α Γ') : Γ'.forbidden = Γ.forbidden := by
  simp only [ExtLftCtx.forbidden, h.2.1, h.2.2.1]

theorem not_forbidden (h : Γ.AddLive α Γ') : α ∉ Γ.forbidden := by
  simp only [ExtLftCtx.forbidden, Finset.mem_union, not_or]
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

theorem notForbidden (h : Γ.AddLive α Γ') {a : Option Lifetime} (ha : Γ.NotForbidden a) :
    Γ'.NotForbidden a := by
  intro x hx
  rw [h.forbidden_eq]
  exact ha x hx

theorem noForbidden (h : Γ.AddLive α Γ') {τ : Value} (hτ : Γ.NoForbidden τ) :
    Γ'.NoForbidden τ := by
  unfold ExtLftCtx.NoForbidden at hτ ⊢
  rw [h.forbidden_eq]
  exact hτ

theorem lftLe (h : Γ.AddLive α Γ') {a b : Option Lifetime} (hle : LftLe Γ.ctx a b)
    (ha : a ≠ some α) : LftLe Γ'.ctx a b :=
  h.1.lftLe_of hle ha

theorem lftDead (h : Γ.AddLive α Γ') {a : Option Lifetime} (hd : LftDead Γ.ctx a)
    (ha : a ≠ some α) : LftDead Γ'.ctx a :=
  (h.1.dead_iff ha).mpr hd

theorem sealed (h : Γ.AddLive α Γ') : Γ.seal.AddLive α Γ'.seal :=
  ⟨h.1, rfl, h.forbidden_eq, Finset.notMem_empty _, h.not_forbidden⟩

theorem withExists (h : Γ.AddLive α Γ') {X : Finset Lifetime} (hX : α ∉ X) :
    (Γ.withExists X).AddLive α (Γ'.withExists X) :=
  ⟨h.1, rfl, h.2.2.1, hX, h.2.2.2.2⟩

open Classical in
theorem restrict (h : Γ.AddLive α Γ') {a : Option Lifetime} (ha : a ≠ some α) :
    (Γ.restrict a).AddLive α (Γ'.restrict a) := by
  have hiff : ∀ γ ∈ Γ.exists, LftLe Γ'.ctx a (some γ) ↔ LftLe Γ.ctx a (some γ) :=
    fun γ hγ => h.1.lftLe_iff ha (fun he => h.2.2.2.1 (Option.some.inj he ▸ hγ))
  have hex : Γ'.exists.filter (fun γ => LftLe Γ'.ctx a (some γ)) =
      Γ.exists.filter (fun γ => LftLe Γ.ctx a (some γ)) := by
    rw [h.2.1]
    exact Finset.filter_congr hiff
  have hex' : Γ'.exists.filter (fun γ => ¬ LftLe Γ'.ctx a (some γ)) =
      Γ.exists.filter (fun γ => ¬ LftLe Γ.ctx a (some γ)) := by
    rw [h.2.1]
    exact Finset.filter_congr fun γ hγ => not_congr (hiff γ hγ)
  refine ⟨h.1, hex, ?_, ?_, ?_⟩
  · show Γ'.consumed ∪ Γ'.exists.filter (fun γ => ¬ LftLe Γ'.ctx a (some γ)) =
      Γ.consumed ∪ Γ.exists.filter (fun γ => ¬ LftLe Γ.ctx a (some γ))
    rw [h.2.2.1, hex']
  · intro hm
    exact h.2.2.2.1 (Finset.mem_filter.mp hm).1
  · intro hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact h.2.2.2.2 hm
    · exact h.2.2.2.1 (Finset.mem_filter.mp hm).1

theorem kill (h : Γ.AddLive α Γ') {a : Option Lifetime} (ha : a ≠ some α) :
    (Γ.kill a).AddLive α (Γ'.kill a) := by
  have hk := h.1.kill ha
  refine ⟨hk, ?_, h.2.2.1, fun hm => h.2.2.2.1 (Finset.mem_inter.mp hm).1, h.2.2.2.2⟩
  show Γ'.exists ∩ (Γ'.ctx.kill a).live = Γ.exists ∩ (Γ.ctx.kill a).live
  rw [hk.2.1, h.2.1, Finset.inter_insert_of_notMem h.2.2.2.1]

theorem extend (h : Γ.AddLive α Γ') {βs : List Lifetime} {C : List LftOptConstraint}
    (hβ : α ∉ βs) (hC : ∀ c ∈ C, c.shorter ≠ some α ∧ c.longer ≠ some α) :
    (Γ.extend βs C).AddLive α (Γ'.extend βs C) := by
  have hk := h.1.extend hβ hC
  refine ⟨hk, ?_, h.2.2.1, fun hm => h.2.2.2.1 (Finset.mem_inter.mp hm).1, h.2.2.2.2⟩
  show Γ'.exists ∩ (Γ'.ctx.extend βs C).live = Γ.exists ∩ (Γ.ctx.extend βs C).live
  rw [hk.2.1, h.2.1, Finset.inter_insert_of_notMem h.2.2.2.1]

theorem extendC (h : Γ.AddLive α Γ') {C : List LftOptConstraint}
    (hC : ∀ c ∈ C, c.shorter ≠ some α ∧ c.longer ≠ some α) :
    (Γ.extendC C).AddLive α (Γ'.extendC C) :=
  h.extend List.not_mem_nil hC

theorem freshBelow (h : Γ.AddLive α Γ') {γ : Lifetime} (hγ : γ ≠ α) :
    (Γ.freshBelow γ).AddLive α (Γ'.freshBelow γ) :=
  ⟨h.1.freshBelow hγ, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- A split of `Γ` transported to `Γ'`: each component gets the lifetime context of `Γ'`. -/
theorem split (h : Γ.AddLive α Γ') {Γs : List ExtLftCtx} (hs : Γ.Split Γs) :
    Γ'.Split (Γs.map (fun Γk => (⟨Γ'.ctx, Γk.exists, Γk.consumed⟩ : ExtLftCtx))) ∧
    ∀ k (hk : k < Γs.length),
      Γs[k].AddLive α (⟨Γ'.ctx, Γs[k].exists, Γs[k].consumed⟩ : ExtLftCtx) := by
  refine ⟨⟨fun k => by simp, ?_, fun k j hkj => ?_, fun k => ?_⟩, fun k hk => ?_⟩
  · rw [h.2.1]
    intro x hx
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hx
    exact hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k.1, by simpa using k.2⟩, Finset.mem_univ _,
      by simpa only [Fin.getElem_fin, List.getElem_map] using hk⟩)
  · have hk : k.1 < Γs.length := by simpa using k.2
    have hj : j.1 < Γs.length := by simpa using j.2
    have hne : (⟨k.1, hk⟩ : Fin Γs.length) ≠ ⟨j.1, hj⟩ := fun he =>
      hkj (Fin.ext (by simpa using congrArg Fin.val he))
    simpa only [Fin.getElem_fin, List.getElem_map] using hs.2.2.1 ⟨k.1, hk⟩ ⟨j.1, hj⟩ hne
  · have hk : k.1 < Γs.length := by simpa using k.2
    have hcons := hs.2.2.2 ⟨k.1, hk⟩
    simp only [Fin.getElem_fin] at hcons
    simp only [Fin.getElem_fin, List.getElem_map, h.2.1, h.2.2.1]
    exact hcons
  · have hc : Γs[k].ctx = Γ.ctx := hs.1 ⟨k, hk⟩
    have hcons := hs.2.2.2 ⟨k, hk⟩
    have hsub : Γs[k].exists ⊆ Γ.exists := fun y hy =>
      hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hy⟩)
    simp only [Fin.getElem_fin] at hcons
    refine ⟨by rw [hc]; exact h.1, rfl, rfl, fun hm => h.2.2.2.1 (hsub hm), ?_⟩
    rw [hcons]
    intro hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact h.2.2.2.2 hm
    · exact h.2.2.2.1 (Finset.mem_sdiff.mp hm).1

theorem filterLe_eq (h : Γ.AddLive α Γ') {μ : Option Lifetime} (hμ : μ ≠ some α)
    {Α : LftSet} (hΑ : ∀ β ∈ Α, β ≠ some α) :
    LftSet.filterLe Γ'.ctx μ Α = LftSet.filterLe Γ.ctx μ Α := by
  ext β
  simp only [LftSet.mem_filterLe]
  by_cases hβ : β = some α
  · subst hβ
    constructor
    · rintro ⟨-, hle, -⟩
      exact absurd (h.1.alpha_le hle) hμ
    · rintro ⟨hl, -⟩
      exact absurd hl h.1.not_live
  · have hlive : LftLiveNonempty Γ'.ctx β ↔ LftLiveNonempty Γ.ctx β := by
      rcases β with _ | b
      · exact Iff.rfl
      · have hb : b ≠ α := fun he => hβ (he ▸ rfl)
        show b ∈ Γ'.ctx.live ↔ b ∈ Γ.ctx.live
        rw [h.1.live_iff, or_iff_right hb]
    rw [hlive, h.1.lftLe_iff hβ hμ]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun γ => and_congr_right fun hγ => ?_
    exact h.1.lftLe_iff hβ (hΑ γ hγ)

theorem cross_eq (h : Γ.AddLive α Γ') {m : ExtSubtypeMode}
    (hm : ∀ ρ, m = .sharedExists ρ → ρ ≠ some α) {β : Option Lifetime} (hβ : β ≠ some α) :
    m.cross Γ'.ctx β = m.cross Γ.ctx β := by
  cases m with
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl
  | sharedExists ρ =>
      have hρ := hm ρ rfl
      simp only [ExtSubtypeMode.cross]
      rw [h.1.lftLe_iff hρ hβ, h.1.lftLe_iff hβ hρ]

theorem replaceDead_eq (h : Γ.AddLive α Γ') (γ : Lifetime) {τ : Value}
    (hτ : α ∉ τ.allLifetimes) : Value.replaceDead Γ'.ctx γ τ = Value.replaceDead Γ.ctx γ τ :=
  h.1.replaceDead_eq γ hτ

theorem lifetimes_subset (h : Γ.AddLive α Γ') : Γ'.lifetimes ⊆ insert α Γ.lifetimes := by
  intro x hx
  simp only [ExtLftCtx.lifetimes, Finset.mem_union, h.2.2.1] at hx
  rcases hx with hx | hx
  · rcases Finset.mem_insert.mp (h.1.lifetimes_subset hx) with he | hx
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)

theorem substLifetimes (h : Γ.AddLive α Γ') (ρ : Equiv.Perm Lifetime) :
    (Γ.substLifetimes ρ).AddLive (ρ α) (Γ'.substLifetimes ρ) :=
  ⟨h.1.substLifetimes ρ, by simp only [ExtLftCtx.substLifetimes_exists, h.2.1],
    by simp only [ExtLftCtx.substLifetimes_consumed, h.2.2.1],
    Lifetime.not_mem_image_perm ρ h.2.2.2.1, Lifetime.not_mem_image_perm ρ h.2.2.2.2⟩

/-- `lifetime_comp` transported, `α` (dead in `Γ`) erased to `∅`. -/
theorem lftComp_erase (h : Γ.AddLive α Γ') {v : Variance} {a b : Option Lifetime}
    (hc : LftComp Γ.ctx v a b) :
    LftComp Γ'.ctx v (LftCtx.AddLiveAbove.erase α a) (LftCtx.AddLiveAbove.erase α b) := by
  cases v with
  | covariant => exact h.1.lftLe_erase hc
  | contravariant => exact h.1.lftLe_erase hc
  | invariant => exact ⟨h.1.lftLe_erase hc.1, h.1.lftLe_erase hc.2⟩

theorem adtLftForgettable (h : Γ.AddLive α Γ') {D : DeclCtx} {T : String}
    {αs : List (Option Lifetime)} (hαs : ∀ a ∈ αs, a ≠ some α)
    (hf : ExtAdtLftForgettable D Γ T αs) : ExtAdtLftForgettable D Γ' T αs := by
  obtain ⟨T_d, hd, αs', hlen, hcomp, hnf, hcons⟩ := hf
  have herase : (LftCtx.AddLiveAbove.erase α) none = none := by
    simp [LftCtx.AddLiveAbove.erase]
  refine ⟨T_d, hd, αs'.map (LftCtx.AddLiveAbove.erase α), by simpa only [List.length_map] using hlen,
    fun i hi => ?_, fun i hi => ?_, fun c hc => ?_⟩
  · have hc := h.lftComp_erase (hcomp i hi)
    rw [LftCtx.AddLiveAbove.erase_of_ne (hαs _ (List.getElem_mem hi))] at hc
    simpa only [List.getElem_map] using hc
  · simp only [List.length_map] at hi
    simp only [List.getElem_map]
    intro x hx
    unfold LftCtx.AddLiveAbove.erase at hx
    split at hx
    · exact absurd hx (by simp)
    · exact h.notForbidden (hnf i hi) x hx
  · rw [← TypeDecl.lftArg_map herase, ← TypeDecl.lftArg_map herase]
    exact h.1.lftLe_erase (hcons c hc)

end ExtLftCtx.AddLive

/-! ### Renaming the fresh lifetime -/

theorem ExtLftCtx.substLifetimes_symm (ρ : Equiv.Perm Lifetime) (Γ : ExtLftCtx) :
    (Γ.substLifetimes ρ).substLifetimes ρ.symm = Γ := by
  obtain ⟨c, X, Y⟩ := Γ
  simp only [ExtLftCtx.substLifetimes, LftCtx.substLifetimes_symm, Finset.image_image,
    Equiv.symm_comp_self, Finset.image_id]

/-- A permutation fixing the lifetimes and the bindable lifetimes of a context fixes it. -/
theorem ExtLftCtx.substLifetimes_eq_self {ρ : Equiv.Perm Lifetime} {Γ : ExtLftCtx}
    (h : ∀ x ∈ Γ.lifetimes ∪ Γ.exists, ρ x = x) : Γ.substLifetimes ρ = Γ := by
  obtain ⟨c, X, Y⟩ := Γ
  have hc : ∀ x ∈ c.lifetimes, ρ x = x := fun x hx =>
    h x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hX : ∀ x ∈ X, ρ x = x := fun x hx => h x (Finset.mem_union_right _ hx)
  have hY : ∀ x ∈ Y, ρ x = x := fun x hx =>
    h x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  simp only [ExtLftCtx.substLifetimes, LftCtx.substLifetimes_eq_self ρ hc]
  rw [Finset.image_congr (g := id) hX, Finset.image_congr (g := id) hY, Finset.image_id,
    Finset.image_id]

theorem LftSet.some_mem_of_mem_lifetimes {Α : LftSet} {x : Lifetime} (hx : x ∈ Α.lifetimes) :
    some x ∈ Α := by
  obtain ⟨o, ho, hx⟩ := Finset.mem_biUnion.mp hx
  rcases o with _ | y
  · simp at hx
  · simp only [Option.toList_some, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_singleton] at hx
    subst hx
    exact ho

theorem ExtSubtypeMode.substLifetimes_eq_self {ρ : Equiv.Perm Lifetime} {m : ExtSubtypeMode}
    (h : ∀ x, m = .sharedExists (some x) → ρ x = x) : m.substLifetimes ρ = m := by
  cases m with
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl
  | sharedExists r =>
      rcases r with _ | x
      · rfl
      · simp only [ExtSubtypeMode.substLifetimes, Option.map_some, h x rfl]

/-- The target context renamed along `swap(α, ε)`, for `ε` fresh, is a target for `ε`. -/
theorem ExtLftCtx.AddLive.swap {α ε : Lifetime} {Γ Γ' : ExtLftCtx} (h : Γ.AddLive α Γ')
    (hε : ε ∉ Γ.lifetimes ∪ Γ.exists) :
    Γ.AddLive ε (Γ'.substLifetimes (Equiv.swap α ε)) := by
  have hr := h.substLifetimes (Equiv.swap α ε)
  rw [Equiv.swap_apply_left] at hr
  rwa [ExtLftCtx.substLifetimes_eq_self] at hr
  intro x hx
  refine Equiv.swap_apply_of_ne_of_ne (fun he => ?_) (fun he => hε (he ▸ hx))
  subst he
  simp only [ExtLftCtx.lifetimes, Finset.mem_union] at hx
  rcases hx with (hx | hx) | hx
  · exact h.1.1 hx
  · exact h.2.2.2.2 hx
  · exact h.2.2.2.1 hx

/-- Renaming back along `swap(α, ε)` a derivation whose enclosing set, mode and endpoints
    avoid `α` and `ε`. -/
theorem ExtSubtype.swap_back {D : DeclCtx} {Δ : TyVarCtx} {α ε : Lifetime} {Γ' : ExtLftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ (Γ'.substLifetimes (Equiv.swap α ε)) Α m τ τ')
    (hΑ : ∀ x, some x ∈ Α → x ≠ α ∧ x ≠ ε)
    (hm : ∀ x, m = .sharedExists (some x) → x ≠ α ∧ x ≠ ε)
    (hτ : α ∉ τ.allLifetimes ∧ ε ∉ τ.allLifetimes)
    (hτ' : α ∉ τ'.allLifetimes ∧ ε ∉ τ'.allLifetimes) :
    ExtSubtype D Δ Γ' Α m τ τ' := by
  have hr := (ExtSubtype.substLifetimes (D := D) (Δ := Δ) (Equiv.swap α ε).symm).1 h
  have hfix : ∀ x, x ≠ α → x ≠ ε → (Equiv.swap α ε).symm x = x := fun x h₁ h₂ => by
    rw [Equiv.symm_swap]
    exact Equiv.swap_apply_of_ne_of_ne h₁ h₂
  rw [ExtLftCtx.substLifetimes_symm,
    LftSet.image_eq_self (fun x hx => hfix x (hΑ x (LftSet.some_mem_of_mem_lifetimes hx)).1
      (hΑ x (LftSet.some_mem_of_mem_lifetimes hx)).2),
    ExtSubtypeMode.substLifetimes_eq_self (fun x hx => hfix x (hm x hx).1 (hm x hx).2),
    Value.substLifetimes_eq_self (fun x hx => hfix x (fun he => hτ.1 (he ▸ hx))
      (fun he => hτ.2 (he ▸ hx))),
    Value.substLifetimes_eq_self (fun x hx => hfix x (fun he => hτ'.1 (he ▸ hx))
      (fun he => hτ'.2 (he ▸ hx)))] at hr
  exact hr

/-! ### Lifetimes of the endpoints -/

theorem LftVar.not_mem_freeLifetimes_ofOpt {α : Lifetime} {a : Option Lifetime} :
    α ∉ LftVar.freeLifetimes (LftVar.ofOpt a) ↔ a ≠ some α := by
  rcases a with _ | a
  · simp [LftVar.freeLifetimes, LftVar.ofOpt, LftVar.toFree?]
  · simp [LftVar.freeLifetimes, LftVar.ofOpt, LftVar.toFree?, eq_comm]

theorem Values.not_mem_allLifetimes_getElem {α : Lifetime} {τs : List Value}
    (h : α ∉ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅) (i : Nat) (hi : i < τs.length) :
    α ∉ τs[i].allLifetimes := fun hm =>
  h (Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨_, List.getElem_mem hi, hm⟩))

theorem Value.not_mem_allLifetimes_adt {α : Lifetime} {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} (h : α ∉ (Value.adt T (αs.map LftVar.ofOpt) τs).allLifetimes) :
    (∀ a ∈ αs, a ≠ some α) ∧ α ∉ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ := by
  simp only [Value.allLifetimes, Finset.mem_union, not_or] at h
  refine ⟨fun a ha he => h.1 ?_, h.2⟩
  subst he
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map]
  exact ⟨LftVar.ofOpt (some α), ⟨some α, ha, rfl⟩, by simp [LftVar.ofOpt, LftVar.toFree?]⟩

/-- The instantiated field types avoid a lifetime the arguments avoid. -/
theorem TypeDecl.not_mem_allLifetimes_fieldTypes {T_d : TypeDecl} {n : Nat}
    {αs γs : List (Option Lifetime)} {τs τf : List Value} {α : Lifetime}
    (hf : T_d.fieldTypes n αs τs γs = τf) (hαs : ∀ a ∈ αs, a ≠ some α)
    (hτs : ∀ τ ∈ τs, α ∉ τ.allLifetimes) (hγs : ∀ g ∈ γs, g ≠ some α) :
    ∀ τ ∈ τf, α ∉ τ.allLifetimes := by
  classical
  obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset
    (τf.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∪ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∪
      (αs.filterMap id).toFinset ∪ (γs.filterMap id).toFinset ∪ {α})
  simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, List.mem_filterMap,
    id, not_or, not_exists, not_and] at hε
  obtain ⟨⟨⟨⟨hεf, hετ⟩, hεα⟩, hεγ⟩, hεne⟩ := hε
  have hfix : ∀ x, x ≠ α → x ≠ ε → Equiv.swap α ε x = x := fun x h₁ h₂ =>
    Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have hopt : ∀ (as : List (Option Lifetime)), (∀ a ∈ as, a ≠ some α) →
      (∀ a ∈ as, ∀ x, a = some x → x ≠ ε) → as.map (Option.map (Equiv.swap α ε)) = as := by
    intro as h₁ h₂
    refine (List.map_congr_left fun a ha => ?_).trans (List.map_id _)
    rcases a with _ | x
    · rfl
    · simp only [Option.map_some, id]
      rw [hfix x (fun he => h₁ _ ha (he ▸ rfl)) (h₂ _ ha x rfl)]
  have hαs' := hopt αs hαs (fun a ha x hx he => hεα a ha (by rw [hx, he]))
  have hγs' := hopt γs hγs (fun a ha x hx he => hεγ a ha (by rw [hx, he]))
  have hτs' : τs.map (Value.substLifetimes (Equiv.swap α ε)) = τs := by
    refine (List.map_congr_left fun τ hτ => ?_).trans (List.map_id _)
    refine Value.substLifetimes_eq_self fun x hx => hfix x (fun he => hτs τ hτ (he ▸ hx)) ?_
    rintro rfl
    exact hετ (Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hx⟩))
  have hr := TypeDecl.fieldTypes_substLifetimes (σ := Equiv.swap α ε) hf
  rw [hαs', hτs', hγs', hf] at hr
  intro τ hτ hm
  have hm' : ε ∈ (τ.substLifetimes (Equiv.swap α ε)).allLifetimes := by
    rw [Value.allLifetimes_substLifetimes]
    exact Finset.mem_image.mpr ⟨α, hm, Equiv.swap_apply_left α ε⟩
  have hmem : τ.substLifetimes (Equiv.swap α ε) ∈ τf := by
    rw [hr]
    exact List.mem_map_of_mem hτ
  exact hεf (Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨_, hmem, hm'⟩))

/-- The lifetime of a `shared-exists` mode. Proof-only. -/
def ExtSubtypeMode.lifetimes : ExtSubtypeMode → Finset Lifetime
  | .sharedExists r => r.toList.toFinset
  | .regular => ∅
  | .fnptr => ∅
  | .sharedStrict => ∅

theorem ExtSubtypeMode.mem_lifetimes {m : ExtSubtypeMode} {x : Lifetime}
    (h : m = .sharedExists (some x)) : x ∈ m.lifetimes := by
  subst h
  simp [ExtSubtypeMode.lifetimes]

/-- `replace_dead(Γ, γ, τ_fn)` avoids a lifetime other than `γ` which `τ_fn` avoids. -/
theorem Value.not_mem_replaceDead_fnPtr {E : LftCtx} {γ x : Lifetime} {τ_fn : Value} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (hv : Value.replaceDead E γ τ_fn = .fnPtr n C τs τ) (hγ : x ≠ γ)
    (hx : x ∉ τ_fn.allLifetimes) :
    x ∉ LftVarConstraint.lifetimes C ∧ (∀ k (hk : k < τs.length), x ∉ τs[k].allLifetimes) ∧
      x ∉ τ.allLifetimes := by
  have hnot : x ∉ (Value.replaceDead E γ τ_fn).allLifetimes := fun hm =>
    (allLifetimes_replaceDead hm).elim hγ (fun h => hx h.1)
  rw [hv] at hnot
  simp only [Value.allLifetimes, Finset.mem_union, not_or] at hnot
  exact ⟨hnot.1.1, fun k hk => Values.not_mem_allLifetimes_getElem hnot.1.2 k hk, hnot.2⟩

/-- The constraints of an opened binder avoid a lifetime the constraints and the opening
    lifetimes avoid. -/
theorem LftVarConstraint.openFree_avoid {βs : List Lifetime} {C : List LftVarConstraint}
    {x : Lifetime} (hC : x ∉ LftVarConstraint.lifetimes C) (hβ : x ∉ βs) :
    ∀ c ∈ LftVarConstraint.openFree (βs.map some) C,
      c.shorter ≠ some x ∧ c.longer ≠ some x := by
  intro c hc
  refine ⟨fun he => ?_, fun he => ?_⟩
  · rcases LftVarConstraint.mem_openFree hc (Or.inl he) with h | h
    · exact hC h
    · exact hβ h
  · rcases LftVarConstraint.mem_openFree hc (Or.inr he) with h | h
    · exact hC h
    · exact hβ h

/-- The opened body avoids a lifetime the body and the opening lifetimes avoid. -/
theorem Value.not_mem_allLifetimes_openBody {βs : List Lifetime} {τ : Value} {x : Lifetime}
    (hτ : x ∉ τ.allLifetimes) (hβ : x ∉ βs) : x ∉ (τ.openBody (βs.map some)).allLifetimes :=
  fun hm => (Value.mem_allLifetimes_openBody hm).elim hτ hβ

namespace ExtLftCtx.AddLive

variable {α : Lifetime} {Γ Γ' : ExtLftCtx}

theorem filterLe_avoids (h : Γ.AddLive α Γ') {μ : Option Lifetime} {Α : LftSet} :
    ∀ β ∈ LftSet.filterLe Γ.ctx μ Α, β ≠ some α := by
  intro β hβ he
  subst he
  exact h.1.not_live (LftSet.mem_filterLe.mp hβ).1

theorem lftComp (h : Γ.AddLive α Γ') {v : Variance} {a b : Option Lifetime}
    (hc : LftComp Γ.ctx v a b) (ha : a ≠ some α) (hb : b ≠ some α) : LftComp Γ'.ctx v a b := by
  have hc' := h.lftComp_erase hc
  rwa [LftCtx.AddLiveAbove.erase_of_ne ha, LftCtx.AddLiveAbove.erase_of_ne hb] at hc'

end ExtLftCtx.AddLive

theorem LftSet.avoid_empty {α : Lifetime} : ∀ β ∈ (∅ : LftSet), β ≠ some α :=
  fun _ hβ => absurd hβ (Finset.notMem_empty _)

theorem LftSet.avoid_insert {α : Lifetime} {β : Option Lifetime} {Α : LftSet}
    (hβ : β ≠ some α) (hΑ : ∀ x ∈ Α, x ≠ some α) : ∀ x ∈ insert β Α, x ≠ some α := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hβ
  · exact hΑ x hx

theorem ExtSubtypeMode.avoid_strict {α : Lifetime} (m : ExtSubtypeMode) :
    ∀ ρ, m.strict = .sharedExists ρ → ρ ≠ some α := by
  intro ρ h
  cases m with
  | regular => cases h
  | fnptr => cases h
  | sharedStrict => cases h
  | sharedExists r => cases h

theorem ExtSubtypeMode.avoid_regular {α : Lifetime} :
    ∀ ρ, ExtSubtypeMode.regular = .sharedExists ρ → ρ ≠ some α := fun _ h => by cases h

theorem ExtSubtypeMode.avoid_fnptr {α : Lifetime} :
    ∀ ρ, ExtSubtypeMode.fnptr = .sharedExists ρ → ρ ≠ some α := fun _ h => by cases h

theorem ExtSubtypeMode.avoid_sharedStrict {α : Lifetime} :
    ∀ ρ, ExtSubtypeMode.sharedStrict = .sharedExists ρ → ρ ≠ some α := fun _ h => by cases h

theorem ExtSubtypeMode.avoid_share {α : Lifetime} (m : ExtSubtypeMode) {β : Option Lifetime}
    (hβ : β ≠ some α) : ∀ ρ, m.share β = .sharedExists ρ → ρ ≠ some α := by
  intro ρ h
  unfold ExtSubtypeMode.share at h
  split at h
  · cases h
  · cases h
    exact hβ

theorem ExtSubtypeMode.avoid_cross {α : Lifetime} {Γ : LftCtx} {m : ExtSubtypeMode}
    (hm : ∀ ρ, m = .sharedExists ρ → ρ ≠ some α) {β : Option Lifetime} (hβ : β ≠ some α) :
    ∀ ρ, m.cross Γ β = .sharedExists ρ → ρ ≠ some α := by
  intro ρ h
  cases m with
  | regular => cases h
  | fnptr => cases h
  | sharedStrict => cases h
  | sharedExists r =>
      simp only [ExtSubtypeMode.cross] at h
      split at h
      · cases h
        exact hm _ rfl
      · split at h
        · cases h
          exact hβ
        · cases h

theorem ExtSubtypeMode.avoid_extAdtMode {α : Lifetime} (T_d : TypeDecl) (j : Nat)
    (m : ExtSubtypeMode) : ∀ ρ, T_d.extAdtMode j m.strict = .sharedExists ρ → ρ ≠ some α := by
  intro ρ h
  unfold TypeDecl.extAdtMode at h
  split at h
  · cases h
  · exact ExtSubtypeMode.avoid_strict m ρ h

/-! ### Adding a fresh live lifetime -/

/-- **Extended subtyping and extended forgettability survive adding a fresh live lifetime**
    `α` to the lifetime context (`ExtLftCtx.AddLive`), when `α` occurs in neither endpoint
    (layout annotations included), nor in the enclosing shared-loan set, the mode or the
    innermost forgotten borrow. The ExtSubtype-Trans and ExtSubtype-FnPtr cases apply the
    induction hypothesis at another fresh lifetime `ε` in `swap(α, ε)(Γ')`, and rename back
    (`ExtSubtype.swap_back`). -/
theorem ExtSubtype.addLive_all {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
      (_ : ExtSubtype D Δ Γ Α m τ τ'), ∀ (α : Lifetime) (Γ' : ExtLftCtx), Γ.AddLive α Γ' →
      (∀ β ∈ Α, β ≠ some α) → (∀ ρ, m = .sharedExists ρ → ρ ≠ some α) →
      α ∉ τ.allLifetimes → α ∉ τ'.allLifetimes → ExtSubtype D Δ Γ' Α m τ τ') ∧
    (∀ {Γ : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
      (_ : ExtForgettable D Δ Γ μ Α inside τ), ∀ (α : Lifetime) (Γ' : ExtLftCtx),
      Γ.AddLive α Γ' → μ ≠ some α → (∀ β ∈ Α, β ≠ some α) → α ∉ τ.allLifetimes →
      ExtForgettable D Δ Γ' μ Α inside τ) := by
  refine ⟨@ExtSubtype.recAll D Δ
      (fun Γ Α m τ τ' _ => ∀ (α : Lifetime) (Γ' : ExtLftCtx), Γ.AddLive α Γ' →
        (∀ β ∈ Α, β ≠ some α) → (∀ ρ, m = .sharedExists ρ → ρ ≠ some α) →
        α ∉ τ.allLifetimes → α ∉ τ'.allLifetimes → ExtSubtype D Δ Γ' Α m τ τ')
      (fun Γ m p τ τ' _ => ∀ (α : Lifetime) (Γ' : ExtLftCtx), Γ.AddLive α Γ' →
        (∀ ρ, m = .sharedExists ρ → ρ ≠ some α) →
        α ∉ τ.allLifetimes → α ∉ τ'.allLifetimes → ExtSubtypeV D Δ Γ' m p τ τ')
      (fun Γ μ Α inside τ _ => ∀ (α : Lifetime) (Γ' : ExtLftCtx), Γ.AddLive α Γ' →
        μ ≠ some α → (∀ β ∈ Α, β ≠ some α) → α ∉ τ.allLifetimes →
        ExtForgettable D Δ Γ' μ Α inside τ)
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
      (fun Γ Α m τ τ' _ => ∀ (α : Lifetime) (Γ' : ExtLftCtx), Γ.AddLive α Γ' →
        (∀ β ∈ Α, β ≠ some α) → (∀ ρ, m = .sharedExists ρ → ρ ≠ some α) →
        α ∉ τ.allLifetimes → α ∉ τ'.allLifetimes → ExtSubtype D Δ Γ' Α m τ τ')
      (fun Γ m p τ τ' _ => ∀ (α : Lifetime) (Γ' : ExtLftCtx), Γ.AddLive α Γ' →
        (∀ ρ, m = .sharedExists ρ → ρ ≠ some α) →
        α ∉ τ.allLifetimes → α ∉ τ'.allLifetimes → ExtSubtypeV D Δ Γ' m p τ τ')
      (fun Γ μ Α inside τ _ => ∀ (α : Lifetime) (Γ' : ExtLftCtx), Γ.AddLive α Γ' →
        μ ≠ some α → (∀ β ∈ Α, β ≠ some α) → α ∉ τ.allLifetimes →
        ExtForgettable D Δ Γ' μ Α inside τ)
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
    intro _ _ _ _ _ _ he₀ he₁ hnf φ Γ' hE _ _ _ _
    exact .refl he₀ he₁ (hE.noForbidden hnf)
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ φ Γ' _ _ _ _ _
    exact .literalValue he₀ he₁
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ _ _ ih₀ ih₁ φ Γ' hE hΑ hm hτ₀ hτ₂
    obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset (Γ.lifetimes ∪ Γ.exists ∪ {φ} ∪
      v₀.allLifetimes ∪ v₁.allLifetimes ∪ v₂.allLifetimes ∪ Α.lifetimes ∪ m.lifetimes)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hε
    obtain ⟨⟨⟨⟨⟨⟨hεΓ, hεφ⟩, hε₀⟩, hε₁⟩, hε₂⟩, hεΑ⟩, hεm⟩ := hε
    have hE' := hE.swap (α := φ) (ε := ε) (by simp only [Finset.mem_union, not_or]; exact hεΓ)
    have hΑε : ∀ β ∈ Α, β ≠ some ε := fun β hβ he => hεΑ (by
      subst he
      exact Finset.mem_biUnion.mpr ⟨_, hβ, by simp⟩)
    have hmε : ∀ ρ, m = .sharedExists ρ → ρ ≠ some ε := fun ρ hρ he => hεm (by
      subst he
      exact ExtSubtypeMode.mem_lifetimes hρ)
    have k₀ := ih₀ ε _ hE'.sealed hΑε hmε hε₀ hε₁
    have k₁ := ih₁ ε _ hE'.sealed hΑε hmε hε₁ hε₂
    exact ExtSubtype.swap_back (.transRule k₀ k₁)
      (fun x hx => ⟨fun he => hΑ _ hx (he ▸ rfl), fun he => hΑε _ hx (he ▸ rfl)⟩)
      (fun x hx => ⟨fun he => hm _ hx (he ▸ rfl), fun he => hmε _ hx (he ▸ rfl)⟩)
      ⟨hτ₀, hε₀⟩ ⟨hτ₂, hε₂⟩
  case mutBorrow =>
    intro _ _ m _ _ _ _ _ _ _ _ he₀ he₁ hge hnf _ _ ihp ihc φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    refine .mutBorrow rfl rfl (hE.lftLe hge hτ'.1.1)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩
      (ihp φ _ hE.sealed LftSet.avoid_empty (ExtSubtypeMode.avoid_strict m) hτ'.1.2 hτ.1.2) ?_
    rw [hE.filterLe_eq hτ.1.1 hΑ]
    exact ihc φ _ hE hE.filterLe_avoids (ExtSubtypeMode.avoid_strict m) hτ.2 hτ'.2
  case shrBorrow =>
    intro _ _ m _ _ _ _ _ _ he₀ he₁ hge hnf _ ih φ Γ' hE _ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    exact .shrBorrow rfl rfl (hE.lftLe hge hτ'.1) ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩
      (ih φ _ hE.sealed LftSet.avoid_empty (ExtSubtypeMode.avoid_share m hτ'.1) hτ.2 hτ'.2)
  case mutLoan =>
    intro _ _ m _ _ _ _ _ _ he₀ he₁ hle hnf _ ih φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    exact .mutLoan rfl rfl (hE.lftLe hle hτ.1) ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩
      (ih φ _ hE.sealed hΑ (ExtSubtypeMode.avoid_strict m) hτ.2 hτ'.2)
  case resBorrow =>
    intro _ _ m _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle hge hnf _ _ ihp ihf φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    refine .resBorrow rfl rfl (hE.lftLe hle hτ.1.1.1) (hE.lftLe hge hτ'.1.2)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2.1, hE.notForbidden hnf.2.2.1,
        hE.notForbidden hnf.2.2.2⟩ ?_
      (ihf φ _ hE.sealed LftSet.avoid_empty (ExtSubtypeMode.avoid_strict m) hτ'.2 hτ.2)
    rw [hE.filterLe_eq hτ.1.2 hΑ]
    exact ihp φ _ hE.sealed hE.filterLe_avoids (ExtSubtypeMode.avoid_strict m) hτ.1.1.2
      hτ'.1.1.2
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf φ Γ' hE _ _ hτ _
    subst he₀
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    exact .resBorrowActivate rfl he₁ hne (hE.lftDead hdead hτ.1.1.1) (hE.notForbidden hnf)
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf φ Γ' hE _ _ _ _
    exact .resBorrowRight he₀ he₁ ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩
  case resLoan =>
    intro _ _ m _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle hnf _ _ _ ihp ihc ihf φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    refine .resLoan rfl rfl (hE.lftLe hge hτ'.1.1.1.1) (hE.lftLe hle hτ.1.2)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2.1, hE.notForbidden hnf.2.2.1,
        hE.notForbidden hnf.2.2.2⟩
      (ihp φ _ hE.sealed LftSet.avoid_empty (ExtSubtypeMode.avoid_strict m) hτ'.1.1.1.2
        hτ.1.1.1.2) ?_
      (ihf φ _ hE.sealed hΑ (ExtSubtypeMode.avoid_strict m) hτ.2 hτ'.2)
    rw [hE.filterLe_eq hτ.1.1.1.1 hΑ]
    exact ihc φ _ hE hE.filterLe_avoids (ExtSubtypeMode.avoid_strict m) hτ.1.1.2 hτ'.1.1.2
  case resLoanActivate =>
    intro _ _ m _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hle hnf hcf _ _ ihF ihf φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    refine .resLoanActivate rfl rfl hne (hE.lftDead hdead hτ.1.1.1.1) (hE.lftLe hle hτ.1.2)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩ hcf
      (ihF φ _ hE (by simp) LftSet.avoid_empty ?_)
      (ihf φ _ hE.sealed hΑ (ExtSubtypeMode.avoid_strict m) hτ.2 hτ'.2)
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt]
    exact ⟨⟨hτ.1.1.1.1, hτ.1.1.1.2⟩, hτ.1.1.2⟩
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf φ Γ' hE _ _ _ hτ'
    subst he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ'
    exact .resLoanDeadRight he₀ rfl hne (hE.lftDead hdead hτ'.1.1.1.1) (hE.notForbidden hnf)
      (hE.noForbidden hnfp) (hE.noForbidden hnfc) hpc hcf
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    exact .shrLoan rfl rfl (hE.lftLe hle hτ.1) ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩
      (ih φ _ (hE.restrict hτ.1) (LftSet.avoid_insert hτ'.1 hΑ) hm hτ.2 hτ'.2)
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hβ hle hnf _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    exact .shrLoanSubsumed rfl rfl hne hβ (hE.lftLe hle hτ.1)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩ (ih φ _ (hE.restrict hτ.1) hΑ hm hτ.2 hτ')
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes] at hτ hτ'
    exact .box rfl rfl (ih φ _ hE hΑ hm hτ hτ')
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hcp hfn ihF φ Γ' hE hΑ _ hτ _
    subst he₀
    exact .bot rfl he₁ (ihF φ _ hE (by simp) hΑ hτ) hcp hfn
  case mutLoanDeadLeft =>
    intro _ _ m _ _ _ _ _ he₀ he₁ hne hdead _ ih φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    exact .mutLoanDeadLeft rfl rfl hne (hE.lftDead hdead hτ.1)
      (ih φ _ hE hΑ (ExtSubtypeMode.avoid_strict m) hτ.2 hτ')
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hdead _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    exact .shrLoanDeadLeft rfl rfl hne (hE.lftDead hdead hτ.1)
      (ih φ _ (hE.restrict hτ.1) hΑ hm hτ.2 hτ')
  case mutLoanRight =>
    intro _ _ m _ _ _ _ _ he₀ he₁ hne hnf _ _ ih ihF φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ'
    exact .mutLoanRight rfl rfl hne (hE.notForbidden hnf)
      (ih φ _ (hE.sealed.kill hτ'.1) hΑ (ExtSubtypeMode.avoid_strict m) hτ hτ'.2)
      (ihF φ _ hE (by simp) hΑ hτ)
  case mutLoanSame =>
    intro _ _ m _ _ _ _ _ he₀ he₁ hnf _ ih φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ'
    exact .mutLoanSame rfl rfl (hE.notForbidden hnf)
      (ih φ _ hE.sealed hΑ (ExtSubtypeMode.avoid_strict m) hτ hτ'.2)
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ'
    exact .shrLoanRight rfl rfl (hE.notForbidden hnf)
      (ih φ _ (hE.restrict hτ'.1) (LftSet.avoid_insert hτ'.1 hΑ) hm hτ hτ'.2)
  case tuple =>
    intro _ _ _ _ _ _ _ Γs he₀ he₁ hlen hsplit hlenΓ _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes] at hτ hτ'
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .tuple rfl rfl hlen hsplit' (by simp only [List.length_map]; omega) (fun i hi => ?_)
    simp only [List.getElem_map]
    exact ih i hi φ _ (hEk i (by omega)) hΑ hm (Values.not_mem_allLifetimes_getElem hτ i hi)
      (Values.not_mem_allLifetimes_getElem hτ' i (by omega))
  case adt =>
    intro _ _ m _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ _ ih φ Γ' hE _ _ hτ hτ'
    subst he₀ he₁
    obtain ⟨hαs, hτs⟩ := Value.not_mem_allLifetimes_adt hτ
    obtain ⟨hαs', hτs'⟩ := Value.not_mem_allLifetimes_adt hτ'
    exact .adt rfl rfl hd hlenα hlenτ
      (fun i hi => hE.lftComp (hcomp i hi) (hαs _ (List.getElem_mem hi))
        (hαs' _ (List.getElem_mem (by omega))))
      (fun i hi => ⟨hE.notForbidden (hnfα i hi).1, hE.notForbidden (hnfα i hi).2⟩)
      (fun j hj => ⟨hE.noForbidden (hnfτ j hj).1, hE.noForbidden (hnfτ j hj).2⟩)
      (fun j hj => ih j hj φ _ hE.sealed (ExtSubtypeMode.avoid_extAdtMode _ j m)
        (Values.not_mem_allLifetimes_getElem hτs j hj)
        (Values.not_mem_allLifetimes_getElem hτs' j (by omega)))
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ Γs he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ hτ'
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .cons rfl rfl hlenτ hc hlenυ hsplit' (by simp only [List.length_map]; omega)
      (fun k hk => ?_)
    simp only [List.getElem_map]
    exact ih k hk φ _ (hEk k (by omega)) hΑ hm (Values.not_mem_allLifetimes_getElem hτ.2 k hk)
      (Values.not_mem_allLifetimes_getElem hτ'.2 k (by omega))
  case consAdt =>
    intro Γ _ _ _ _ _ _ _ _ _ _ _ _ γs Γs he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ
    obtain ⟨hαs', hτs'⟩ := Value.not_mem_allLifetimes_adt hτ'
    have hγφ : ∀ g ∈ γs.map some, g ≠ some φ := by
      intro g hg he
      subst he
      obtain ⟨γ, hγ, he⟩ := List.mem_map.mp hg
      simp only [Option.some.injEq] at he
      subst he
      exact hE.2.2.2.1 (hsub (List.mem_toFinset.mpr hγ))
    have hτf := TypeDecl.not_mem_allLifetimes_fieldTypes hf hαs'
      (fun τ hτ hm => hτs' (Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hm⟩))) hγφ
    have hE₁ : (Γ.withExists (Γ.exists \ γs.toFinset)).AddLive φ
        (Γ'.withExists (Γ'.exists \ γs.toFinset)) := by
      rw [hE.2.1]
      exact hE.withExists (fun hm => hE.2.2.2.1 (Finset.mem_sdiff.mp hm).1)
    obtain ⟨hsplit', hEk⟩ := hE₁.split hsplit
    refine .consAdt rfl rfl hd hlenα hlenτ hc hn hlenγ (by rw [hE.2.1]; exact hsub) hnodup
      (fun i hi => hE.notForbidden (hnfα i hi)) (fun j hj => hE.noForbidden (hnfτ j hj)) hf
      hlenυ hsplit' (by simp only [List.length_map]; omega) (fun k hk hk' => ?_)
    simp only [List.getElem_map]
    exact ih k hk hk' φ _ (hEk k (by omega)) hΑ hm
      (Values.not_mem_allLifetimes_getElem hτ.2 k hk) (hτf _ (List.getElem_mem hk'))
  case adtStruct =>
    intro Γ _ _ _ _ _ _ _ _ _ _ _ γs Γs he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    obtain ⟨hαs, hτs⟩ := Value.not_mem_allLifetimes_adt hτ
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ'
    have hγφ : ∀ g ∈ γs.map some, g ≠ some φ := by
      intro g hg he
      subst he
      obtain ⟨γ, hγ, he⟩ := List.mem_map.mp hg
      simp only [Option.some.injEq] at he
      subst he
      exact hE.2.2.2.1 (hsub (List.mem_toFinset.mpr hγ))
    have hτf := TypeDecl.not_mem_allLifetimes_fieldTypes hf hαs
      (fun τ hτ hm => hτs (Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hm⟩))) hγφ
    have hE₁ : (Γ.withExists (Γ.exists \ γs.toFinset)).AddLive φ
        (Γ'.withExists (Γ'.exists \ γs.toFinset)) := by
      rw [hE.2.1]
      exact hE.withExists (fun hm => hE.2.2.2.1 (Finset.mem_sdiff.mp hm).1)
    obtain ⟨hsplit', hEk⟩ := hE₁.split hsplit
    refine .adtStruct rfl rfl hd hlenα hctor hlenτ hc hlenγ (by rw [hE.2.1]; exact hsub)
      hnodup (fun i hi => hE.notForbidden (hnfα i hi)) (fun j hj => hE.noForbidden (hnfτ j hj))
      hf hlenυ hsplit' (by simp only [List.length_map]; omega) (fun k hk hk' => ?_)
    simp only [List.getElem_map]
    exact ih k hk hk' φ _ (hEk k (by omega)) hΑ hm (hτf _ (List.getElem_mem hk'))
      (Values.not_mem_allLifetimes_getElem hτ'.2 k hk)
  case fnPtr =>
    intro Γ _ _ _ Α m τ_fn τ'_fn γ δ _ _ C C' τs τs' τ τ' βs ιs hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen
      hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret φ Γ' hE hΑ hm hτ hτ'
    subst hΓ₁ hΓ₂ hΓ₃
    obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset (Γ.lifetimes ∪ Γ.exists ∪ {φ, γ, δ} ∪
      βs.toFinset ∪ ιs.toFinset ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes ∪ Α.lifetimes ∪
      m.lifetimes)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
      not_or] at hε
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hεΓ, hεX⟩, hεφ, hεγ, hεδ⟩, hεβ⟩, hει⟩, hε₀⟩, hε₁⟩, hεΑ⟩, hεm⟩ := hε
    have hE' := hE.swap (α := φ) (ε := ε) (by simp only [Finset.mem_union, not_or]; exact ⟨hεΓ, hεX⟩)
    have hΑε : ∀ β ∈ Α, β ≠ some ε := fun β hβ he => hεΑ (by
      subst he
      exact Finset.mem_biUnion.mpr ⟨_, hβ, by simp⟩)
    have hmε : ∀ ρ, m = .sharedExists ρ → ρ ≠ some ε := fun ρ hρ he => hεm (by
      subst he
      exact ExtSubtypeMode.mem_lifetimes hρ)
    simp only [Finset.mem_union, not_or] at hγ
    obtain ⟨hεC, hετs, hετ⟩ := Value.not_mem_replaceDead_fnPtr hv₀ hεγ hε₀
    obtain ⟨hεC', hετs', hετ'⟩ := Value.not_mem_replaceDead_fnPtr hv₁ hεγ hε₁
    have hE₁ := hE'.sealed.freshBelow (γ := γ) (fun he => hεγ he.symm)
    have hE₂ := hE₁.extend hεβ (LftVarConstraint.openFree_avoid hεC' hεβ)
    have hE₃ := hE₂.freshBelow (γ := δ) (fun he => hεδ he.symm)
    have hfn : ExtSubtype D Δ (Γ'.substLifetimes (Equiv.swap φ ε)) Α m τ_fn τ'_fn := by
      refine .fnPtr (hE'.noForbidden hnf₀) (hE'.noForbidden hnf₁) ?_ rfl
        (by rw [hE'.replaceDead_eq γ hε₀]; exact hv₀) (by rw [hE'.replaceDead_eq γ hε₁]; exact hv₁)
        hlen ?_ hC' rfl ?_ rfl hιlen (fun ι hι => hE₃.1.live_of (hιlive ι hι)) hC
        (fun c hc => hE₃.lftLe (hsat c hc) (LftVarConstraint.openFree_avoid hεC hει c hc).1)
        (fun k hk => ihargs k hk ε _ hE₃ LftSet.avoid_empty ExtSubtypeMode.avoid_fnptr
          (Value.not_mem_allLifetimes_openBody (hετs' k (by omega)) hεβ)
          (Value.not_mem_allLifetimes_openBody (hετs k hk) hει))
        (ihret ε _ hE₃ LftSet.avoid_empty ExtSubtypeMode.avoid_fnptr
          (Value.not_mem_allLifetimes_openBody hετ hει)
          (Value.not_mem_allLifetimes_openBody hετ' hεβ))
      · simp only [Finset.mem_union, not_or]
        refine ⟨⟨fun hmem => ?_, hγ.1.2⟩, hγ.2⟩
        rcases Finset.mem_insert.mp (hE'.lifetimes_subset hmem) with he | hmem
        · exact hεγ he.symm
        · exact hγ.1.1 hmem
      · refine ⟨hfr.1, hfr.2.1, Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
        obtain ⟨hxβ, hx⟩ := Finset.mem_inter.mp hx
        refine Finset.eq_empty_iff_forall_notMem.mp hfr.2.2 x (Finset.mem_inter.mpr ⟨hxβ, ?_⟩)
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with (hx | hx) | hx
        · rcases Finset.mem_insert.mp (hE₁.lifetimes_subset hx) with he | hx
          · subst he
            exact absurd (List.mem_toFinset.mp hxβ) hεβ
          · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx
      · simp only [Finset.mem_union, not_or] at hδ ⊢
        refine ⟨⟨fun hmem => ?_, hδ.1.2⟩, hδ.2⟩
        rcases Finset.mem_insert.mp (hE₂.lifetimes_subset hmem) with he | hmem
        · exact hεδ he.symm
        · exact hδ.1.1 hmem
    exact ExtSubtype.swap_back hfn
      (fun x hx => ⟨fun he => hΑ _ hx (he ▸ rfl), fun he => hΑε _ hx (he ▸ rfl)⟩)
      (fun x hx => ⟨fun he => hm _ hx (he ▸ rfl), fun he => hmε _ hx (he ▸ rfl)⟩)
      ⟨hτ, hε₀⟩ ⟨hτ', hε₁⟩
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ hne φ Γ' _ _ _ _ _
    exact .symbolicElim he₀ he₁ hne
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne _ ih φ Γ' hE hΑ hm _ _
    exact .symbolicSubtype he₀ he₁ hne
      (ih φ _ hE hΑ hm (by simp [Value.allLifetimes]) (by simp [Value.allLifetimes]))
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ hτ'
    exact .ifThenElse rfl rfl (ih₀ φ _ hE hΑ hm hτ.1 hτ'.1) (ih₁ φ _ hE hΑ hm hτ.2 hτ'.2)
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hsh _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    exact .sharedShrLoanLeft rfl rfl hsh (ih φ _ (hE.restrict hτ.1) hΑ hm hτ.2 hτ')
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hsh hc φ Γ' _ _ _ _ _
    exact .sharedBot he₀ he₁ hsh hc
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hsh hnf _ ih φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ'
    exact .sharedMutLoanRight rfl rfl hsh (hE.notForbidden hnf)
      (ih φ _ (hE.sealed.kill hτ'.1) hΑ ExtSubtypeMode.avoid_sharedStrict hτ hτ'.2)
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hge hle hnf hp _ _ ihc ihf φ Γ' hE hΑ _ hτ
      hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    refine .sharedResLoan rfl rfl hsh (hE.lftLe hge hτ'.1.1.1.1) (hE.lftLe hle hτ.1.2)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2.1, hE.notForbidden hnf.2.2.1,
        hE.notForbidden hnf.2.2.2⟩ hp ?_
      (ihf φ _ hE.sealed hΑ ExtSubtypeMode.avoid_sharedStrict hτ.2 hτ'.2)
    rw [hE.filterLe_eq hτ.1.1.1.1 hΑ]
    exact ihc φ _ hE hE.filterLe_avoids ExtSubtypeMode.avoid_sharedStrict hτ.1.1.2 hτ'.1.1.2
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hdead hnf hpc hcf φ Γ' hE _ _ hτ _
    subst he₀
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    exact .sharedResLoanActivate rfl he₁ hsh (hE.lftDead hdead hτ.1.1.1.1)
      (hE.notForbidden hnf) hpc hcf
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hnf hcp _ ihc φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    refine .mutBorrowExists rfl rfl hmρ (hE.lftLe hge hτ'.1.1)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩ hcp ?_
    rw [hE.filterLe_eq hτ.1.1 hΑ, hE.cross_eq hm hτ'.1.1]
    exact ihc φ _ hE hE.filterLe_avoids (ExtSubtypeMode.avoid_cross hm hτ'.1.1) hτ.2 hτ'.2
  case sharedMutLoanExists =>
    intro _ _ _ _ _ ρ _ _ _ _ he₀ he₁ hmρ hle hnf _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    exact .sharedMutLoanExists rfl rfl hmρ (hE.lftLe hle (hm ρ hmρ))
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2.1, hE.notForbidden hnf.2.2⟩
      (ih φ _ hE.sealed hΑ ExtSubtypeMode.avoid_sharedStrict hτ.2 hτ'.2)
  case sharedResLoanExists =>
    intro _ _ _ _ _ ρ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hle hnf hcp _ _ ihc ihf φ Γ' hE hΑ hm
      hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    refine .sharedResLoanExists rfl rfl hmρ (hE.lftLe hge hτ'.1.1.1.1)
      (hE.lftLe hle (hm ρ hmρ))
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2.1, hE.notForbidden hnf.2.2.1,
        hE.notForbidden hnf.2.2.2.1, hE.notForbidden hnf.2.2.2.2⟩ hcp ?_
      (ihf φ _ hE.sealed hΑ ExtSubtypeMode.avoid_sharedStrict hτ.2 hτ'.2)
    rw [hE.filterLe_eq hτ.1.1.1.1 hΑ, hE.cross_eq hm hτ'.1.1.1.1]
    exact ihc φ _ hE hE.filterLe_avoids (ExtSubtypeMode.avoid_cross hm hτ'.1.1.1.1) hτ.1.1.2
      hτ'.1.1.2
  case sharedResBorrowExists =>
    intro _ _ _ _ _ ρ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle hge hnf hcp hcf φ Γ' hE _ hm _ hτ'
    subst he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ'
    exact .sharedResBorrowExists he₀ rfl hmρ (hE.lftLe hle (hm ρ hmρ)) (hE.lftLe hge hτ'.1.2)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2.1, hE.notForbidden hnf.2.2.1,
        hE.notForbidden hnf.2.2.2.1, hE.notForbidden hnf.2.2.2.2⟩ hcp hcf
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hd hctor hsv hlenα hlenτ hnfα hnfτ hnfρ hf φ Γ' hE _ _ _ _
    exact .sharedAdtStructView he₀ he₁ hmρ hd hctor hsv hlenα hlenτ
      (fun i hi => hE.notForbidden (hnfα i hi)) (fun j hj => hE.noForbidden (hnfτ j hj))
      (hE.notForbidden hnfρ) hf
  case sharedConsAdtView =>
    intro _ _ _ _ _ ρ _ T_d n _ _ _ _ _ Γs he₀ he₁ hmρ hd hn hlenα hlenτ hc hnfα hnfτ hnfρ hf
      hlenυ hsplit hlenΓ _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ
    obtain ⟨hαs', hτs'⟩ := Value.not_mem_allLifetimes_adt hτ'
    have hρφ : ∀ g ∈ T_d.existsArgs n ρ, g ≠ some φ := by
      intro g hg
      simp only [TypeDecl.existsArgs] at hg
      rw [List.eq_of_mem_replicate hg]
      exact hm ρ hmρ
    have hτf := TypeDecl.not_mem_allLifetimes_fieldTypes hf hαs'
      (fun τ hτ hm => hτs' (Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hm⟩))) hρφ
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .sharedConsAdtView rfl rfl hmρ hd hn hlenα hlenτ hc
      (fun i hi => hE.notForbidden (hnfα i hi)) (fun j hj => hE.noForbidden (hnfτ j hj))
      (hE.notForbidden hnfρ) hf hlenυ hsplit' (by simp only [List.length_map]; omega)
      (fun k hk hk' => ?_)
    simp only [List.getElem_map]
    exact ih k hk hk' φ _ (hEk k (by omega)) hΑ hm
      (Values.not_mem_allLifetimes_getElem hτ.2 k hk) (hτf _ (List.getElem_mem hk'))
  case covariant =>
    intro _ _ _ _ _ ih φ Γ' hE hm hτ hτ'
    exact .covariant (ih φ _ hE LftSet.avoid_empty hm hτ hτ')
  case contravariant =>
    intro _ _ _ _ _ ih φ Γ' hE hm hτ hτ'
    exact .contravariant (ih φ _ hE LftSet.avoid_empty hm hτ' hτ)
  case invariant =>
    intro _ _ _ _ _ _ ih₁ ih₂ φ Γ' hE hm hτ hτ'
    exact .invariant (ih₁ φ _ hE LftSet.avoid_empty hm hτ hτ')
      (ih₂ φ _ hE LftSet.avoid_empty hm hτ' hτ)
  case fVar =>
    intro _ _ _ _ _ _ hv htv φ Γ' _ _ _ _
    exact .var hv htv
  case fBox =>
    intro _ _ _ _ _ _ hv _ ih φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes] at hτ
    exact .box rfl (ih φ _ hE hμ hΑ hτ)
  case fLit =>
    intro _ _ _ _ _ _ hv φ Γ' _ _ _ _
    exact .lit hv
  case fShrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf φ Γ' hE _ _ _
    exact .shrBorrow hv (hE.noForbidden hnf)
  case fBot =>
    intro _ _ _ _ _ _ hv φ Γ' _ _ _ _
    exact .bot hv
  case fFnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf φ Γ' hE _ _ _
    exact .fnPtr hv (hE.noForbidden hnf)
  case fTuple =>
    intro _ _ _ _ _ _ Γs hv hsplit hlenΓ _ ih φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes] at hτ
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .tuple rfl hsplit' (by simp only [List.length_map]; omega) (fun i hi => ?_)
    simp only [List.getElem_map]
    exact ih i hi φ _ (hEk i (by omega)) hμ hΑ (Values.not_mem_allLifetimes_getElem hτ i hi)
  case fMutLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    exact .mutLoan rfl (hE.notForbidden hnf) (ih φ _ hE.sealed hμ hΑ hτ.2)
      (hor.imp_right fun hd => hE.lftDead hd hτ.1)
  case fShrLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    refine .shrLoan rfl (hE.notForbidden hnf)
      (ih φ _ (hE.restrict hτ.1) hμ (LftSet.avoid_insert hτ.1 hΑ) hτ.2) ?_
    rcases hor with h | h | ⟨γ, hγ, hnfγ, hβγ⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (hE.lftDead h hτ.1))
    · exact Or.inr (Or.inr ⟨γ, hγ, hE.notForbidden hnfγ, hE.lftLe hβγ hτ.1⟩)
  case fMutBorrow =>
    intro _ _ _ _ _ _ _ _ hv hnf _ _ ihs ihf φ Γ' hE _ hΑ hτ
    subst hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    refine .mutBorrow rfl (hE.notForbidden hnf)
      (ihs φ _ (hE.kill hτ.1.1) LftSet.avoid_empty ExtSubtypeMode.avoid_regular hτ.2 hτ.1.2) ?_
    rw [hE.filterLe_eq hτ.1.1 hΑ]
    exact ihf φ _ hE hτ.1.1 hE.filterLe_avoids hτ.2
  case fResBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    refine .resBorrow rfl (ih φ _ hE hμ hΑ ?_)
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt]
    exact ⟨⟨hτ.1.2, hτ.2⟩, hτ.1.1.2⟩
  case fResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ih₁ ih₂ φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    refine .resLoan rfl (ih₁ φ _ hE hμ hΑ ?_) (ih₂ φ _ hE hμ hΑ ?_)
    · simp only [Value.allLifetimes, Finset.mem_union, not_or,
        LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt]
      exact ⟨⟨hτ.1.1.1.1, hτ.1.1.1.2⟩, hτ.1.1.2⟩
    · simp only [Value.allLifetimes, Finset.mem_union, not_or,
        LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt]
      exact ⟨hτ.1.2, hτ.2⟩
  case fAdt =>
    intro _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hnfα hnfτ hlft _ ih φ Γ' hE _ _ hτ
    subst hv
    obtain ⟨hαs, hτs⟩ := Value.not_mem_allLifetimes_adt hτ
    exact .adt rfl hd hlenα hlenτ (fun i hi => hE.notForbidden (hnfα i hi))
      (fun j hj => hE.noForbidden (hnfτ j hj)) (hE.adtLftForgettable hαs hlft)
      (fun j hj hf => ih j hj hf φ _ hE.sealed (by simp) LftSet.avoid_empty
        (Values.not_mem_allLifetimes_getElem hτs j hj))
  case fCons =>
    intro _ _ _ _ _ _ _ _ _ _ Γs hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .cons rfl hd hlenτ hn hlenυ hsplit' (by simp only [List.length_map]; omega)
      (fun k hk => ?_)
    simp only [List.getElem_map]
    exact ih k hk φ _ (hEk k (by omega)) hμ hΑ (Values.not_mem_allLifetimes_getElem hτ.2 k hk)
  case fConsExists =>
    intro Γ _ μ _ _ _ _ _ _ _ _ γs Γs hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ hsplit hlenΓ _
      ih φ Γ' hE hμ hΑ hτ
    subst hΓ hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ
    have hC : ∀ c ∈ LftOptConstraint.leEach μ γs, c.shorter ≠ some φ ∧ c.longer ≠ some φ := by
      intro c hc
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hc
      refine ⟨hμ, fun he => ?_⟩
      simp only [Option.some.injEq] at he
      subst he
      exact hE.2.2.2.1 (hsub (List.mem_toFinset.mpr hγ))
    have hE₁ : ((Γ.withExists (Γ.exists \ γs.toFinset)).extendC
        (LftOptConstraint.leEach μ γs)).AddLive φ
        ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ γs)) := by
      rw [hE.2.1]
      exact (hE.withExists (fun hm => hE.2.2.2.1 (Finset.mem_sdiff.mp hm).1)).extendC hC
    obtain ⟨hsplit', hEk⟩ := hE₁.split hsplit
    refine .consExists rfl hd hlenτ hn hlenυ hlenγ (by rw [hE.2.1]; exact hsub) hnodup rfl
      hsplit' (by simp only [List.length_map]; omega) (fun k hk => ?_)
    simp only [List.getElem_map]
    exact ih k hk φ _ (hEk k (by omega)) hμ hΑ (Values.not_mem_allLifetimes_getElem hτ.2 k hk)
  case fStruct =>
    intro _ _ _ _ _ _ _ _ _ _ Γs hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ _ ih φ Γ'
      hE hμ hΑ hτ
    subst hv
    obtain ⟨hαs, hτs⟩ := Value.not_mem_allLifetimes_adt hτ
    have hτf := TypeDecl.not_mem_allLifetimes_fieldTypes hf hαs
      (fun τ hτ hm => hτs (Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hm⟩)))
      (fun g hg => absurd hg List.not_mem_nil)
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .struct rfl hd hlenα hlenτ hone hnoex (fun i hi => hE.notForbidden (hnfα i hi))
      (fun j hj => hE.noForbidden (hnfτ j hj)) hf hsplit'
      (by simp only [List.length_map]; exact hlenΓ) (fun k hk hk' => ?_)
    have hk₀ : k < Γs.length := by simpa using hk
    simp only [List.getElem_map]
    exact ih k hk₀ hk' φ _ (hEk k hk₀) hμ hΑ (hτf _ (List.getElem_mem hk'))
  case fSymbolic =>
    intro _ _ _ _ _ _ _ hv φ Γ' _ _ _ _
    exact .symbolic hv
  case fIfThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ
    exact .ifThenElse rfl (ih₀ φ _ hE hμ hΑ hτ.1) (ih₁ φ _ hE hμ hΑ hτ.2)

/-- **Reviving a fresh lifetime in extended subtyping** (`ExtSubtype.addLive_all`): the
    lifetime `α`, fresh for the context, is made live, in any extended context whose bindable
    and consumed lifetimes, mode, enclosing set and endpoints (layout annotations included) do
    not mention `α`. -/
theorem ExtSubtype.addLive_fresh {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : ExtLftCtx}
    {α : Lifetime} {Α : LftSet} {m : ExtSubtypeMode} {τ₀ τ₁ : Value}
    (hfresh : Γ.ctx.fresh α) (hX : α ∉ Γ.exists) (hY : α ∉ Γ.consumed)
    (hctx : Γ'.ctx = Γ.ctx.addLive α) (hex : Γ'.exists = Γ.exists)
    (hco : Γ'.consumed = Γ.consumed)
    (hm : ∀ ρ, m = .sharedExists ρ → ρ ≠ some α) (hΑ : ∀ β ∈ Α, β ≠ some α)
    (h₀ : α ∉ τ₀.allLifetimes) (h₁ : α ∉ τ₁.allLifetimes)
    (h : ExtSubtype D Δ Γ Α m τ₀ τ₁) :
    ExtSubtype D Δ Γ' Α m τ₀ τ₁ :=
  ExtSubtype.addLive_all.1 h α Γ'
    ⟨hctx ▸ LftCtx.addLive_addLiveAbove hfresh, hex, hco, hX, hY⟩ hΑ hm h₀ h₁

/-- **Reviving a fresh lifetime in extended forgettability** (`ExtSubtype.addLive_all`). -/
theorem ExtForgettable.addLive_fresh {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : ExtLftCtx}
    {α : Lifetime} {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (hfresh : Γ.ctx.fresh α) (hX : α ∉ Γ.exists) (hY : α ∉ Γ.consumed)
    (hctx : Γ'.ctx = Γ.ctx.addLive α) (hex : Γ'.exists = Γ.exists)
    (hco : Γ'.consumed = Γ.consumed)
    (hμ : μ ≠ some α) (hΑ : ∀ β ∈ Α, β ≠ some α) (hτ : α ∉ τ.allLifetimes)
    (h : ExtForgettable D Δ Γ μ Α inside τ) :
    ExtForgettable D Δ Γ' μ Α inside τ :=
  ExtSubtype.addLive_all.2 h α Γ'
    ⟨hctx ▸ LftCtx.addLive_addLiveAbove hfresh, hex, hco, hX, hY⟩ hμ hΑ hτ

/-- **Moving layout annotations binds nothing**: a well-formed type and its renaming along a
    permutation fixing its lifetimes outside the layout annotations are related both ways by
    extended subtyping in `ext(Γ₀)`, in every mode. -/
theorem ExtSubtype.substLifetimes_layout {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {ρ : Equiv.Perm Lifetime} {a : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hfix : ∀ x ∈ a.lifetimes, ρ x = x) :
    ExtSubtype D Δ (.ext Γ₀) Α m a (a.substLifetimes ρ) ∧
      ExtSubtype D Δ (.ext Γ₀) Α m (a.substLifetimes ρ) a := by
  have hle : Value.LayoutEquivalent D a (a.substLifetimes ρ) := by
    rw [Value.substLifetimes_eq_mapOpt]
    exact Value.layoutEquivalent_mapOptLifetimes hD (k := Option.map ρ) rfl a hwa.toL
      (hwa.closed _) (fun x hx => by rw [Option.map_some, hfix x hx])
  have hwa' := Value.WellFormed.substLifetimes ρ hwa
  have key := fun m' : SubtypeMode =>
    hle.subtypeRecCS hD m' Δ Γ₀ Α (hwa.closed _) (hwa'.closed _) hwa.toL hwa'.toL
  cases m with
  | regular => exact ⟨(key .regular).1.toExt, (key .regular).2.toExt⟩
  | fnptr => exact ⟨(key .fnptr).1.toExt, (key .fnptr).2.toExt⟩
  | sharedStrict => exact ⟨(key .shared).1.toExt, (key .shared).2.toExt⟩
  | sharedExists r =>
    have hsh : (ExtSubtypeMode.sharedExists r).IsShared := Or.inr ⟨r, rfl⟩
    exact ⟨ExtSubtype.strict_to_shared hsh (key .shared).1.toExt,
      ExtSubtype.strict_to_shared hsh (key .shared).2.toExt⟩

/-- **Reviving a fresh lifetime in `ext(Γ₀)`, with `α` allowed in layout annotations**: the
    derivation is renamed along `swap(α, δ)` (`δ` fresh), which fixes the context and moves
    `α` out of the endpoints; `ExtSubtype.addLive_fresh` applies; the renamed endpoints are
    reconnected to the original ones by layout steps (`ExtSubtype.substLifetimes_layout`). -/
theorem ExtSubtype.addLive_ext {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {α : Lifetime} {Α : LftSet} {m : ExtSubtypeMode} {τ₀ τ₁ : Value}
    (hD : D.WellFormed) (hfresh : Γ₀.fresh α)
    (hm : ∀ ρ, m = .sharedExists ρ → ρ ≠ some α) (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hw₀ : τ₀.WellFormed D Δ) (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes)
    (h : ExtSubtype D Δ (.ext Γ₀) Α m τ₀ τ₁) :
    ExtSubtype D Δ (.ext (Γ₀.addLive α)) Α m τ₀ τ₁ := by
  have hw₁ := h.wf_fwd hD hw₀
  obtain ⟨δ, hδ⟩ := Infinite.exists_notMem_finset (Γ₀.lifetimes ∪ {α} ∪ τ₀.allLifetimes ∪
    τ₁.allLifetimes ∪ Α.lifetimes ∪ m.lifetimes)
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hδ
  obtain ⟨⟨⟨⟨⟨hδΓ, hδα⟩, hδ₀⟩, hδ₁⟩, hδΑ⟩, hδm⟩ := hδ
  have hαΓ : α ∉ Γ₀.lifetimes := (LftCtx.addLive_addLiveAbove hfresh).1
  have hfix : ∀ x, x ≠ α → x ≠ δ → Equiv.swap α δ x = x := fun x h₁ h₂ =>
    Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have hr := (ExtSubtype.substLifetimes (D := D) (Δ := Δ) (Equiv.swap α δ)).1 h
  have hctx : (ExtLftCtx.ext Γ₀).substLifetimes (Equiv.swap α δ) = .ext Γ₀ := by
    refine ExtLftCtx.substLifetimes_eq_self fun x hx => hfix x (fun he => ?_) (fun he => ?_)
    · subst he
      simp only [ExtLftCtx.ext, ExtLftCtx.lifetimes, Finset.union_empty] at hx
      exact hαΓ hx
    · subst he
      simp only [ExtLftCtx.ext, ExtLftCtx.lifetimes, Finset.union_empty] at hx
      exact hδΓ hx
  rw [hctx, LftSet.image_eq_self (fun x hx => hfix x
      (fun he => hΑ _ (LftSet.some_mem_of_mem_lifetimes hx) (he ▸ rfl))
      (fun he => hδΑ (he ▸ hx))),
    ExtSubtypeMode.substLifetimes_eq_self (fun x hx => hfix x
      (fun he => hm _ hx (he ▸ rfl)) (fun he => hδm (he ▸ ExtSubtypeMode.mem_lifetimes hx)))]
    at hr
  have havoid : ∀ τ : Value, δ ∉ τ.allLifetimes →
      α ∉ (τ.substLifetimes (Equiv.swap α δ)).allLifetimes := by
    intro τ hτ hm'
    rw [Value.allLifetimes_substLifetimes] at hm'
    obtain ⟨y, hy, hyα⟩ := Finset.mem_image.mp hm'
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hyα
    exact hτ (hyα ▸ hy)
  have hmid := ExtSubtype.addLive_fresh (Γ := .ext Γ₀) (Γ' := .ext (Γ₀.addLive α)) hfresh
    (Finset.notMem_empty _) (Finset.notMem_empty _) rfl rfl rfl hm hΑ
    (havoid τ₀ hδ₀) (havoid τ₁ hδ₁) hr
  have hfix₀ : ∀ x ∈ τ₀.lifetimes, Equiv.swap α δ x = x := fun x hx =>
    hfix x (fun he => h₀ (he ▸ hx)) (fun he => hδ₀ (he ▸ Value.lifetimes_subset_allLifetimes _ hx))
  have hfix₁ : ∀ x ∈ τ₁.lifetimes, Equiv.swap α δ x = x := fun x hx =>
    hfix x (fun he => h₁ (he ▸ hx)) (fun he => hδ₁ (he ▸ Value.lifetimes_subset_allLifetimes _ hx))
  have ha := ExtSubtype.substLifetimes_layout (Γ₀ := Γ₀.addLive α) (Α := Α) (m := m) hD hw₀ hfix₀
  have hb := ExtSubtype.substLifetimes_layout (Γ₀ := Γ₀.addLive α) (Α := Α) (m := m) hD hw₁ hfix₁
  have hseal : (ExtLftCtx.ext (Γ₀.addLive α)).seal = .ext (Γ₀.addLive α) :=
    ExtLftCtx.seal_ext _
  refine .transRule (hseal ▸ ha.1) ?_
  rw [hseal]
  exact .transRule (by rw [hseal]; exact hmid) (by rw [hseal]; exact hb.2)

end BorrowCheck.BC

end
