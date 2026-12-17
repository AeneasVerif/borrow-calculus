module

public import BorrowCheck.BL.Spec.FromBC
public import BorrowCheck.BL.Logic.World
public import BorrowCheck.BL.Sem.World

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! Lemmas on lifetime contexts and namings, for `View`. -/

namespace BorrowCheck.BL

variable [Adts]

open BorrowCheck.BC

variable {ρ : Option Lifetime → Atom} {Γ Γ' : LftCtx} {w : World} {Α : Finset Lifetime} {α β : Lifetime}

theorem lftDead_congr (h : Γ.live = Γ'.live) {a : Option Lifetime} : LftDead Γ a ↔ LftDead Γ' a := by
  rcases a with _ | a
  · exact ⟨fun _ => .emptyDead rfl, fun _ => .emptyDead rfl⟩
  · simp [LftDead.some_iff, LftLive, h]

theorem lftLe_of_live (hc : Γ.constraints ⊆ Γ'.constraints) {a b : Option Lifetime}
    (hl : LftLe Γ a b) : LftLiveOpt Γ a → LftLe Γ' a b := by
  induction hl with
  | refl heq => exact fun _ => heq ▸ .refl
  | assum h => exact fun _ => .assum (hc h)
  | trans h₁ _ ih₁ ih₂ => exact fun ha => .trans (ih₁ ha) (ih₂ (ha.of_le h₁))
  | deadLe hd => exact fun ha => (ha.not_dead hd).elim

theorem lftLe_addConstraint {hα : α ∈ Γ.live} {hβ : β ∈ Γ.live} {a b : Option Lifetime}
    (hl : LftLe (Γ.addConstraint ⟨α, β⟩ hα hβ) a b) :
    LftDead Γ a ∨ LftLe Γ a b ∨ (LftLe Γ a (some α) ∧ LftLe Γ (some β) b) := by
  have hβd : ¬ LftDead Γ (some β) := fun h => h.not_live hβ
  induction hl with
  | refl heq => exact heq ▸ .inr (.inl .refl)
  | assum h =>
      rcases Finset.mem_insert.mp h with h | h
      · cases h; exact .inr (.inr ⟨.refl, .refl⟩)
      · exact .inr (.inl (.assum h))
  | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with h₁ | h₁ | ⟨h₁, h₁'⟩
      · exact .inl h₁
      · rcases ih₂ with h₂ | h₂ | ⟨h₂, h₂'⟩
        · exact .inl (h₂.leDead h₁)
        · exact .inr (.inl (.trans h₁ h₂))
        · exact .inr (.inr ⟨.trans h₁ h₂, h₂'⟩)
      · rcases ih₂ with h₂ | h₂ | ⟨h₂, h₂'⟩
        · exact (hβd (h₂.leDead h₁')).elim
        · exact .inr (.inr ⟨h₁, .trans h₁' h₂⟩)
        · exact .inr (.inr ⟨h₁, h₂'⟩)
  | deadLe hd => exact .inl ((lftDead_congr (Γ := Γ) (Γ' := Γ.addConstraint ⟨α, β⟩ hα hβ) rfl).mpr hd)

theorem lftLe_addConstraint_iff {hα : α ∈ Γ.live} {hβ : β ∈ Γ.live} {γ δ : Lifetime}
    (hγ : γ ∈ Γ.live) :
    LftLe (Γ.addConstraint ⟨α, β⟩ hα hβ) (some γ) (some δ) ↔
      LftLe Γ (some γ) (some δ) ∨ (LftLe Γ (some γ) (some α) ∧ LftLe Γ (some β) (some δ)) := by
  have hc : Γ.constraints ⊆ (Γ.addConstraint ⟨α, β⟩ hα hβ).constraints :=
    Finset.subset_insert _ _
  constructor
  · intro hl
    rcases lftLe_addConstraint hl with h | h
    · exact (h.not_live hγ).elim
    · exact h
  · rintro (h | ⟨h, h'⟩)
    · exact lftLe_of_live hc h hγ
    · exact .trans (lftLe_of_live hc h hγ) (.trans (.assum (Finset.mem_insert_self _ _))
        (lftLe_of_live hc h' hβ))

theorem lftLe_addLive (hα : α ∉ Γ.live) {a b : Option Lifetime} (hl : LftLe (Γ.addLive α) a b) :
    LftLiveOpt (Γ.addLive α) a → a ≠ some α → LftLe Γ a b ∧ b ≠ some α := by
  induction hl with
  | refl heq => exact fun _ h => heq ▸ ⟨.refl, h⟩
  | assum h =>
      refine fun _ _ => ⟨.assum h, fun e => ?_⟩
      cases e
      exact hα (Γ.liveValid _ h).2
  | trans h₁ _ ih₁ ih₂ =>
      intro ha hne
      obtain ⟨k₁, hb⟩ := ih₁ ha hne
      obtain ⟨k₂, hc⟩ := ih₂ (ha.of_le h₁) hb
      exact ⟨.trans k₁ k₂, hc⟩
  | deadLe hd => exact fun ha => (ha.not_dead hd).elim

section Subst

variable {σ : Lifetime → Lifetime} (hσ : Function.Injective σ)
include hσ

theorem lftDead_subst_iff {a : Option Lifetime} :
    LftDead (Γ.substLifetimes σ) (a.map σ) ↔ LftDead Γ a := by
  rcases a with _ | a
  · exact ⟨fun _ => .emptyDead rfl, fun _ => .emptyDead rfl⟩
  · simp only [Option.map_some, LftDead.some_iff, LftLive]
    exact not_congr (hσ.mem_finset_image)

theorem lftLe_subst {a b : Option Lifetime} (h : LftLe Γ a b) :
    LftLe (Γ.substLifetimes σ) (a.map σ) (b.map σ) := by
  induction h with
  | refl heq => exact .reflOld (congrArg _ heq)
  | assum hc => exact .assum (Finset.mem_image.mpr ⟨_, hc, rfl⟩)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe ((lftDead_subst_iff hσ).mpr hd)

theorem lftLe_subst_inv {a b : Option Lifetime} (h : LftLe (Γ.substLifetimes σ) a b) :
    LftLiveOpt (Γ.substLifetimes σ) a → ∃ α β, α ∈ Γ.live ∧ β ∈ Γ.live ∧
      a = some (σ α) ∧ b = some (σ β) ∧ LftLe Γ (some α) (some β) := by
  induction h with
  | @refl a b heq =>
    intro ha
    subst heq
    rcases a with _ | a
    · exact ha.elim
    · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨α, α, hα, hα, rfl, rfl, .reflOld rfl⟩
  | assum hc =>
    intro _
    obtain ⟨⟨c₁, c₂⟩, hc', e⟩ := Finset.mem_image.mp hc
    cases e
    exact ⟨c₁, c₂, (Γ.liveValid _ hc').1, (Γ.liveValid _ hc').2, rfl, rfl, .assum hc'⟩
  | trans _ _ ih₁ ih₂ =>
    intro ha
    obtain ⟨α, β, hα, hβ, rfl, rfl, k₁⟩ := ih₁ ha
    obtain ⟨β', γ, -, hγ, e, rfl, k₂⟩ := ih₂ (Finset.mem_image_of_mem σ hβ)
    cases hσ (Option.some_inj.mp e)
    exact ⟨α, γ, hα, hγ, rfl, rfl, .trans k₁ k₂⟩
  | deadLe hd => exact fun ha => (ha.not_dead hd).elim

end Subst

theorem lftLe_dead_or_eq_or_live {x y : Option Lifetime} (h : LftLe Γ x y) :
    LftDead Γ x ∨ y = x ∨ ∃ b, y = some b ∧ b ∈ Γ.live := by
  induction h with
  | refl heq => exact .inr (.inl heq.symm)
  | assum hc => exact .inr (.inr ⟨_, rfl, (Γ.liveValid _ hc).2⟩)
  | deadLe hd => exact .inl hd
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with hd | rfl | ⟨b, rfl, hb⟩
    · exact .inl hd
    · exact ih₂
    · rcases ih₂ with hd | rfl | hl
      · rcases hd with ⟨e, hn⟩ | e
        · cases e; exact absurd hb hn
        · cases e
      · exact .inr (.inr ⟨b, rfl, hb⟩)
      · exact .inr (.inr hl)

/-- `Γ.Le Γ'` cannot add live lifetimes: a lifetime live in `Γ'` only would be below every lifetime. -/
theorem le_live_eq (h : Γ.Le Γ') : Γ'.live = Γ.live := by
  refine subset_antisymm (fun a ha => ?_) (fun a ha => h.1 a ha)
  by_contra hn
  have : Infinite Lifetime := Infinite.of_injective Lifetime.mk fun _ _ h => Lifetime.mk.inj h
  obtain ⟨β, hβ⟩ := Infinite.exists_notMem_finset (insert a Γ'.live)
  rcases lftLe_dead_or_eq_or_live (h.2.2 a β (.deadLe (.dead rfl hn))) with hd | e | ⟨b, e, hb⟩
  · rcases hd with ⟨e, hd⟩ | e
    · cases e; exact hd ha
    · cases e
  · cases e; simp at hβ
  · cases e; simp [hb] at hβ

theorem lftLe_of_constraints (hl : Γ.live = Γ'.live)
    (hc : ∀ c ∈ Γ.constraints, LftLe Γ' (some c.shorter) (some c.longer)) {a b : Option Lifetime}
    (h : LftLe Γ a b) : LftLe Γ' a b := by
  induction h with
  | refl heq => exact heq ▸ .refl
  | assum h => exact hc _ h
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe ((lftDead_congr hl).mp hd)

/-- The atoms that die with `Α`: those of the live lifetimes below it. -/
noncomputable def killed (ρ : Option Lifetime → Atom) (Γ : LftCtx) (Α : Finset Lifetime) : List Atom :=
  open Classical in
  ((Γ.live.filter fun β => ∃ α ∈ Α, LftLe Γ (some β) (some α)).toList).map fun β => ρ (some β)

theorem mem_killed {a : Atom} : a ∈ killed ρ Γ Α ↔
    ∃ β ∈ Γ.live, (∃ α ∈ Α, LftLe Γ (some β) (some α)) ∧ ρ (some β) = a := by
  simp [killed, and_assoc]

/-- The naming after renaming along `σ`: `σ α` is named as `α` was, and the rest as `none`. -/
noncomputable def substNaming {A : Type} (σ : Lifetime → Lifetime) (ρ : Option Lifetime → A) :
    Option Lifetime → A :=
  open Classical in fun
  | some β => if h : ∃ α, σ α = β then ρ (some h.choose) else ρ none
  | none => ρ none

theorem substNaming_map {A : Type} {ρ : Option Lifetime → A} {σ : Lifetime → Lifetime} (hσ : Function.Injective σ) (a : Option Lifetime) :
    substNaming σ ρ (a.map σ) = ρ a := by
  rcases a with _ | α
  · rfl
  · have h : ∃ α', σ α' = σ α := ⟨α, rfl⟩
    simp only [Option.map_some, substNaming, h, dite_true]
    rw [hσ h.choose_spec]

section Collapse

variable {σ : Lifetime → Lifetime} (hσ : ∀ x, LftEq Γ (some (σ x)) (some x))
include hσ

theorem lftDead_collapse {a : Option Lifetime} (hd : LftDead Γ a) :
    LftDead (Γ.substLifetimes σ) (a.map σ) := by
  rcases a with _ | x
  · exact .emptyDead rfl
  refine .dead rfl fun hl => hd.not_live ?_
  obtain ⟨y, hy, e⟩ := Finset.mem_image.mp hl
  obtain ⟨z, ez, hz⟩ := (hσ y).2.live_right y rfl hy
  have hx : LftLive Γ (σ x) := by rw [← e, Option.some_inj.mp ez]; exact hz
  obtain ⟨u, eu, hu⟩ := (hσ x).1.live_right (σ x) rfl hx
  exact Option.some_inj.mp eu ▸ hu

theorem lftLe_collapse {a b : Option Lifetime} (h : LftLe Γ a b) :
    LftLe (Γ.substLifetimes σ) (a.map σ) (b.map σ) := by
  induction h with
  | refl heq => exact .reflOld (congrArg _ heq)
  | assum hc => exact .assum (Finset.mem_image.mpr ⟨_, hc, rfl⟩)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (lftDead_collapse hσ hd)

theorem lftLe_collapse_inv {a b : Option Lifetime} (h : LftLe (Γ.substLifetimes σ) a b) :
    LftLiveOpt (Γ.substLifetimes σ) a → LftLe Γ a b ∧ LftLiveOpt (Γ.substLifetimes σ) b := by
  induction h with
  | refl heq => exact fun ha => ⟨.reflOld heq, heq ▸ ha⟩
  | assum hc =>
    intro _
    obtain ⟨⟨c₁, c₂⟩, hc', e⟩ := Finset.mem_image.mp hc
    cases e
    exact ⟨.trans (hσ c₁).1 (.trans (.assum hc') (hσ c₂).2),
      Finset.mem_image_of_mem σ (Γ.liveValid _ hc').2⟩
  | trans _ _ ih₁ ih₂ =>
    intro ha
    obtain ⟨k₁, hb⟩ := ih₁ ha
    obtain ⟨k₂, hc⟩ := ih₂ hb
    exact ⟨.trans k₁ k₂, hc⟩
  | deadLe hd => exact fun ha => (ha.not_dead hd).elim

end Collapse

/-- The naming after collapsing `α` into `β`: `α` gets the atom of the empty lifetime. -/
noncomputable def collapseNaming {A : Type} (α β : Lifetime) (ρ : Option Lifetime → A) : Option Lifetime → A :=
  open Classical in fun a => if a = some α ∧ α ≠ β then ρ none else ρ a

theorem collapseNaming_of {A : Type} {ρ : Option Lifetime → A} {γ : Lifetime} (k : γ = α → α = β) :
    collapseNaming α β ρ (some γ) = ρ (some γ) :=
  ite_eq_right_iff.mpr fun ⟨e, hne⟩ => (hne (k (Option.some_inj.mp e))).elim

theorem collapseNaming_none {A : Type} {ρ : Option Lifetime → A} : collapseNaming α β ρ none = ρ none :=
  ite_eq_right_iff.mpr fun ⟨e, _⟩ => nomatch e

section Collapse

variable {σ : Lifetime → Lifetime} (hmap : σ α = β) (heq : LftEq Γ (some α) (some β))
  (hfix : ∀ α' ≠ α, σ α' = α')
include hmap heq hfix

theorem collapse_equiv (x : Lifetime) : LftEq Γ (some (σ x)) (some x) := by
  by_cases hx : x = α
  · subst hx; rw [hmap]; exact ⟨heq.2, heq.1⟩
  · rw [hfix x hx]; exact ⟨.reflOld rfl, .reflOld rfl⟩

theorem mem_live_collapse {γ : Lifetime} :
    γ ∈ (Γ.substLifetimes σ).live ↔ γ ∈ Γ.live ∧ (γ = α → α = β) := by
  constructor
  · intro hγ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hγ
    by_cases e : y = α
    · subst e
      obtain ⟨z, ez, hz⟩ := heq.1.live_right y rfl hy
      rw [hmap]
      exact ⟨Option.some_inj.mp ez ▸ hz, fun e => e.symm⟩
    · rw [hfix y e]; exact ⟨hy, fun e' => (e e').elim⟩
  · rintro ⟨hγ, k⟩
    by_cases e : γ = α
    · exact Finset.mem_image.mpr ⟨γ, hγ, by rw [e, hmap, k e]⟩
    · exact Finset.mem_image.mpr ⟨γ, hγ, hfix γ e⟩

end Collapse

theorem comp_substNaming {A B : Type} (f : A → B) (σ : Lifetime → Lifetime) (ρ : Option Lifetime → A) :
    f ∘ substNaming σ ρ = substNaming σ (f ∘ ρ) := by
  funext a; rcases a with _ | β
  · rfl
  · simp only [Function.comp, substNaming]; split <;> rfl

theorem comp_collapseNaming {A B : Type} (f : A → B) (α β : Lifetime) (ρ : Option Lifetime → A) :
    f ∘ collapseNaming α β ρ = collapseNaming α β (f ∘ ρ) := by
  funext a; simp only [Function.comp, collapseNaming]; split <;> rfl

end BorrowCheck.BL
