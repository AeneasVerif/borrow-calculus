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

/-! ### Protected atoms, world helpers, and existential namings -/

/-- An atom protected by the caller's frame `(m, U₀)`: allocated below `m` and not in the unprotected set `U₀`. -/
def Prot (m : Nat) (U₀ : Finset Atom) (x : Atom) : Prop :=
  x < m ∧ x ∉ U₀

theorem Prot.lt {m : Nat} {U₀ : Finset Atom} {x : Atom} (h : Prot m U₀ x) : x < m := h.1

theorem Prot.not_mem {m : Nat} {U₀ : Finset Atom} {x : Atom} (h : Prot m U₀ x) : x ∉ U₀ := h.2

theorem Prot.mono_level {m n : Nat} {U₀ : Finset Atom} {x : Atom} (hmn : m ≤ n) (hx : Prot m U₀ x) :
    Prot n U₀ x :=
  ⟨lt_of_lt_of_le hx.1 hmn, hx.2⟩

theorem Prot.mono_unprot {m : Nat} {U₀ U₁ : Finset Atom} {x : Atom} (hsub : U₁ ⊆ U₀) (hx : Prot m U₀ x) :
    Prot m U₁ x :=
  ⟨hx.1, fun k => hx.2 (hsub k)⟩

@[simp] theorem prot_empty_iff {m : Nat} {x : Atom} : Prot m ∅ x ↔ x < m := by
  simp [Prot]

/-- The frame of a callee seen from a later world: same deaths on protected atoms, at least the order. -/
def FrameOf (w₀ : World) (m : Nat) (U₀ : Finset Atom) (v : World) : Prop :=
  (∀ x, Prot m U₀ x → (x ∈ v.dead ↔ x ∈ w₀.dead)) ∧
    ∀ x y, Prot m U₀ x → Prot m U₀ y → x ∉ w₀.dead → w₀.le x y → v.le x y

theorem frameOf_refl (w₀ : World) (m : Nat) (U₀ : Finset Atom) : FrameOf w₀ m U₀ w₀ :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ _ _ h => h⟩

theorem frameOf_trans {w₀ w v : World} {m n : Nat} {U₀ U₁ : Finset Atom}
    (h₁ : FrameOf w₀ m U₀ w) (hsub : ∀ x, Prot m U₀ x → Prot n U₁ x) (h₂ : FrameOf w n U₁ v) :
    FrameOf w₀ m U₀ v :=
  ⟨fun x hx => (h₂.1 x (hsub x hx)).trans (h₁.1 x hx),
    fun x y hx hy hxd hle => h₂.2 x y (hsub x hx) (hsub y hy) (fun k => hxd ((h₁.1 x hx).mp k))
      (h₁.2 x y hx hy hxd hle)⟩

theorem frameOf_below {w v : World} {d : Nat} {L : List Atom} {U₁ : Finset Atom}
    (hL : ∀ b ∈ L, b ∉ w.dead)
    (h : FrameOf (w.below d L) (d + 1) U₁ v) : FrameOf w d U₁ v := by
  have hd₁ : (w.below d L).dead = w.dead := World.below_dead hL
  refine ⟨fun x hx => ?_, fun x y hx hy hxd hle => ?_⟩
  · have := h.1 x ⟨Nat.lt_succ_of_lt hx.1, hx.2⟩
    rwa [hd₁] at this
  · exact h.2 x y ⟨Nat.lt_succ_of_lt hx.1, hx.2⟩ ⟨Nat.lt_succ_of_lt hy.1, hy.2⟩
      (by rwa [hd₁]) (World.le_below hle)

theorem FrameOf_setHid_iff {w₀ v : World} {m : Nat} {U₀ : Finset Atom} {S : Set Atom} :
    FrameOf w₀ m U₀ (v.setHid S) ↔ FrameOf w₀ m U₀ v := Iff.rfl

theorem FrameOf_setHid_left_iff {w₀ v : World} {m : Nat} {U₀ : Finset Atom} {S : Set Atom} :
    FrameOf (w₀.setHid S) m U₀ v ↔ FrameOf w₀ m U₀ v := Iff.rfl

theorem Models_setHid_iff {ρ : Option Lifetime → CAtom} {Γ : LftCtx} {w : World} {S : Set Atom} :
    FromBC.Models ρ Γ (w.setHid S) ↔ FromBC.Models ρ Γ w :=
  ⟨fun h => h.future (w.setHid_le S), fun h => h.future (w.le_setHid S)⟩

theorem World.fresh_setHid_iff {w : World} {S : Set Atom} {a : Atom} :
    (w.setHid S).Fresh a ↔ w.Fresh a := Iff.rfl

theorem World.setHid_setHid (w : World) (S₁ S₂ : Set Atom) :
    (w.setHid S₁).setHid S₂ = w.setHid S₂ := rfl

theorem World.kill_setHid (w : World) (S A : Set Atom) :
    (w.setHid S).kill A = (w.kill A).setHid S := rfl

/-- The order of `w.below b ats` when no `a ∈ ats` lies above `b`: `w.le` plus paths `x ≤ b ≤ a ≤ y`. -/
theorem World.below_le_iff_of_not_ge {w : World} {b : Atom} {ats : List Atom}
    (h : ∀ a ∈ ats, ¬ w.le a b) {x y : Atom} :
    (w.below b ats).le x y ↔ w.le x y ∨ (w.le x b ∧ ∃ a ∈ ats, w.le a y) := by
  induction ats generalizing w with
  | nil => simp [World.below]
  | cons a ats ih =>
    have h' : ∀ a' ∈ ats, ¬ (w.constrain b a).le a' b := by
      intro a' ha' hle
      have ha'b : ¬ w.le a' b := h a' (List.mem_cons_of_mem _ ha')
      rcases hle with k | ⟨k, -⟩ <;> exact ha'b k
    rw [World.below_cons, ih h']
    have hxb : (w.constrain b a).le x b ↔ w.le x b :=
      ⟨fun k => k.elim id fun k => k.1, .inl⟩
    have hay : ∀ a' ∈ ats, (w.constrain b a).le a' y ↔ w.le a' y := fun a' ha' =>
      ⟨fun k => k.elim id fun k => (h a' (List.mem_cons_of_mem _ ha') k.1).elim, .inl⟩
    rw [hxb]
    constructor
    · rintro ((k | ⟨k₁, k₂⟩) | ⟨k₁, a', ha', k₂⟩)
      · exact .inl k
      · exact .inr ⟨k₁, a, List.mem_cons_self, k₂⟩
      · exact .inr ⟨k₁, a', List.mem_cons_of_mem _ ha', (hay a' ha').mp k₂⟩
    · rintro (k | ⟨k₁, a', ha', k₂⟩)
      · exact .inl (.inl k)
      · rcases List.mem_cons.mp ha' with rfl | ha'
        · exact .inl (.inr ⟨k₁, k₂⟩)
        · exact .inr ⟨k₁, a', ha', (hay a' ha').mpr k₂⟩

/-- The naming after hiding `H` (moving its atoms into `E`): every `γ ∈ H` maps to the dead atom `ρ none`. -/
noncomputable def hideNaming {A : Type} (H : Finset Lifetime) (ρ : Option Lifetime → A) : Option Lifetime → A :=
  open Classical in fun
  | some α => if α ∈ H then ρ none else ρ (some α)
  | none => ρ none

theorem hideNaming_none {A : Type} {H : Finset Lifetime} {ρ : Option Lifetime → A} :
    hideNaming H ρ none = ρ none := rfl

theorem hideNaming_of_mem {A : Type} {H : Finset Lifetime} {ρ : Option Lifetime → A} {α : Lifetime}
    (h : α ∈ H) : hideNaming H ρ (some α) = ρ none := by
  simp [hideNaming, h]

theorem hideNaming_of_not_mem {A : Type} {H : Finset Lifetime} {ρ : Option Lifetime → A} {α : Lifetime}
    (h : α ∉ H) : hideNaming H ρ (some α) = ρ (some α) := by
  simp [hideNaming, h]

theorem comp_hideNaming {A B : Type} (f : A → B) (H : Finset Lifetime) (ρ : Option Lifetime → A) :
    f ∘ hideNaming H ρ = hideNaming H (f ∘ ρ) := by
  funext a; rcases a with _ | α
  · rfl
  · simp only [Function.comp, hideNaming]; split <;> rfl

/-- Update a naming simultaneously on a list of fresh lifetimes `γs` with atoms `ats`. -/
def updateList {A : Type} (ρ : Option Lifetime → A) : List Lifetime → List A → Option Lifetime → A
  | [], _ => ρ
  | _, [] => ρ
  | γ :: γs, a :: ats => Function.update (updateList ρ γs ats) (some γ) a

theorem updateList_none {A : Type} {ρ : Option Lifetime → A} : ∀ (γs : List Lifetime) (ats : List A),
    updateList ρ γs ats none = ρ none
  | [], _ => rfl
  | _ :: _, [] => rfl
  | γ :: γs, a :: ats => by
    rw [updateList, Function.update_of_ne (by simp), updateList_none γs ats]

theorem updateList_of_not_mem {A : Type} {ρ : Option Lifetime → A} : ∀ {γs : List Lifetime} {ats : List A}
    {α : Lifetime}, α ∉ γs → updateList ρ γs ats (some α) = ρ (some α)
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | γ :: γs, a :: ats, α, h => by
    have hne : α ≠ γ := fun e => h (e ▸ List.mem_cons_self)
    have htl : α ∉ γs := fun hm => h (List.mem_cons_of_mem _ hm)
    rw [updateList, Function.update_of_ne (by simpa using hne), updateList_of_not_mem htl]

theorem updateList_getElem {A : Type} {ρ : Option Lifetime → A} : ∀ {γs : List Lifetime} {ats : List A},
    (hlen : γs.length = ats.length) → γs.Nodup → ∀ {i : Nat} (hi : i < γs.length),
    updateList ρ γs ats (some γs[i]) = ats[i]'(hlen ▸ hi)
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | γ :: γs, a :: ats, _, _, 0, _ => by simp [updateList]
  | γ :: γs, a :: ats, hlen, hnd, i + 1, hi => by
    obtain ⟨hnotin, hnd'⟩ := List.nodup_cons.mp hnd
    have hi' : i < γs.length := Nat.lt_of_succ_lt_succ hi
    have hne : γs[i] ≠ γ := fun e => hnotin (e ▸ List.getElem_mem hi')
    simp only [List.getElem_cons_succ, updateList]
    rw [Function.update_of_ne (by simpa using hne)]
    exact updateList_getElem (Nat.succ.inj hlen) hnd' hi'

theorem comp_updateList {A B : Type} (f : A → B) (ρ : Option Lifetime → A) :
    ∀ (γs : List Lifetime) (ats : List A),
      f ∘ updateList ρ γs ats = updateList (f ∘ ρ) γs (ats.map f)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | γ :: γs, a :: ats => by
    funext x
    simp only [Function.comp_apply, updateList, List.map_cons]
    by_cases hx : x = some γ
    · subst hx; simp
    · simp only [Function.update_of_ne hx]
      exact congrFun (comp_updateList f ρ γs ats) x

/-! ### Isolated lifetimes (for `Reorg.fold` / `Reorg.forgetMutBorrow`) and `LftCtx.extend γs []` -/

theorem lftLe_isolated_left {H : Finset Lifetime} (hH : H ⊆ Γ.live)
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    {a b : Option Lifetime} (hl : LftLe Γ a b) :
    ∀ {γ}, γ ∈ H → a = some γ → b = some γ := by
  induction hl with
  | refl heq => intro γ _ e; exact heq.symm.trans e
  | @assum c₁ c₂ hc =>
    intro γ hγ e
    have hs : c₁ = γ := Option.some.inj e
    by_cases hne : c₁ = c₂
    · exact congrArg some (hne.symm.trans hs)
    · exact absurd (hs ▸ hγ) (hnc ⟨c₁, c₂⟩ hc hne).1
  | trans _ _ ih₁ ih₂ => intro γ hγ e; exact ih₂ hγ (ih₁ hγ e)
  | deadLe hd => intro γ hγ e; subst e; exact (hd.not_live (hH hγ)).elim

theorem lftLe_isolated_right {H : Finset Lifetime}
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    {a b : Option Lifetime} (hl : LftLe Γ a b) :
    LftLiveOpt Γ a → ∀ {γ}, γ ∈ H → b = some γ → a = some γ := by
  induction hl with
  | refl heq => intro _ γ _ e; exact heq.trans e
  | @assum c₁ c₂ hc =>
    intro _ γ hγ e
    have hlg : c₂ = γ := Option.some.inj e
    by_cases hne : c₁ = c₂
    · exact congrArg some (hne.trans hlg)
    · exact absurd (hlg ▸ hγ) (hnc ⟨c₁, c₂⟩ hc hne).2
  | trans h₁ _ ih₁ ih₂ =>
    intro ha γ hγ e
    exact ih₁ ha hγ (ih₂ (ha.of_le h₁) hγ e)
  | deadLe hd => intro ha; exact (ha.not_dead hd).elim

theorem kill_isolated_live {H : Finset Lifetime}
    (hnc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H) :
    (Γ.kill H).live = Γ.live \ H := by
  ext γ
  simp only [LftCtx.kill, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hγ, hno⟩
    exact ⟨hγ, fun hγH => hno ⟨γ, hγH, .reflOld rfl⟩⟩
  · rintro ⟨hγ, hnot⟩
    refine ⟨hγ, fun ⟨α, hαH, hl⟩ => ?_⟩
    have e := lftLe_isolated_right hnc hl hγ hαH rfl
    exact hnot (Option.some.inj e ▸ hαH)

theorem extend_nil_fields (Γ : LftCtx) (γs : List Lifetime) :
    (Γ.extend γs []).live = Γ.live ∪ γs.toFinset ∧
    (Γ.extend γs []).frozen = Γ.frozen ∧
    (Γ.extend γs []).constraints = Γ.constraints := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [LftCtx.extend, LftCtx.kill]

theorem lftLe_extend_nil_fresh {γs : List Lifetime} (hfr : ∀ γ ∈ γs, γ ∉ Γ.live)
    {a b : Option Lifetime} (hl : LftLe (Γ.extend γs []) a b) :
    LftLiveOpt (Γ.extend γs []) a →
    (∃ γ ∈ γs, a = some γ ∧ b = some γ) ∨
    (∃ α ∈ Γ.live, ∃ β ∈ Γ.live, a = some α ∧ b = some β ∧ LftLe Γ (some α) (some β)) := by
  obtain ⟨hlive, -, hcons⟩ := extend_nil_fields Γ γs
  induction hl with
  | @refl x y heq =>
    intro hx
    subst heq
    rcases x with _ | α
    · exact hx.elim
    · change α ∈ (Γ.extend γs []).live at hx
      rw [hlive, Finset.mem_union, List.mem_toFinset] at hx
      rcases hx with hα | hα
      · exact .inr ⟨α, hα, α, hα, rfl, rfl, .reflOld rfl⟩
      · exact .inl ⟨α, hα, rfl, rfl⟩
  | assum hc =>
    intro _
    rw [hcons] at hc
    exact .inr ⟨_, (Γ.liveValid _ hc).1, _, (Γ.liveValid _ hc).2, rfl, rfl, .assum hc⟩
  | trans h₁ _ ih₁ ih₂ =>
    intro ha
    rcases ih₁ ha with ⟨γ, hγ, rfl, rfl⟩ | ⟨α, hα, β, hβ, rfl, rfl, k₁⟩
    · rcases ih₂ (ha.of_le h₁) with ⟨_, _, e, rfl⟩ | ⟨α', hα', -, -, e, -, -⟩
      · cases e; exact .inl ⟨γ, hγ, rfl, rfl⟩
      · cases e; exact absurd hα' (hfr γ hγ)
    · rcases ih₂ (ha.of_le h₁) with ⟨γ, hγ, e, _⟩ | ⟨_, -, δ, hδ, e, rfl, k₂⟩
      · cases Option.some.inj e; exact absurd hβ (hfr _ hγ)
      · cases Option.some.inj e; exact .inr ⟨α, hα, δ, hδ, rfl, rfl, .trans k₁ k₂⟩
  | deadLe hd => intro ha; exact (ha.not_dead hd).elim

end BorrowCheck.BL
