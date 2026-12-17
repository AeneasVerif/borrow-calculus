module

public import BorrowCheck.BL.Spec.HerFlip

@[expose] public section

/-! The lodger's order laws at the owner's order `LeHf` (`lodger-r12.md` §6.1, §6.3, §6.4, §6.6). -/

namespace BorrowCheck.BL

variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

/-! ### DEAD -/

section Dead
variable {X Y : Rel W A K B} {w v : W} {σ τ κ C P : Share A K B} {acc : Access A K B} {t : A}

theorem leF_life_dead_left (ht : dead w t) : LeF X w (.life acc t κ) τ ↔ LeF X w κ τ := by
  rw [leF_iff, leF_iff]
  exact forall₂_congr fun v hv => by rw [Share.hdR_dead (dead_mono hv ht)]

theorem leF_life_dead_right (ht : dead w t) : LeF X w τ (.life acc t κ) ↔ LeF X w τ κ := by
  rw [leF_iff, leF_iff]
  exact forall₂_congr fun v hv => by rw [Share.hdR_dead (dead_mono hv ht)]

/-- The dues of an edit node that are its own: `here`, `top`, and its content's. -/
inductive Share.OwnDue (d : A → Bool) (C P : Share A K B) (t : A) (κ : Share A K B) :
    List PStep × DKind × (Share A K B × Share A K B) → Prop
  | here : d t → Share.OwnDue d C P t κ ([], .here, (C, P))
  | top : d t → κ.isNone = false → Share.OwnDue d C P t κ ([], .top, (C, .none C.layout))
  | content {π k o} : C.DueP d (π, k, o) → Share.OwnDue d C P t κ (.content :: π, k, o)

omit [LeafLe W K] in
theorem Share.mem_duesP_edit {d : A → Bool} {x : List PStep × DKind × (Share A K B × Share A K B)} :
    x ∈ (Share.life (.edit C P) t κ).duesP d ↔ x ∈ κ.duesP d ∨ Share.OwnDue d C P t κ x := by
  constructor
  · intro h
    change Share.DueP d _ x at h
    cases h with
    | cont h => exact .inl h
    | here h => exact .inr (.here h)
    | hereTop h hn => exact .inr (.top h hn)
    | content h => exact .inr (.content h)
  · rintro (h | h)
    · exact Share.DueP.cont h
    · cases h with
      | here h => exact Share.DueP.here h
      | top h hn => exact Share.DueP.hereTop h hn
      | content h => exact Share.DueP.content h

/-- The node's own dues settled in `X` or paid by `τ`. -/
def OwnPaid (X : Rel W A K B) (w : W) (C P : Share A K B) (t : A) (κ τ : Share A K B) : Prop :=
  ∀ v, w ≤ v → ∀ π k C₀ P₀, Share.OwnDue (dead v) C P t κ (π, k, (C₀, P₀)) →
    X v C₀ P₀ ∨ ∃ C' P', (π, k, (C', P')) ∈ τ.duesP (dead v) ∧ X v C₀ C' ∧ X v P' P₀

omit [LeafLe W K] in
theorem payCl_edit_left_iff :
    PayCl X w (.life (.edit C P) t κ) τ ↔ PayCl X w κ τ ∧ OwnPaid X w C P t κ τ :=
  ⟨fun h => ⟨fun v hv π k C₀ P₀ hm => h v hv π k C₀ P₀ (Share.mem_duesP_edit.2 (.inl hm)),
      fun v hv π k C₀ P₀ hm => h v hv π k C₀ P₀ (Share.mem_duesP_edit.2 (.inr hm))⟩,
    fun ⟨h₁, h₂⟩ v hv π k C₀ P₀ hm => (Share.mem_duesP_edit.1 hm).elim (h₁ v hv π k C₀ P₀) (h₂ v hv π k C₀ P₀)⟩

/-- DEAD on the left: a dead edit node is its continuation plus its own dues. -/
theorem edit_leHf_dead_iff (ht : dead w t) :
    w ⊩ .life (.edit C P) t κ ≤ₕ τ ↔ w ⊩ κ ≤ₕ τ ∧ OwnPaid LeHf w C P t κ τ := by
  have hh : ∀ v, w ≤ v → (Share.life (.edit C P) t κ).hd (dead v) = κ.hd (dead v) ∧
      (Share.life (.edit C P) t κ).hdR (dead v) = κ.hdR (dead v) := fun v hv =>
    ⟨Share.hd_dead (dead_mono hv ht), Share.hdR_dead (dead_mono hv ht)⟩
  constructor
  · intro h
    have s := leHf_iff.1 h
    refine ⟨leHf_iff.2 ⟨fun v hv => ?_, (payCl_edit_left_iff.1 s.2).1⟩, (payCl_edit_left_iff.1 s.2).2⟩
    have := s.1 v hv; rwa [(hh v hv).1, (hh v hv).2] at this
  · rintro ⟨h, ho⟩
    have s := leHf_iff.1 h
    refine leHf_iff.2 ⟨fun v hv => ?_, payCl_edit_left_iff.2 ⟨s.2, ho⟩⟩
    rw [(hh v hv).1, (hh v hv).2]; exact s.1 v hv

end Dead

/-! ### PAY-UP and IDEM -/

section PayUp
variable {X : Rel W A K B} {w : W} {σ τ τ' T : Share A K B} {a : A}

/-- IDEM. -/
theorem leHf_show_idem : w ⊩ .life .show a (.life .show a T) ≤ₕ .life .show a T :=
  leHf_show_reshare (leHf_refl _ _)

end PayUp

/-! ### RL: a lender inserted at a place position -/

theorem forall₂_set_refl {α : Type*} {R : α → α → Prop} (hR : ∀ x, R x x) :
    ∀ {l : List α} {i : Nat} {x x' : α}, l[i]? = some x → R x x' → List.Forall₂ R l (l.set i x')
  | [], _, _, _, h, _ => by simp at h
  | y :: l, 0, x, x', h, r => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    exact .cons r (List.forall₂_same.2 fun z _ => hR z)
  | y :: l, i + 1, x, x', h, r => by
    simp only [List.getElem?_cons_succ] at h
    exact .cons (hR y) (forall₂_set_refl hR h r)

/-! ### (SANE), pure half: a sane share has no absurd head -/

/-! ### FACE -/

end BorrowCheck.BL
