module

public import BorrowCheck.BL.Sem.NarrowWalkDSPureLoc

@[expose] public noncomputable section

/-! The witness of the narrowing is ours to choose: `DSRep w N x P x'` puts, at every dead wrapper the walk along `P`
    crosses, a content that pays its own promise and is funded. Then `x'` is below `x`, keeps the walk, and satisfies
    `WalkDS` by construction. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC
open Worlds (dead dead_mono)

section Rep

variable {W A K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K]

variable {w : W} {N : A → Prop}

/-- Every dead wrapper anywhere inside a funded share pays its own promise. -/
theorem walkDS_funded (hN : ∀ e, N e → dead w e) {R : Share A K B} (hF : R.FundedH w) (P : List SStepG) :
    WalkDS w N R P := by
  intro C P₁ e σ hc he v hv
  have hd : ∀ u, v ≤ u → dead u e := fun u hu => dead_mono (_root_.le_trans hv hu) (hN e he)
  refine ⟨?_, fun u hu π k C₁ P₂ hm => ?_⟩
  · obtain ⟨π₀, h⟩ := hc.dueP (d := dead v) (π := []) (k := .here) (o := (C, P₁)) (.here (hd v le_rfl))
    exact hF v hv π₀ _ C P₁ h
  · obtain ⟨π₀, h⟩ := hc.dueP (d := dead u) (π := .content :: π) (k := k) (o := (C₁, P₂)) (.content hm)
    exact hF u (_root_.le_trans hv hu) π₀ _ C₁ P₂ h

theorem FundedH.mono {R : Share A K B} {v : W} (hF : R.FundedH w) (hv : w ≤ v) : R.FundedH v :=
  fun u hu => hF u (_root_.le_trans hv hu)

/-- One dead wrapper: a self-paying funded content stands below any content. -/
theorem leHf_deadContent {C R P₁ σ : Share A K B} {e : A} (he : dead w e) (hRP : ∀ v, w ≤ v → v ⊩ R ≤ₕ P₁)
    (hF : R.FundedH w) : w ⊩ .life (.edit R P₁) e σ ≤ₕ .life (.edit C P₁) e σ := by
  have hs := leHf_iff.1 (leHf_refl w σ)
  refine leHf_iff.2 ⟨fun v hv => ?_, fun v hv π k C₁ P₂ hm => ?_⟩
  · have hd : dead v e = true := dead_mono hv he
    simp only [Share.hd, hd, ite_true]
    rw [Share.hdR_dead hd, Share.hdR_dead hd]
    exact hs.1 v hv
  · change Share.DueP _ _ _ at hm
    cases hm with
    | cont h => exact .inr ⟨C₁, P₂, .cont h, leHf_refl _ _, leHf_refl _ _⟩
    | here _ => exact .inl (hRP v hv)
    | hereTop _ _ => exact .inl (leHf_none_iff.2 ⟨rfl, FundedH.mono hF hv⟩)
    | content h => exact .inl (hF v hv _ _ C₁ P₂ h)

theorem dsrep_forall₂_refl {α : Type} {r : α → α → Prop} (hr : ∀ x, r x x) : ∀ l : List α, List.Forall₂ r l l
  | [] => .nil
  | x :: l => .cons (hr x) (dsrep_forall₂_refl hr l)

theorem dsrep_forall₂_set {α : Type} {r : α → α → Prop} (hr : ∀ x, r x x) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length) (y : α), r y l[i] → List.Forall₂ r (l.set i y) l
  | [], _, hi, _, _ => absurd hi (by simp)
  | x :: l, 0, _, y, h => by
    simp only [List.set_cons_zero]
    exact .cons h (dsrep_forall₂_refl hr l)
  | x :: l, i + 1, hi, y, h => by
    simp only [List.set_cons_succ]
    exact .cons (hr x) (dsrep_forall₂_set hr l i (by simpa using hi) y h)
termination_by l => l.length

section Walk

variable (w N) in
/-- What `WalkDS` asks at one node. -/
def DSAt (z : Share A K B) : Prop :=
  ∀ C P₁ e σ, z = .life (.edit C P₁) e σ → N e → ∀ v, w ≤ v → v ⊩ C ≤ₕ P₁ ∧ C.FundedH v

end Walk

end Rep

end BorrowCheck.BL
