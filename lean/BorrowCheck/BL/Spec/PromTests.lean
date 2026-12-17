module

public import BorrowCheck.BL.Spec.PayOrder

@[expose] public section

/-! T-P3: two candidate strengthenings of `≤ₚ` that relate the TYPE's promise of a live `&mut` to the WITNESS's.
    (H) `LeH`: the greatest `X` with, at every future `v`, the owner's heads matched with `X` at the components
    (`Head.Match X v`), the reader's heads as in `Step`, and the positional paying clause `PayCl X`; no flat `≤`.
    (C) `LeC`: the greatest `X` with the flat order, `PayCl X` and the promise clause `PromsCl X` (`switch-owner-on-paper.md` §3.4
    (β)): at every future `v`, for EVERY live `edit` node of `σ` and EVERY live `edit` node of `τ` at the same position
    (a `here` due under `alive v`), the bound's promise is `X`-below the witness's.
    Deciders: the fuelled forms at `max σ.size τ.size` (`leHN_iff`, `leCN_iff`). -/

namespace BorrowCheck.BL.PayTests.Prom

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A]

open Worlds (dead)

section Defs
variable [Leaf K B] [LeafLe W K]
set_option linter.unusedSectionVars false

theorem payCl_congr {n : ℕ} {X Y : Rel W A K B} {w : W} {σ τ : Share A K B} (h : max σ.size τ.size ≤ n + 1)
    (hσ : σ.NomFree) (hτ : τ.NomFree)
    (H : ∀ v x y, x.NomFree → y.NomFree → max x.size y.size ≤ n → (X v x y ↔ Y v x y)) :
    PayCl X w σ τ ↔ PayCl Y w σ τ := by
  have hσ' : σ.size ≤ n + 1 := (le_max_left _ _).trans h
  have hτ' : τ.size ≤ n + 1 := (le_max_right _ _).trans h
  refine forall_congr' fun v => imp_congr_right fun _ =>
    forall_congr' fun π => forall_congr' fun k => forall_congr' fun C => forall_congr' fun P =>
    forall_congr' fun hd => ?_
  have hdσ : Share.DueP (dead v) σ (π, k, (C, P)) := hd
  have hn := dueP_nomFree hdσ hσ; have hs := dueP_size hdσ hσ
  simp only at hn hs
  refine or_congr (H v _ _ hn.1 hn.2 (by omega)) (exists_congr fun C' => exists_congr fun P' => and_congr_right
    fun hd' => ?_)
  have hdτ : Share.DueP (dead v) τ (π, k, (C', P')) := hd'
  have hn' := dueP_nomFree hdτ hτ; have hs' := dueP_size hdτ hτ
  simp only at hn' hs'
  exact and_congr (H v _ _ hn.1 hn'.1 (by omega)) (H v _ _ hn'.2 hn.2 (by omega))

theorem payCl_iff_paysAt {X : Rel W A K B} {w : W} {σ τ : Share A K B} (hσ : σ.NomFree) (hτ : τ.NomFree) :
    PayCl X w σ τ ↔ ∀ v, w ≤ v → PaysAt X v σ τ := by
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  simp only [PaysAt, duesP_eq σ hσ, duesP_eq τ hτ, Set.mem_ofPred_eq]
  constructor
  · rintro h ⟨π, k, C, P⟩ hx
    rcases h π k C P hx with h | ⟨C', P', h₁, h₂, h₃⟩
    · exact .inl h
    · exact .inr ⟨(π, k, C', P'), h₁, rfl, rfl, h₂, h₃⟩
  · intro h π k C P hx
    rcases h _ hx with h | ⟨⟨π', k', C', P'⟩, h₁, e₁, e₂, h₂, h₃⟩
    · exact .inl h
    · simp only at e₁ e₂ h₂ h₃; subst e₁ e₂; exact .inr ⟨C', P', h₁, h₂, h₃⟩

end Defs

end BorrowCheck.BL.PayTests.Prom
