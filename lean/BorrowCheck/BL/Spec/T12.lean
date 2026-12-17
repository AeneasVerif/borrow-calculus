module

public import BorrowCheck.BL.Spec.PromTests

@[expose] public section

/-! T12: the candidate `LeH⁺` (`LeHp`). The reader's conjunct of `StepH` is replaced by a frozen order `LeF X` that links
    the promises of two `edit` heads in the owner's relation `X`; `read` heads keep `LeR`. `LeHp'`: the hollow disjunct
    removed at `edit` / `edit` heads (`leHp'_eq`: the same relation, `Head.hollow` of an `edit` head is `false`).
    Decider: `qN n true` / `qN n false` (the pair `(LeHp, LeF LeHp)` at fuel `max σ.size τ.size`, `qN_iff`). -/

namespace BorrowCheck.BL.PayTests.Prom.T12

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A]

open Worlds (dead)

section Defs
variable [Leaf K B] [LeafLe W K]
set_option linter.unusedSectionVars false

/-! The variant `LeHp'`. -/

/-! `LeHp ⊆ LeH`. -/

/-! The fuelled forms: `qN n true` for `LeHp`, `qN n false` for `LeF LeHp`. -/

theorem match_congr {n : ℕ} {X₁ X₂ : Rel W A K B} {v : W} {σ τ : Share A K B}
    (h : max σ.size τ.size ≤ n + 1) (hσ : σ.NomFree) (hτ : τ.NomFree)
    (HX : ∀ v x y, x.NomFree → y.NomFree → max x.size y.size ≤ n → (X₁ v x y ↔ X₂ v x y)) :
    (σ.hd (dead v)).Match X₁ v (τ.hd (dead v)) ↔ (σ.hd (dead v)).Match X₂ v (τ.hd (dead v)) := by
  have hσ' : σ.size ≤ n + 1 := (le_max_left _ _).trans h
  have hτ' : τ.size ≤ n + 1 := (le_max_right _ _).trans h
  let p : Share A K B → Prop := fun x => x.NomFree ∧ x.size ≤ n
  have h1 : ∀ x, (σ.hd (dead v)).Comp x → p x := fun x hx => ⟨σ.comp_hd _ hσ x hx, by
    have := Head.size_comp hx; have := σ.size_hd (dead v) hσ; omega⟩
  have h2 : ∀ x, (τ.hd (dead v)).Comp x → p x := fun x hx => ⟨τ.comp_hd _ hτ x hx, by
    have := Head.size_comp hx; have := τ.size_hd (dead v) hτ; omega⟩
  exact ⟨Head.match_imp_on p h1 h2 fun x y hx hy => (HX v x y hx.1 hy.1 (max_le hx.2 hy.2)).1,
    Head.match_imp_on p h1 h2 fun x y hx hy => (HX v x y hx.1 hy.1 (max_le hx.2 hy.2)).2⟩

end Defs

end BorrowCheck.BL.PayTests.Prom.T12
