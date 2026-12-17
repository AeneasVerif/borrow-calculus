module

public import BorrowCheck.BL.Spec.Props

@[expose] public section

/-! Coinduction up to the order in two passes: the heads of a candidate first, then its dues, which may use
    everything the heads give (`Unfolds`: layouts, silence, completeness, the reader's order). -/

namespace BorrowCheck.BL

universe u v w x

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead)

/-- The head clauses of `Step`. -/
def HeadStep (le : Rel W A K B) : Rel W A K B := fun w σ τ => ∀ v, w ≤ v →
  (σ.hd (dead v)).Match le v (τ.hd (dead v)) ∧ (σ.hdR (dead v)).MatchR LeR v (τ.hdR (dead v))

/-- The dues clause of `Step`. -/
def DuesStep (le : Rel W A K B) : Rel W A K B := fun w σ τ => ∀ v, w ≤ v →
  ∀ x ∈ σ.duesG (dead v), Chain (le v) (τ.duesUnder (dead v) x.1) x.2.1 x.2.2

theorem step_iff_heads_dues {le : Rel W A K B} {w : W} {σ τ : Share A K B} :
    Step le w σ τ ↔ HeadStep le w σ τ ∧ DuesStep le w σ τ :=
  ⟨fun h => ⟨fun v hv => ⟨(h v hv).1, (h v hv).2.1⟩, fun v hv => (h v hv).2.2⟩,
    fun h v hv => ⟨(h.1 v hv).1, (h.1 v hv).2, h.2 v hv⟩⟩

/-- `Upto R` unfolds as soon as the pairs of `R` have their heads. -/
theorem Upto.unfolds_of_heads {R : Rel W A K B} (hH : ∀ w σ τ, R w σ τ → HeadStep (Upto R) w σ τ) :
    Unfolds (Upto R) := by
  have lnk : ∀ {w v : W} {x y : Share A K B}, w ≤ v → ((∃ w₀, w₀ ≤ w ∧ R w₀ x y) ∨ w ⊩ x ≤ y) →
      (x.hd (dead v)).Match (Upto R) v (y.hd (dead v)) ∧ (x.hdR (dead v)).MatchR LeR v (y.hdR (dead v)) := by
    rintro w v x y hv (⟨w₀, hw, g⟩ | g)
    · exact hH w₀ x y g v (hw.trans hv)
    · exact ⟨Head.match_mono (le' := Upto R) (fun _ _ _ g => Relation.TransGen.single (Or.inr g))
        (le_match g hv), le_matchR g hv⟩
  intro w v x y hv c
  unfold Upto at c
  induction c with
  | single g => exact Relation.TransGen.single (lnk hv g)
  | tail _ g ih => exact Relation.TransGen.tail ih (lnk hv g)

/-- Coinduction up to the order in two passes: heads, then dues knowing that `Upto R` unfolds. -/
theorem Le.coind_upto₂ (R : Rel W A K B) (hH : ∀ w σ τ, R w σ τ → HeadStep (Upto R) w σ τ)
    (hD : Unfolds (Upto R) → ∀ w σ τ, R w σ τ → DuesStep (Upto R) w σ τ) {w : W} {σ τ : Share A K B}
    (hr : R w σ τ) : w ⊩ σ ≤ τ :=
  Le.coind_upto R (fun w σ τ r => step_iff_heads_dues.2 ⟨hH w σ τ r, hD (Upto.unfolds_of_heads hH) w σ τ r⟩) hr

end BorrowCheck.BL
