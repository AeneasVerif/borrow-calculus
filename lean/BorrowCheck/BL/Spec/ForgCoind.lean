module

public import BorrowCheck.BL.Spec.StepNom

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! `Forgettable-Adt` by coinduction up to a candidate. The candidate is the droppability of the instances of the
    declarations (`InstDrop`) closed under the variance of declared types (`Cg`, leaves: the candidate or the order).
    `cand_le`: the candidate is in the order once its pairs have their heads and, knowing that the closure unfolds,
    their dues. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

section Closure
variable {W A : Type} [Worlds W A] {D : DeclCtx}

/-- The leaves of the variance closure: the pairs of `G` that keep silence and hollowness from their world on, or
    the order. -/
def CandLeaf (G : Rel W A BCLeaf Shape) : Rel W A BCLeaf Shape := fun w x y =>
  (G w x y ∧ ∀ u, w ≤ u → (x.silent (dead u) → y.silent (dead u)) ∧ (x.hollow (dead u) → y.hollow (dead u))) ∨
    w ⊩ x ≤ y

/-- A candidate `G` closed under the variance of declared types, with `CandLeaf G` at the leaves. -/
def CandOf (D : DeclCtx) (G : Rel W A BCLeaf Shape) : Rel W A BCLeaf Shape := fun w x y =>
  G w x y ∨ Cg D (CandLeaf G) w x y

theorem silB_candLeaf {G : Rel W A BCLeaf Shape} : SilB (CandLeaf G) := by
  rintro w x y (⟨-, p⟩ | g) u hu hs
  · exact (p u hu).1 hs
  · exact silent_of_le (le_mono g hu) hs

theorem holB_candLeaf {G : Rel W A BCLeaf Shape} : HolB (CandLeaf G) := by
  rintro w x y (⟨-, p⟩ | g) u hu hs
  · exact (p u hu).2 hs
  · exact hollow_of_le (le_mono g hu) hs

/-- **Coinduction up to the variance closure**: heads of `G`, then dues of `G` knowing that the closure unfolds. -/
theorem cand_le [AdtsDecls D] (hD : D.WellFormed) {G : Rel W A BCLeaf Shape}
    (hmono : ∀ w v x y, w ≤ v → G w x y → G v x y) (hlay : ∀ w x y, G w x y → x.layout = y.layout)
    (hH : ∀ w x y, G w x y → HeadStep (Upto (CandOf D G)) w x y)
    (hDu : Unfolds (Upto (CandOf D G)) → ∀ w x y, G w x y → DuesStep (Upto (CandOf D G)) w x y)
    {w : W} {x y : Sh A} (h : CandOf D G w x y) : w ⊩ x ≤ y := by
  have bmono : ∀ w v x y, w ≤ v → CandLeaf G w x y → CandLeaf G v x y := by
    rintro w v x y hv (⟨g, p⟩ | g)
    · exact .inl ⟨hmono w v x y hv g, fun u hu => p u (hv.trans hu)⟩
    · exact .inr (le_mono g hv)
  have blay : ∀ w x y, CandLeaf G w x y → x.layout = y.layout :=
    fun w x y g => g.elim (fun g => hlay w x y g.1) layout_eq_of_le
  have bH : ∀ w x y, CandLeaf G w x y → HeadStep (Upto (CandOf D G)) w x y := by
    rintro w x y (g | g)
    · exact hH w x y g.1
    · exact fun v hv => ⟨Head.match_mono (fun _ _ _ g => .single (.inr g)) (le_match g hv), le_matchR g hv⟩
  have hX : ∀ w x y, Cg D (CandLeaf G) w x y → CandOf D G w x y := fun _ _ _ g => .inr g
  refine Le.coind_upto₂ (CandOf D G) ?_ ?_ h
  · rintro w x y (g | g)
    · exact hH w x y g
    · exact g.headStepX hD hX bmono blay bH
  · intro hU
    have bD : ∀ w x y, CandLeaf G w x y → DuesStep (Upto (CandOf D G)) w x y := by
      rintro w x y (g | g)
      · exact hDu hU w x y g.1
      · exact fun v hv o ho => (le_duesG g hv ho).mono_rel fun _ _ g => .single (.inr g)
    rintro w x y (g | g)
    · exact hDu hU w x y g
    · exact fun v hv o ho => g.duesX hD hX bmono blay bH bD hv ho

end Closure

section Inst
variable (W A : Type) [Worlds W A] (D : DeclCtx) (Δ : TyVarCtx)

/-- The droppability pairs of the instances of the declarations of `D` that `Forgettable-Adt` speaks of: the
    premises of the rule hold at some earlier world. -/
def InstDrop : Rel W A BCLeaf Shape := fun v x y =>
  ∃ (ι : Interp A) (w : W) (Γ : LftCtx) (T : String) (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Ty),
    w ≤ v ∧ Forgets Δ ι.args w ∧ CodesOk ι w ∧ Models ι.lft Γ w ∧ D.HasTypeDecl T T_d ∧
    (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ ∧ T_d.lifetimes.length = αs.length ∧
    T_d.typeVars.length = τs.length ∧ AdtLftForgettable D Γ T αs ∧
    (∀ j (hj : j < τs.length), T_d.varIsForget j = true → ForgSem W A Δ Γ ∅ false τs[j]) ∧
    x = shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) ∧ y = .empty x.layout

end Inst

end BorrowCheck.BL.Sound
