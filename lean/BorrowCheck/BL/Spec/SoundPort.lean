module

public import BorrowCheck.BL.Spec.SoundEnd

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The fields of `SubtypeLaws` and `ForgettableLaws` ported from the fragment copies, proved as stated. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts] {A : Type}

/-- `ι` with every type variable read as itself: raw shapes, absurd shares. -/
def _root_.BorrowCheck.BL.Interp.raw (ι : Interp A) : Interp A :=
  { ι with args := ⟨Shape.var, fun a => .absurdOf (.base (.var a)), fun _ => by simp [Layout.ofShape],
      fun _ => Share.over_absurdOf _, fun _ => none, fun _ _ _ h => by simp at h⟩ }

theorem _root_.BorrowCheck.BL.Interp.shapeOf_raw (ι : Interp A) (τ : Ty) : ι.raw.shapeOf τ = τ.shape := shapeSubst_var _

variable {W : Type} [Worlds W A] {ι : Interp A} {w : W} {D : DeclCtx} {Δ : TyVarCtx}

theorem shapeOf_of_leR {τ τ' : Ty} (h : w ⊩ shareIn ι τ ≤ʳ shareIn ι τ') : ι.shapeOf τ = ι.shapeOf τ' := by
  have := layout_eq_of_leR h
  rw [layout_shareIn, layout_shareIn] at this
  exact Layout.ofShape_injective this

theorem dead_filterLe {Γ : LftCtx} (hm : Models ι.lft Γ w) {v : W} (hv : w ≤ v) {Α : LftSet} {μ : Option Lifetime}
    (hd : ∀ γ ∈ Α, dead v (ι.lft γ)) : ∀ γ ∈ LftSet.filterLe Γ μ Α, dead v (ι.lft γ) := fun γ hγ => by
  obtain ⟨-, -, δ, hδ, hγδ⟩ := LftSet.mem_filterLe.1 hγ
  exact hm.le hγδ v hv (hd δ hδ)

theorem leafLe_of_leR {k k' : BCLeaf} (h : w ⊩ (Share.val k : Share A BCLeaf Shape) ≤ʳ .val k') :
    LeafLe.le w k k' := by
  have := leR_iff.1 h w le_rfl
  simpa [Share.hdR, Head.MatchR, Head.hollow, Head.MatchS] using this

end BorrowCheck.BL.Sound
