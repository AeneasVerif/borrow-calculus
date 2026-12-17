module

public import BorrowCheck.BL.Spec.SoundPort

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! `Subtype-SharedLoan`, `Subtype-SharedLoan-Right`, `Subtype-ReservedLoan`, `Subtype-Shared-ReservedLoan`. -/

namespace BorrowCheck.BL

namespace Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts] {A W : Type} [Worlds W A] {ι : Interp A} {D : DeclCtx} {Δ : TyVarCtx} {w v : W}

theorem filterLe_dead_of_set {Γ : LftCtx} {α : Option Lifetime} {Α : LftSet} (hm : Models ι.lft Γ w) (hv : w ≤ v)
    (hd : ∀ γ ∈ Α, dead v (ι.lft γ)) : ∀ γ ∈ LftSet.filterLe Γ α Α, dead v (ι.lft γ) := by
  intro γ hγ
  rcases α with _ | α
  · simp [LftSet.filterLe] at hγ
  · simp only [LftSet.filterLe, Finset.mem_image, Finset.mem_filter] at hγ
    obtain ⟨g, ⟨-, -, β, hβ, hgβ⟩, rfl⟩ := hγ
    exact hm.le hgβ v hv (hd _ hβ)

theorem filterLe_dead_of_lft {Γ : LftCtx} {α : Option Lifetime} {Α : LftSet} (hm : Models ι.lft Γ w) (hv : w ≤ v)
    (hd : dead v (ι.lft α)) : ∀ γ ∈ LftSet.filterLe Γ α Α, dead v (ι.lft γ) := by
  intro γ hγ
  rcases α with _ | α
  · simp [LftSet.filterLe] at hγ
  · simp only [LftSet.filterLe, Finset.mem_image, Finset.mem_filter] at hγ
    obtain ⟨g, ⟨-, hgα, -⟩, rfl⟩ := hγ
    exact hm.le hgα v hv hd

theorem dead_union {Α : LftSet} {β : Option Lifetime} (hd : ∀ γ ∈ Α, dead v (ι.lft γ)) (hb : dead v (ι.lft β)) :
    ∀ γ ∈ Α ∪ {β}, dead v (ι.lft γ) := by
  intro γ hγ
  rcases Finset.mem_union.1 hγ with h | h
  · exact hd γ h
  · rw [Finset.mem_singleton.1 h]; exact hb

end Sound

end BorrowCheck.BL
