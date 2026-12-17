module

public import BorrowCheck.BL.Spec.PayCongr

@[expose] public section

namespace BorrowCheck.BL

variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B]

open Worlds (dead)

section Spine
variable {A' : Type} {K' B' : Type*} [Leaf K' B']

/-- No `edit` node reachable through pins, loans, lenders and readers. -/
def Share.SpineFree : Share A' K' B' → Bool
  | .pin _ σ => σ.SpineFree
  | .life (.edit _ _) _ _ => false
  | .life _ _ σ => σ.SpineFree
  | _ => true

theorem Share.mem_duesP_pin {d : A' → Bool} {y : Nat} {σ : Share A' K' B'} {x} :
    x ∈ (Share.pin y σ).duesP d ↔ x ∈ σ.duesP d :=
  ⟨fun h => by cases h with | pin h => exact h, .pin⟩

theorem Share.mem_duesP_life {d : A' → Bool} {acc : Access A' K' B'} {a : A'} {σ : Share A' K' B'} {x}
    (hacc : ∀ C P, acc ≠ .edit C P) : x ∈ (Share.life acc a σ).duesP d ↔ x ∈ σ.duesP d :=
  ⟨fun h => by
    cases h with
    | cont h => exact h
    | here => exact (hacc _ _ rfl).elim
    | hereTop => exact (hacc _ _ rfl).elim
    | content => exact (hacc _ _ rfl).elim, .cont⟩

end Spine

namespace PayCl

variable {X : Rel W A K B}

theorem of_duesP {w : W} {σ σ' τ τ' : Share A K B} (hσ : ∀ d x, x ∈ σ'.duesP d → x ∈ σ.duesP d)
    (hτ : ∀ d x, x ∈ τ.duesP d → x ∈ τ'.duesP d) (h : PayCl X w σ τ) : PayCl X w σ' τ' :=
  h.congr [] (fun _ _ _ _ hm => ⟨_, rfl, hσ _ _ hm⟩) (fun _ _ _ _ hm => hτ _ _ hm)

theorem cont_iff_right {w : W} {acc : Access A K B} {a : A} {σ τ : Share A K B} (hacc : ∀ C P, acc ≠ .edit C P) :
    PayCl X w σ (.life acc a τ) ↔ PayCl X w σ τ :=
  ⟨of_duesP (fun _ _ => id) (fun _ _ => (Share.mem_duesP_life hacc).1),
    of_duesP (fun _ _ => id) (fun _ _ => (Share.mem_duesP_life hacc).2)⟩

theorem loan_iff_right {w : W} {a : A} {σ τ : Share A K B} : PayCl X w σ (.life .none a τ) ↔ PayCl X w σ τ :=
  cont_iff_right fun _ _ => by simp

end PayCl

end BorrowCheck.BL
