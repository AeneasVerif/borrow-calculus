module

public import BorrowCheck.BL.Spec.Syntax

@[expose] public section

namespace BorrowCheck.BL

universe v w

variable {A : Type} {K : Type w} {B : Type v}

/-- The pointee of a reference: under its pins a key, a reader node or nobody. -/
def Share.RefPointee : Share A K B → Bool
  | .pin _ σ => σ.RefPointee
  | .life (.edit _ _) _ (.none _) => true
  | .life (.read _) _ (.none _) => true
  | .none _ => true
  | _ => false

theorem Share.refPointee_unpin : (σ : Share A K B) → σ.RefPointee = σ.unpin.RefPointee
  | .pin _ σ => by simpa [Share.RefPointee, Share.unpin] using Share.refPointee_unpin σ
  | .val _ | .empty _ | .tuple _ | .variant _ _ | .ptr _ _ | .none _ | .life _ _ _ | .nom _ _ _ _ | .fn _ _ _ | .ex _ _ => rfl

theorem Share.refPointee_unpin_cases : (σ : Share A K B) → σ.RefPointee = true →
    (∃ C P a L, σ.unpin = .life (.edit C P) a (.none L)) ∨ (∃ U a L, σ.unpin = .life (.read U) a (.none L)) ∨
      ∃ L, σ.unpin = .none L
  | .pin _ σ, h => by simpa [Share.RefPointee, Share.unpin] using Share.refPointee_unpin_cases σ h
  | .life (.edit C P) a (.none L), _ => .inl ⟨C, P, a, L, rfl⟩
  | .life (.read U) a (.none L), _ => .inr (.inl ⟨U, a, L, rfl⟩)
  | .none L, _ => .inr (.inr ⟨L, rfl⟩)

theorem Share.refPointee_edit_cont {σ : Share A K B} {C P : Share A K B} {a : A} {κ : Share A K B}
    (h : σ.RefPointee = true) (he : σ.unpin = .life (.edit C P) a κ) : ∃ L, κ = .none L := by
  rcases Share.refPointee_unpin_cases σ h with ⟨_, _, _, L, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, h'⟩ <;> rw [he] at h' <;>
    cases h'
  exact ⟨L, rfl⟩

end BorrowCheck.BL
