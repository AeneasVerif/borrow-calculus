module

public import BorrowCheck.BL.Spec.Props

@[expose] public section

/-! Settlement labelled by the atoms of the borrows: `σ.SettlesOn v N` reads only the dues on the atoms `N`.
    Settlement splits along time (`settles_split`); its transfer along the order does not
    (`Examples.two_atoms`, `Examples.chained`) unless the target is settled now (`settlesOn_antitone_now`). -/

namespace BorrowCheck.BL

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead dead_mono)

omit [Worlds W A] [LeafLe W K] in
theorem Share.dues_mono {d d' : A → Bool} (h : ∀ a, d a → d' a) {σ : Share A K B} {o}
    (ho : o ∈ σ.dues d) : o ∈ σ.dues d' := by
  induction ho with
  | tuple hm _ ih => exact .tuple hm ih
  | variant ha hm _ ih => exact .variant ha hm ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont _ ih => exact .cont ih
  | here ha => exact .here (h _ ha)
  | hereTop ha hn => exact .hereTop (h _ ha) hn
  | content _ ih => exact .content ih
  | ex _ ih => exact .ex ih
  | nom ha hm _ ih => exact .nom ha hm ih

omit [Worlds W A] [LeafLe W K] in
/-- Every due sits on one atom. -/
theorem Share.due_atom {d : A → Bool} {σ : Share A K B} {o} (ho : o ∈ σ.dues d) [DecidableEq A] :
    ∃ a, d a ∧ o ∈ σ.dues (fun x => decide (x = a)) := by
  induction ho with
  | tuple hm _ ih => obtain ⟨a, h, h'⟩ := ih; exact ⟨a, h, .tuple hm h'⟩
  | variant ha hm _ ih => obtain ⟨a, h, h'⟩ := ih; exact ⟨a, h, .variant ha hm h'⟩
  | ptr _ ih => obtain ⟨a, h, h'⟩ := ih; exact ⟨a, h, .ptr h'⟩
  | pin _ ih => obtain ⟨a, h, h'⟩ := ih; exact ⟨a, h, .pin h'⟩
  | cont _ ih => obtain ⟨a, h, h'⟩ := ih; exact ⟨a, h, .cont h'⟩
  | @here _ _ a _ ha => exact ⟨a, ha, .here (by simp)⟩
  | @hereTop _ _ a _ ha hn => exact ⟨a, ha, .hereTop (by simp) hn⟩
  | content _ ih => obtain ⟨a, h, h'⟩ := ih; exact ⟨a, h, .content h'⟩
  | ex _ ih => obtain ⟨a, h, h'⟩ := ih; exact ⟨a, h, .ex h'⟩
  | nom ha hm _ ih => obtain ⟨a, h, h'⟩ := ih; exact ⟨a, h, .nom ha hm h'⟩

end BorrowCheck.BL
