module

public import BorrowCheck.BL.Spec.SettleOn

@[expose] public section

/-! Real dues: `Share.Due` that does not read through a lender's node `life none a P` into its promise. -/

namespace BorrowCheck.BL

universe u x w

variable {W : Type u} {A : Type} {K : Type x} {B : Type w} [Worlds W A] [Leaf K B] [LeafLe W K]

inductive Share.DueK (d : A → Bool) : Share A K B → Share A K B × Share A K B → Prop
  | tuple {σs : List (Share A K B)} {σ o} : σ ∈ σs → DueK d σ o → DueK d (.tuple σs) o
  | variant {b : B} {alts : List (Nat × List (Share A K B))} {a σ o} :
      a ∈ alts → σ ∈ a.2 → DueK d σ o → DueK d (.variant b alts) o
  | ptr {b : B} {σ o} : DueK d σ o → DueK d (.ptr b σ) o
  | pin {x : Nat} {σ o} : DueK d σ o → DueK d (.pin x σ) o
  | cont {π : Access A K B} {a : A} {σ o} : π ≠ .none → DueK d σ o → DueK d (.life π a σ) o
  | here {C P : Share A K B} {a : A} {σ} : d a → DueK d (.life (.edit C P) a σ) (C, P)
  | hereTop {C P : Share A K B} {a : A} {σ} : d a → σ.isNone = false →
      DueK d (.life (.edit C P) a σ) (C, .none C.layout)
  | content {C P : Share A K B} {a : A} {σ o} : DueK d C o → DueK d (.life (.edit C P) a σ) o
  | ex {as : List A} {σ o} : DueK d σ o → DueK d (.ex as σ) o

def Share.duesK (d : A → Bool) (σ : Share A K B) : Set (Share A K B × Share A K B) := {o | σ.DueK d o}

omit [Worlds W A] [LeafLe W K] in
theorem Share.DueK.toDue {d : A → Bool} {σ : Share A K B} {o} (h : σ.DueK d o) : σ.Due d o := by
  induction h with
  | tuple hm _ ih => exact .tuple hm ih
  | variant ha hm _ ih => exact .variant ha hm ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont _ _ ih => exact .cont ih
  | here ha => exact .here ha
  | hereTop ha hn => exact .hereTop ha hn
  | content _ ih => exact .content ih
  | ex _ ih => exact .ex ih

omit [Worlds W A] [LeafLe W K] in
theorem Share.DueK.mono {d d' : A → Bool} (h : ∀ a, d a → d' a) {σ : Share A K B} {o}
    (ho : σ.DueK d o) : σ.DueK d' o := by
  induction ho with
  | tuple hm _ ih => exact .tuple hm ih
  | variant ha hm _ ih => exact .variant ha hm ih
  | ptr _ ih => exact .ptr ih
  | pin _ ih => exact .pin ih
  | cont hπ _ ih => exact .cont hπ ih
  | here ha => exact .here (h _ ha)
  | hereTop ha hn => exact .hereTop (h _ ha) hn
  | content _ ih => exact .content ih
  | ex _ ih => exact .ex ih

omit [Worlds W A] [LeafLe W K] in
/-- Every real due sits on one atom. -/
theorem Share.dueK_atom {d : A → Bool} {σ : Share A K B} {o} (ho : σ.DueK d o) [DecidableEq A] :
    ∃ a, d a ∧ σ.DueK (fun x => decide (x = a)) o := by
  induction ho with
  | tuple hm _ ih => obtain ⟨a, h, h'⟩ := ih; exact ⟨a, h, .tuple hm h'⟩
  | variant ha hm _ ih => obtain ⟨a, h, h'⟩ := ih; exact ⟨a, h, .variant ha hm h'⟩
  | ptr _ ih => obtain ⟨a, h, h'⟩ := ih; exact ⟨a, h, .ptr h'⟩
  | pin _ ih => obtain ⟨a, h, h'⟩ := ih; exact ⟨a, h, .pin h'⟩
  | cont hπ _ ih => obtain ⟨a, h, h'⟩ := ih; exact ⟨a, h, .cont hπ h'⟩
  | @here _ _ a _ ha => exact ⟨a, ha, .here (by simp)⟩
  | @hereTop _ _ a _ ha hn => exact ⟨a, ha, .hereTop (by simp) hn⟩
  | content _ ih => obtain ⟨a, h, h'⟩ := ih; exact ⟨a, h, .content h'⟩
  | ex _ ih => obtain ⟨a, h, h'⟩ := ih; exact ⟨a, h, .ex h'⟩

end BorrowCheck.BL
