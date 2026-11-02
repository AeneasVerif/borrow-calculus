module

public import BorrowCheck.LLBCA.Proofs.Path

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A proof-only hereditary property of physical read endpoints. -/
@[irreducible] def Value.ReadProperty (P : Value → Prop) (v : Value) : Prop :=
  ∀ {Q w}, Read v Q w → P w

theorem Value.ReadProperty.root {P : Value → Prop} {v : Value}
    (h : v.ReadProperty P) : P v := by
  rw [Value.ReadProperty] at h
  exact h (.base rfl rfl)

theorem Value.ReadProperty.imp {P Q : Value → Prop} {v : Value}
    (h : v.ReadProperty P) (hPQ : ∀ w, P w → Q w) : v.ReadProperty Q := by
  rw [Value.ReadProperty] at h ⊢
  intro R w hr
  exact hPQ w (h hr)

theorem Value.ReadProperty.child {P : Value → Prop} {v c : Value} {e : PathElem}
    (h : v.ReadProperty P) (hc : v.childAt e = some c) : c.ReadProperty P := by
  rw [Value.ReadProperty] at h ⊢
  intro Q w hr
  exact h (Read.cons_iff.mpr ⟨c, hc, hr⟩)

theorem Value.ReadProperty.of_children {P : Value → Prop} {v : Value}
    (hv : P v) (hc : ∀ e c, v.childAt e = some c → c.ReadProperty P) :
    v.ReadProperty P := by
  rw [Value.ReadProperty]
  intro Q w hr
  cases Q with
  | nil =>
      have he := hr.det (.base rfl rfl)
      exact he ▸ hv
  | cons e Q =>
      obtain ⟨c, he, hr⟩ := Read.cons_iff.mp hr
      exact (Value.ReadProperty.eq_def P c ▸ hc e c he) hr

theorem Value.ReadProperty.map_children {P : Value → Prop} {v w : Value}
    (h : v.ReadProperty P) (hw : P w)
    (hc : ∀ e, w.childAt e = v.childAt e) : w.ReadProperty P := by
  apply Value.ReadProperty.of_children hw
  intro e c he
  exact h.child (hc e ▸ he)

end BorrowCheck.LLBCA

end
