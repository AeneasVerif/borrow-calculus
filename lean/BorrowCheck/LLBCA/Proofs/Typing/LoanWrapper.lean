module

public import BorrowCheck.LLBCA.Proofs.Path

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Read.single_child {S inner : Value} {e : PathElem}
    (hinv : ∀ {e' : PathElem} {u : Value},
      S.childAt e' = some u → e' = e ∧ u = inner)
    {Q : PathElems} {w : Value} (hread : Read S Q w) :
    (Q = [] ∧ S = w) ∨ ∃ Q₀, Q = e :: Q₀ ∧ Read inner Q₀ w := by
  cases Q with
  | nil => exact Or.inl ⟨rfl, Read.det (Read.base rfl rfl) hread⟩
  | cons e' Q =>
      obtain ⟨child, hchild, hr⟩ := Read.cons_iff.mp hread
      obtain ⟨he, hu⟩ := hinv hchild
      subst he; subst hu
      exact Or.inr ⟨Q, rfl, hr⟩

theorem Value.single_child_of_equations {S inner : Value} {e : PathElem}
    (h : ∀ e', S.childAt e' = if e' = e then some inner else none) :
    ∀ {e' u}, S.childAt e' = some u → e' = e ∧ u = inner := by
  intro e' u hu
  rw [h] at hu
  split at hu
  · rename_i he
    exact ⟨he, (Option.some.inj hu).symm⟩
  · cases hu

end BorrowCheck.LLBCA

end
