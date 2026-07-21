import BorrowCheck.LLBCA.ToBC

namespace BorrowCheck.LLBCA

/-- Resolve a named binding selected in an exactly converted binding list back to the original
    LLBC^α binding and its exact converted value. -/
theorem bindingsToBC_resolve {bl : List (TypedBinder × Value)}
    {x : String} {j : Nat} {τ : BC.Value}
    (hfind : (bindingsToBC bl).findIdx? (fun p => p.1 == x) = some j)
    (hlook : ((bindingsToBC bl)[j]?).map Prod.snd = some τ) :
    ∃ i v, bl.findIdx? (fun p => p.1.binder == .named x) = some i ∧
      (bl[i]?).map Prod.snd = some v ∧ v.toBC = τ := by
  induction bl generalizing j with
  | nil => simp [bindingsToBC] at hfind
  | cons head rest ih =>
      obtain ⟨b, v⟩ := head
      cases hb : b.binder with
      | anon =>
          simp only [bindingsToBC, List.filterMap_cons, hb] at hfind hlook
          obtain ⟨i, v', hfi, hli, hto⟩ := ih hfind hlook
          refine ⟨i + 1, v', ?_, by simpa using hli, hto⟩
          simp [List.findIdx?_cons, hb, hfi]
      | named nm =>
          simp only [bindingsToBC, List.filterMap_cons, hb] at hfind hlook
          by_cases hnm : nm = x
          · subst hnm
            simp only [List.findIdx?_cons, beq_self_eq_true, if_true, Option.some.injEq] at hfind
            subst hfind
            simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hlook
            subst hlook
            refine ⟨0, v, ?_, by simp, rfl⟩
            simp [List.findIdx?_cons, hb]
          · have hne : (nm == x) = false := by simpa using hnm
            simp only [List.findIdx?_cons, hne] at hfind
            obtain ⟨j', hj', hje⟩ := Option.map_eq_some_iff.mp hfind
            subst hje
            simp only [List.getElem?_cons_succ] at hlook
            obtain ⟨i, v', hfi, hli, hto⟩ := ih hj' hlook
            refine ⟨i + 1, v', ?_, by simpa using hli, hto⟩
            have hbne : (b.binder == BC.Binder.named x) = false := by
              rw [hb]
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h
              exact hnm (by injection h)
            simp [List.findIdx?_cons, hbne, hfi]

/-- Environment-level named lookup correspondence for exact conversion. -/
theorem Env.toBC_resolve {Ω : Env} {x : String} {j : Nat} {τ : BC.Value}
    (hfind : Ω.toBC.findVarPos x = some j) (hlook : Ω.toBC.lookup j = some τ) :
    ∃ i v, Ω.findVarPos x = some i ∧ Ω.lookup i = some v ∧ v.toBC = τ := by
  exact bindingsToBC_resolve hfind hlook

end BorrowCheck.LLBCA
