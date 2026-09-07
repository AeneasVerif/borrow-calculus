/- Exact LLBC^α/BC environment conversion lemmas. -/
module

public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Proofs.Env

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Resolve a named binding selected in an exactly converted binding list back to the original
    LLBC^α binding and its exact converted value. -/
private theorem bindingsToBC_resolve {bl : List (TypedBinder × Value)}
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
  obtain ⟨i, v, hfi, hli, hto⟩ :=
    bindingsToBC_resolve (bl := Ω.curFrame.bindings) hfind hlook
  exact ⟨i, v, hfi, Env.lookup_of_curFrame hli, hto⟩

/-- Updating corresponding named bindings commutes with exact binding-list conversion. -/
theorem bindingsToBC_update {new_l : Value} {new_r : BC.Value}
    (hnew : new_l.toBC = new_r) {bl : List (TypedBinder × Value)} {x : String} :
    ∀ {i_l i_r : Nat} {b_l : TypedBinder} {old_l : Value} {old_r : BC.Value},
      bl.findIdx? (fun p => p.1.binder == .named x) = some i_l →
      bl[i_l]? = some (b_l, old_l) →
      (bindingsToBC bl).findIdx? (fun p => p.1 == x) = some i_r →
      (bindingsToBC bl)[i_r]? = some (x, old_r) →
      bindingsToBC (bl.set i_l (b_l, new_l)) =
        (bindingsToBC bl).set i_r (x, new_r) := by
  induction bl generalizing x with
  | nil =>
      intro i_l i_r b_l old_l old_r hfind
      simp at hfind
  | cons head rest ih =>
      obtain ⟨b, v⟩ := head
      cases hb : b.binder with
      | anon =>
          intro i_l i_r b_l old_l old_r hfind hget hfind_r hget_r
          have hhead : (b.binder == BC.Binder.named x) = false := by rw [hb]; simp
          simp only [List.findIdx?_cons, hhead] at hfind
          obtain ⟨i_l', hfind', hi⟩ := Option.map_eq_some_iff.mp hfind
          subst hi
          simp only [List.getElem?_cons_succ] at hget
          simp only [bindingsToBC, List.filterMap_cons, hb] at hfind_r hget_r ⊢
          simpa [bindingsToBC, hb] using ih hfind' hget hfind_r hget_r
      | named nm =>
          intro i_l i_r b_l old_l old_r hfind hget hfind_r hget_r
          simp only [bindingsToBC, List.filterMap_cons, hb] at hfind_r hget_r ⊢
          by_cases hnm : nm = x
          · subst hnm
            have hbtrue : (b.binder == BC.Binder.named nm) = true := by rw [hb]; simp
            simp only [List.findIdx?_cons, hbtrue] at hfind
            simp only [List.findIdx?_cons, beq_self_eq_true, if_true, Option.some.injEq] at hfind_r
            simp at hfind
            have hil : i_l = 0 := hfind.symm
            have hir : i_r = 0 := hfind_r.symm
            subst i_l; subst i_r
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget hget_r
            obtain ⟨rfl, rfl⟩ := hget
            obtain ⟨_, hold⟩ := hget_r
            subst hold
            simp [hb, hnew]
          · have hne : (nm == x) = false := by simpa using hnm
            have hbne : (b.binder == BC.Binder.named x) = false := by
              rw [hb]
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h
              exact hnm (by injection h)
            simp only [List.findIdx?_cons, hbne] at hfind
            simp only [List.findIdx?_cons, hne] at hfind_r
            obtain ⟨i_l', hfind', hi_l⟩ := Option.map_eq_some_iff.mp hfind
            obtain ⟨i_r', hfind_r', hi_r⟩ := Option.map_eq_some_iff.mp hfind_r
            subst hi_l; subst hi_r
            simp only [List.getElem?_cons_succ] at hget hget_r
            simpa [bindingsToBC, hb] using ih hfind' hget hfind_r' hget_r

end BorrowCheck.LLBCA

end
