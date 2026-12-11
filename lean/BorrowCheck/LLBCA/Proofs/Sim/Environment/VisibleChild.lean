module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport

@[expose] public section

/-! # Visible children of a value

The step `Value.VisibleAlong` enters (`Value.visibleChildAt`) and the lifetimes of the BC view
along a visible path (`Read.toBC_lifetimes_subset`). Moved out of `PinnedTransport` so that the
lemmas about `Value.VariantsValid` do not depend on the refinement modules. Proof-only. -/

namespace BorrowCheck.LLBCA

/-! ### Visible paths in a value -/

/-- The child value that `toBC` converts at the path element `e`, if any: the step
    `Value.VisibleAlong` enters. -/
def Value.visibleChildAt : Value → PathElem → Option Value
  | .tuple vs, .field i => vs[i]?
  | .mutBorrow _ _ _ _ _ v, .deref => some v
  | .fakeMutLoan _ v, .loan => some v
  | .shrLoan _ _ _ v, .loan => some v
  | .resLoan true _ _ _ _ v _ _ _ _ _, .loan => some v
  | .box v, .deref => some v
  | .adt _ _ true _ _ vs _ _ _, .field i => vs[i]?
  | .variants _ n _ vs V, .field i => if n < V.length then vs[i]? else none
  | .ifThenElse _ _ v _ _, .ifThenElse => some v
  | _, _ => none

theorem Value.visibleAlong_nil (v : Value) : v.VisibleAlong [] := by
  simp [Value.VisibleAlong]

theorem Value.visibleAlong_cons {v : Value} {e : PathElem} {P : PathElems} :
    v.VisibleAlong (e :: P) ↔ ∃ c, v.visibleChildAt e = some c ∧ c.VisibleAlong P := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => simp [Value.VisibleAlong, Value.visibleChildAt]
      | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
  | mutBorrow =>
      cases e with
      | deref => simp [Value.VisibleAlong, Value.visibleChildAt]
      | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
  | fakeMutLoan =>
      cases e with
      | loan => simp [Value.VisibleAlong, Value.visibleChildAt]
      | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
  | shrLoan =>
      cases e with
      | loan => simp [Value.VisibleAlong, Value.visibleChildAt]
      | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan => simp [Value.VisibleAlong, Value.visibleChildAt]
          | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
      | false => simp [Value.VisibleAlong, Value.visibleChildAt]
  | box =>
      cases e with
      | deref => simp [Value.VisibleAlong, Value.visibleChildAt]
      | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | field i => simp [Value.VisibleAlong, Value.visibleChildAt]
          | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
      | false => simp [Value.VisibleAlong, Value.visibleChildAt]
  | variants T n τs vs V =>
      cases e with
      | field i =>
          by_cases hn : n < V.length
          · simp [Value.VisibleAlong, Value.visibleChildAt, hn]
          · simp [Value.VisibleAlong, Value.visibleChildAt, hn]
      | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
  | ifThenElse =>
      cases e with
      | ifThenElse => simp [Value.VisibleAlong, Value.visibleChildAt]
      | _ => simp [Value.VisibleAlong, Value.visibleChildAt]
  | _ => simp [Value.VisibleAlong, Value.visibleChildAt]

theorem Value.childAt_of_visibleChildAt {v c : Value} {e : PathElem}
    (h : v.visibleChildAt e = some c) : v.childAt e = some c := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => simpa [Value.visibleChildAt, Value.childAt] using h
      | _ => simp [Value.visibleChildAt] at h
  | mutBorrow =>
      cases e with
      | deref => simpa [Value.visibleChildAt, Value.childAt] using h
      | _ => simp [Value.visibleChildAt] at h
  | fakeMutLoan =>
      cases e with
      | loan => simpa [Value.visibleChildAt, Value.childAt] using h
      | _ => simp [Value.visibleChildAt] at h
  | shrLoan =>
      cases e with
      | loan => simpa [Value.visibleChildAt, Value.childAt] using h
      | _ => simp [Value.visibleChildAt] at h
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan => simpa [Value.visibleChildAt, Value.childAt] using h
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | box =>
      cases e with
      | deref => simpa [Value.visibleChildAt, Value.childAt] using h
      | _ => simp [Value.visibleChildAt] at h
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | field i => simpa [Value.visibleChildAt, Value.childAt] using h
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | variants T n τs vs V =>
      cases e with
      | field i =>
          by_cases hn : n < V.length
          · simpa [Value.visibleChildAt, Value.childAt, hn] using h
          · simp [Value.visibleChildAt, hn] at h
      | _ => simp [Value.visibleChildAt] at h
  | ifThenElse =>
      cases e with
      | ifThenElse => simpa [Value.visibleChildAt, Value.childAt] using h
      | _ => simp [Value.visibleChildAt] at h
  | _ => simp [Value.visibleChildAt] at h

theorem Value.toBC_lifetimes_visibleChildAt {v c : Value} {e : PathElem}
    (h : v.visibleChildAt e = some c) : c.toBC.lifetimes ⊆ v.toBC.lifetimes := by
  intro x hx
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at h
          simp only [Value.toBC, BC.Ty.lifetimes]
          exact mem_foldl_union_lifetimes.mpr
            (Or.inr ⟨c.toBC, List.mem_map.mpr ⟨c, List.mem_of_getElem? h, rfl⟩, hx⟩)
      | _ => simp [Value.visibleChildAt] at h
  | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp [Value.toBC, BC.Ty.lifetimes, hx]
      | _ => simp [Value.visibleChildAt] at h
  | fakeMutLoan =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp [Value.toBC, BC.Ty.lifetimes, hx]
      | _ => simp [Value.visibleChildAt] at h
  | shrLoan vis =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases vis with
          | false => simpa [Value.toBC] using hx
          | true => simp [Value.toBC, BC.Ty.lifetimes, hx]
      | _ => simp [Value.visibleChildAt] at h
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at h
              subst h
              simp [Value.toBC, BC.Ty.lifetimes, hx]
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | box =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simpa [Value.toBC, BC.Ty.lifetimes] using hx
      | _ => simp [Value.visibleChildAt] at h
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.visibleChildAt] at h
              simp only [Value.toBC, BC.Ty.lifetimes]
              exact mem_foldl_union_lifetimes.mpr
                (Or.inr ⟨c.toBC, List.mem_map.mpr ⟨c, List.mem_of_getElem? h, rfl⟩, hx⟩)
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | variants T n τs vs V =>
      cases e with
      | field i =>
          by_cases hn : n < V.length
          · simp only [Value.visibleChildAt, hn, ↓reduceIte] at h
            simp only [Value.toBC]
            exact BC.Ty.mem_lifetimes_variants.mpr ⟨vs.map Value.toBC,
              List.mem_iff_getElem.mpr ⟨n, by simpa using hn, List.getElem_set_self ..⟩,
              c.toBC, List.mem_map.mpr ⟨c, List.mem_of_getElem? h, rfl⟩, hx⟩
          · simp [Value.visibleChildAt, hn] at h
      | _ => simp [Value.visibleChildAt] at h
  | ifThenElse s b =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases b with
          | false => simp [Value.toBC, BC.Ty.lifetimes, hx]
          | true => simp [Value.toBC, BC.Ty.lifetimes, hx]
      | _ => simp [Value.visibleChildAt] at h
  | _ => simp [Value.visibleChildAt] at h

/-- The lifetimes of the BC view of a value read along a visible path are lifetimes of the BC
    view of the root. -/
theorem Read.toBC_lifetimes_subset {v r : Value} {P : PathElems} (h : Read v P r)
    (hv : v.VisibleAlong P) : r.toBC.lifetimes ⊆ v.toBC.lifetimes := by
  induction P generalizing v with
  | nil =>
      have he := Read.det h (.base rfl rfl)
      subst he
      exact Finset.Subset.refl _
  | cons e P ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h
      obtain ⟨c', hc', hv'⟩ := Value.visibleAlong_cons.mp hv
      obtain rfl : c' = c :=
        Option.some.inj ((Value.childAt_of_visibleChildAt hc').symm.trans hc)
      exact (ih hcr hv').trans (Value.toBC_lifetimes_visibleChildAt hc')

end BorrowCheck.LLBCA

end
