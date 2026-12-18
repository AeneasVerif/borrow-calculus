module

public import BorrowCheck.PL.Proofs.Determinism.RenamingLemmas

@[expose] public section

namespace BorrowCheck.PL

open BorrowCheck

/-! # Basic heap, environment and value-identifier lemmas

Facts about `Heap.lookup`, `Heap.update`, `Heap.dom` and `Env.lookup` that do
not mention renamings, together with the identifier bookkeeping used by the
closure invariant. -/

/-! ## Heaps -/

theorem Heap.mem_dom_iff_lookup {H : Heap} {id_block : BlockId} :
    id_block ∈ H.dom ↔ ∃ blk, H.lookup id_block = some blk := by
  simp only [Heap.dom, Finmap.mem_keys, Heap.lookup]
  exact Finmap.mem_iff

theorem Heap.mem_dom_of_lookup {H : Heap} {id_block : BlockId} {blk : Block}
    (h : H.lookup id_block = some blk) : id_block ∈ H.dom :=
  Heap.mem_dom_iff_lookup.mpr ⟨blk, h⟩

theorem Heap.lookup_eq_none_of_notMem_dom {H : Heap} {id_block : BlockId}
    (h : id_block ∉ H.dom) : H.lookup id_block = none := by
  by_contra hne
  obtain ⟨blk, hb⟩ := Option.ne_none_iff_exists'.mp hne
  exact h (Heap.mem_dom_of_lookup hb)

@[simp] theorem Heap.lookup_update_self (H : Heap) (id_block : BlockId)
    (blk : Block) : (H.update id_block blk).lookup id_block = some blk :=
  Finmap.lookup_insert _

theorem Heap.lookup_update_ne (H : Heap) {j id_block : BlockId} (blk : Block)
    (h : j ≠ id_block) : (H.update id_block blk).lookup j = H.lookup j :=
  Finmap.lookup_insert_of_ne _ h

theorem Heap.mem_dom_update {H : Heap} {j id_block : BlockId} {blk : Block} :
    j ∈ (H.update id_block blk).dom ↔ j = id_block ∨ j ∈ H.dom := by
  simp only [Heap.dom, Finmap.mem_keys, Heap.update]
  exact Finmap.mem_insert

theorem Heap.dom_subset_dom_update (H : Heap) (id_block : BlockId)
    (blk : Block) : H.dom ⊆ (H.update id_block blk).dom := by
  intro j hj
  exact Heap.mem_dom_update.mpr (Or.inr hj)

theorem Heap.dom_update_of_mem {H : Heap} {id_block : BlockId} {blk : Block}
    (h : id_block ∈ H.dom) : (H.update id_block blk).dom = H.dom := by
  ext j
  rw [Heap.mem_dom_update]
  constructor
  · rintro (rfl | hj)
    · exact h
    · exact hj
  · intro hj
    exact Or.inr hj

/-! ## Environments -/

theorem Env.mem_of_lookup {Ω : Env} {x : String} {id_block : BlockId}
    (h : Ω.lookup x = some id_block) : EnvElem.binding x id_block ∈ Ω := by
  induction Ω with
  | nil => simp [Env.lookup] at h
  | cons e Ω ih =>
      cases e with
      | frame => simp [Env.lookup] at h
      | binding y j =>
          simp only [Env.lookup] at h
          by_cases hx : x = y
          · subst hx
            simp only [ite_eq_left trivial, Option.some.injEq] at h
            subst h
            exact List.mem_cons_self
          · rw [ite_eq_right hx] at h
            exact List.mem_cons_of_mem _ (ih h)

/-! ## Identifiers occurring in updated lists -/

theorem Values.ids_set (vs : List Value) (i : Nat) (w : Value) :
    Values.ids (vs.set i w) ⊆ Values.ids vs ∪ w.ids := by
  induction vs generalizing i with
  | nil => simp
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [List.set_cons_zero, Values.ids_cons]
          intro j hj
          rcases Finset.mem_union.mp hj with h | h
          · exact Finset.mem_union.mpr (Or.inr h)
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h)))
      | succ i =>
          simp only [List.set_cons_succ, Values.ids_cons]
          intro j hj
          rcases Finset.mem_union.mp hj with h | h
          · exact Finset.mem_union.mpr
              (Or.inl (Finset.mem_union.mpr (Or.inl h)))
          · rcases Finset.mem_union.mp (ih i h) with h' | h'
            · exact Finset.mem_union.mpr
                (Or.inl (Finset.mem_union.mpr (Or.inr h')))
            · exact Finset.mem_union.mpr (Or.inr h')

theorem Values.ids_of_getElem? {vs : List Value} {i : Nat} {v : Value}
    (h : vs[i]? = some v) : v.ids ⊆ Values.ids vs :=
  Values.ids_subset_of_mem (List.mem_of_getElem? h)

theorem Values.ids_subset_of_forall {vs : List Value} {s : Finset BlockId}
    (h : ∀ (i : Nat) (hi : i < vs.length), vs[i].ids ⊆ s) : Values.ids vs ⊆ s := by
  intro j hj
  obtain ⟨x, hx, hjx⟩ := Values.mem_ids_iff.mp hj
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact h i hi hjx

/-! ## Outcomes -/

theorem Outcome.eq_state_of_lift {o : Outcome} {r : BC.Result} {S : State}
    (h : o.lift = some (.state r S)) : ∃ r₀, o = .state r₀ S := by
  cases o with
  | abort => simp [Outcome.lift] at h
  | outOfFuel => simp [Outcome.lift] at h
  | state r₀ S₀ =>
      cases r₀ with
      | unit => simp [Outcome.lift] at h
      | «return» =>
          simp only [Outcome.lift, Option.some.injEq, Outcome.state.injEq] at h
          exact ⟨.«return», by rw [h.2]⟩
      | «break» m =>
          cases m with
          | zero =>
              simp only [Outcome.lift, Option.some.injEq,
                Outcome.state.injEq] at h
              exact ⟨.break 0, by rw [h.2]⟩
          | succ m =>
              simp only [Outcome.lift, Option.some.injEq,
                Outcome.state.injEq] at h
              exact ⟨.break (m + 1), by rw [h.2]⟩
      | «continue» m =>
          cases m with
          | zero => simp [Outcome.lift] at h
          | succ m =>
              simp only [Outcome.lift, Option.some.injEq,
                Outcome.state.injEq] at h
              exact ⟨.continue (m + 1), by rw [h.2]⟩

end BorrowCheck.PL

end
