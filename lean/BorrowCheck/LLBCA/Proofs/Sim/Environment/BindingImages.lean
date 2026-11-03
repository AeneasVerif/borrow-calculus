module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Refinement

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Fixed physical bindings with equal individual BC images, including
    anonymous and outer-frame bindings. Hidden retained updates satisfy this
    stronger condition even when a nested CML's own image changes. -/
def Env.BindingImages (Ω Ω' : Env) : Prop :=
  ∀ i : Nat, Option.Rel (fun p q : Binder × Value =>
    p.1 = q.1 ∧ q.2.toBC = p.2.toBC) Ω.bindings[i]? Ω'.bindings[i]?

theorem Env.BindingImages.curFrame_map {Ω Ω' : Env}
    (h : Env.BindingImages Ω Ω')
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length) :
    Ω'.curFrame.bindings.map (fun p => (p.1, p.2.toBC)) =
      Ω.curFrame.bindings.map (fun p => (p.1, p.2.toBC)) := by
  refine List.ext_getElem (by simp [hlen]) ?_
  intro i hi' hi
  have hi₀ : i < Ω.curFrame.bindings.length := by simpa using hi
  have hi₁ : i < Ω'.curFrame.bindings.length := by simpa using hi'
  have hp := h i
  rw [← Env.curFrame_bindings_getElem? hi₀,
    ← Env.curFrame_bindings_getElem? hi₁,
    List.getElem?_eq_getElem hi₀, List.getElem?_eq_getElem hi₁] at hp
  cases hp with
  | some hr =>
      simp only [List.getElem_map]
      exact Prod.ext hr.1.symm hr.2

theorem Env.BindingImages.toBC_eq {Ω Ω' : Env}
    (h : Env.BindingImages Ω Ω')
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length) :
    Ω'.toBC = Ω.toBC := by
  let f := fun p : Binder × BC.Value =>
    match p.1 with
    | .named x => some (x, p.2)
    | .anon => none
  have hmap (xs : List (Binder × Value)) :
      (xs.map (fun p => (p.1, p.2.toBC))).filterMap f = bindingsToBC xs := by
    rw [List.filterMap_map]
    unfold bindingsToBC
    congr 1
  have heq := congrArg (List.filterMap f) (h.curFrame_map hlen)
  rw [hmap, hmap] at heq
  exact congrArg BC.Env.mk heq

theorem Env.BindingImages.update
    {Ω : Env} {i : Nat} {b : Binder} {old v : Value}
    (hget : Ω.bindings[i]? = some (b, old)) (hnew : v.toBC = old.toBC) :
    Env.BindingImages Ω (Ω.update i v) := by
  intro j
  rw [Env.bindings_update Ω i v hget]
  by_cases hij : i = j
  · subst j
    have hi := (List.getElem?_eq_some_iff.mp hget).1
    have hs : (Ω.bindings.set i (b, v))[i]? = some (b, v) := by simp [hi]
    rw [hget, hs]
    exact .some ⟨rfl, hnew⟩
  · have hs : (Ω.bindings.set i (b, v))[j]? = Ω.bindings[j]? := by simp [hij]
    rw [hs]
    cases Ω.bindings[j]? with
    | none => exact .none
    | some p => exact .some ⟨rfl, rfl⟩

/-- Equal binding images across a single binding update relate the replaced values. -/
theorem Env.BindingImages.toBC_update {Ω : Env} {i : Nat} {b : Binder} {old new : Value}
    (h : Env.BindingImages Ω (Ω.update i new)) (hget : Ω.bindings[i]? = some (b, old)) :
    new.toBC = old.toBC := by
  have hi := h i
  rw [hget, Env.bindings_update Ω i new hget,
    List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hi
  cases hi with
  | some hr => exact hr.2

end BorrowCheck.LLBCA

end
