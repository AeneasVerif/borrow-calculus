/-
  BorrowCheck.BC.Proofs.PartialMap — lookup lemmas for finite partial maps,
  and mapping over their values
-/
module

public import BorrowCheck.BC.PartialMap

@[expose] public section

namespace BorrowCheck.BC.PartialMap

variable {K V W X : Type}

@[simp]
theorem mem_def {m : PartialMap K V} {k : K} : k ∈ m ↔ k ∈ m.dom := Iff.rfl

section Lookup

variable [DecidableEq K]

theorem getElem?_eq_some_iff {m : PartialMap K V} {k : K} {v : V} :
    m[k]? = some v ↔ ∃ h : k ∈ m.dom, m.get k h = v := by
  show m.lookup k = some v ↔ _
  by_cases h : k ∈ m.dom
  · simp [lookup, h]
  · simp [lookup, h]

theorem mem_dom_iff {m : PartialMap K V} {k : K} :
    k ∈ m.dom ↔ ∃ v, m[k]? = some v := by
  constructor
  · intro h
    exact ⟨m.get k h, getElem?_eq_some_iff.2 ⟨h, rfl⟩⟩
  · rintro ⟨v, hv⟩
    exact (getElem?_eq_some_iff.1 hv).1

theorem mem_of_getElem? {m : PartialMap K V} {k : K} {v : V}
    (h : m[k]? = some v) : k ∈ m :=
  (getElem?_eq_some_iff.1 h).1

/-- Two arms selected by the same key are the same arm. -/
theorem getElem?_inj {m : PartialMap K V} {k : K} {v v' : V}
    (h : m[k]? = some v) (h' : m[k]? = some v') : v = v' := by
  rw [h] at h'
  exact Option.some.inj h'

@[ext]
theorem ext {m m' : PartialMap K V} (h : ∀ k : K, m[k]? = m'[k]?) : m = m' := by
  obtain ⟨d, g⟩ := m
  obtain ⟨d', g'⟩ := m'
  have hd : d = d' := by
    ext k
    exact (mem_dom_iff (m := ⟨d, g⟩)).trans
      ((h k) ▸ (mem_dom_iff (m := ⟨d', g'⟩)).symm)
  subst hd
  congr
  funext k hk
  have hl := h k
  rw [getElem?_eq_some_iff.2 ⟨hk, rfl⟩, getElem?_eq_some_iff.2 ⟨hk, rfl⟩] at hl
  exact Option.some.inj hl

end Lookup

/-- Apply `f` to every value of `m`, keeping the domain. -/
def map (f : V → W) (m : PartialMap K V) : PartialMap K W :=
  ⟨m.dom, fun k h => f (m.get k h)⟩

@[simp]
theorem map_dom (f : V → W) (m : PartialMap K V) : (m.map f).dom = m.dom := rfl

@[simp]
theorem mem_map {f : V → W} {m : PartialMap K V} {k : K} : k ∈ m.map f ↔ k ∈ m := Iff.rfl

theorem map_map (f : V → W) (g : W → X) (m : PartialMap K V) :
    (m.map f).map g = m.map (fun v => g (f v)) := rfl

variable [DecidableEq K]

theorem getElem?_map (f : V → W) (m : PartialMap K V) (k : K) :
    (m.map f)[k]? = m[k]?.map f := by
  show (m.map f).lookup k = (m.lookup k).map f
  unfold lookup
  by_cases h : k ∈ m.dom
  · rw [dite_eq_left (show k ∈ (m.map f).dom from h), dite_eq_left h]
    rfl
  · rw [dite_eq_right (show k ∉ (m.map f).dom from h), dite_eq_right h]
    rfl

theorem getElem?_map_of_getElem? {f : V → W} {m : PartialMap K V} {k : K} {v : V}
    (h : m[k]? = some v) : (m.map f)[k]? = some (f v) := by
  rw [getElem?_map, h]
  rfl

theorem exists_of_getElem?_map {f : V → W} {m : PartialMap K V} {k : K} {w : W}
    (h : (m.map f)[k]? = some w) : ∃ v, m[k]? = some v ∧ f v = w := by
  rw [getElem?_map] at h
  cases hm : m[k]? with
  | none =>
      rw [hm] at h
      cases h
  | some v =>
      rw [hm] at h
      exact ⟨v, rfl, Option.some.inj h⟩

theorem getElem?_ofList (l : List (K × V)) (k : K) : (ofList l)[k]? = l.lookup k := by
  show (ofList l).lookup k = l.lookup k
  unfold lookup
  by_cases h : k ∈ (ofList l).dom
  · rw [dite_eq_left h]
    exact Option.some_get _
  · rw [dite_eq_right h]
    cases hl : l.lookup k with
    | none => rfl
    | some v =>
        exfalso
        apply h
        show k ∈ (l.map Prod.fst).toFinset
        induction l with
        | nil => cases hl
        | cons e l ih =>
            obtain ⟨k', v'⟩ := e
            by_cases hk : k = k'
            · simp [hk]
            · have hk' : (k == k') = false := by simpa using hk
              simp only [List.lookup, hk'] at hl
              have hmem := ih (fun hm => h (by simp_all [ofList])) hl
              simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert,
                List.mem_toFinset] at hmem ⊢
              exact Or.inr (by simpa using hmem)

end BorrowCheck.BC.PartialMap

end
