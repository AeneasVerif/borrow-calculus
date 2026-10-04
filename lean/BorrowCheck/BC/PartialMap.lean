/-
  BorrowCheck.BC.PartialMap — finite partial maps, used for the arms of
  `switch` and `match`

  See `doc/BC/01-grammar.typ` (§ Statements): the arms of a `switch` (resp.
  `match`) form a finite partial map from literals (resp. constructor indices)
  to blocks, so two arms can never select the same key.
-/
module

public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace BorrowCheck.BC

/-- A finite partial map: a finite domain `dom` and a value for every key of the
    domain. `get` only takes keys of the domain, so the representation has no
    junk values and two maps with the same lookups are equal (`PartialMap.ext`).

    This is a structure rather than `Finmap`/`AList` because it is nested in the
    `Statement` inductive: the kernel rejects nesting through containers carrying
    a proof about the nested values (such as `AList`'s `NodupKeys`). -/
structure PartialMap (K : Type) (V : Type) where
  dom : Finset K
  get : (k : K) → k ∈ dom → V

namespace PartialMap

variable {K V : Type}

/-- `k ∈ m`: `k` is in the domain of `m`. -/
instance : Membership K (PartialMap K V) where
  mem m k := k ∈ m.dom

instance {m : PartialMap K V} {k : K} [Decidable (k ∈ m.dom)] : Decidable (k ∈ m) :=
  inferInstanceAs (Decidable (k ∈ m.dom))

variable [DecidableEq K]

/-- `m[k]?`: the value of `k`, if `k` is in the domain. -/
def lookup (m : PartialMap K V) (k : K) : Option V :=
  if h : k ∈ m.dom then some (m.get k h) else none

instance : GetElem? (PartialMap K V) K V (fun m k => k ∈ m) where
  getElem m k h := m.get k h
  getElem? m k := m.lookup k

/-- The partial map of an association list; the first entry of a key wins.
    Used to write programs (tests, examples). -/
def ofList (l : List (K × V)) : PartialMap K V where
  dom := (l.map Prod.fst).toFinset
  get k h := (l.lookup k).get (by
    induction l with
    | nil => simp at h
    | cons e l ih =>
        obtain ⟨k', v'⟩ := e
        by_cases hk : k = k'
        · simp [List.lookup, hk]
        · have hk' : (k == k') = false := by simpa using hk
          simp only [List.lookup, hk']
          exact ih (by simpa [hk] using h))

end PartialMap

end BorrowCheck.BC

end
