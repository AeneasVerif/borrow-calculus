module

public import BorrowCheck.BC.Env
public import BorrowCheck.BC.Proofs.LftVar

/-!
# Bound lifetimes: local closure, opening and shifting

Infrastructure for the higher-ranked function pointers of
`doc/BC/04-lifetimes.typ`, § Bound lifetimes and function-pointer binders.
-/

@[expose] public section

namespace BorrowCheck.BC

/-! ### Local closure -/

@[simp] theorem LftVar.LC_none (A : List Nat) : LftVar.LC A none := trivial

@[simp] theorem LftVar.LC_free (A : List Nat) (α : Lifetime) :
    LftVar.LC A (some (.free α)) := trivial

@[simp] theorem LftVar.LC_ofOpt (A : List Nat) (a : Option Lifetime) :
    LftVar.LC A (LftVar.ofOpt a) := by
  cases a with
  | none => trivial
  | some α => trivial

@[simp] theorem LftVar.LC_bound_iff (A : List Nat) (b : BoundLft) :
    LftVar.LC A (some (.bound b)) ↔ ∃ m, A[b.dbId]? = some m ∧ b.varId < m := by
  obtain ⟨d, i⟩ := b
  simp only [LftVar.LC]
  cases A[d]? with
  | none => simp
  | some m => simp

/-- Under no binder, a locally closed lifetime is not bound. -/
theorem LftVar.LC_nil_iff {a : Option LftVar} :
    LftVar.LC [] a ↔ ∀ b, a ≠ some (.bound b) := by
  rcases a with _ | ⟨α⟩ | b
  · simp
  · simp
  · simp

theorem LftVar.LC_nil_exists {a : Option LftVar} (h : LftVar.LC [] a) :
    ∃ a' : Option Lifetime, a = LftVar.ofOpt a' := by
  rcases a with _ | ⟨α⟩ | b
  · exact ⟨none, rfl⟩
  · exact ⟨some α, rfl⟩
  · exact (LftVar.LC_nil_iff.mp h b rfl).elim

/-- Under no binder, a locally closed present lifetime is free. -/
theorem LftVar.free_of_LC_nil {a : LftVar} (h : LftVar.LC [] (some a)) :
    ∃ a' : Lifetime, a = .free a' := by
  rcases a with a' | b
  · exact ⟨a', rfl⟩
  · exact (LftVar.LC_nil_iff.mp h b rfl).elim

theorem Values.LC_iff {A : List Nat} {τs : List Value} :
    Values.LC A τs ↔ ∀ τ ∈ τs, Value.LC A τ := by
  induction τs with
  | nil => simp [Values.LC]
  | cons τ τs ih => simp [Values.LC, ih]

/-! ### Fresh lifetimes -/

instance : Infinite Lifetime :=
  Infinite.of_injective Lifetime.mk (fun _ _ h => Lifetime.mk.inj h)

/-- There are arbitrarily many distinct lifetimes outside any finite set: the
    cofinitely quantified premises of `Subtype-FnPtr` always have an instance. -/
theorem Lifetime.exists_fresh_list (L : Finset Lifetime) (n : Nat) :
    ∃ βs : List Lifetime, βs.length = n ∧ βs.Nodup ∧ ∀ β ∈ βs, β ∉ L := by
  induction n generalizing L with
  | zero => exact ⟨[], rfl, List.nodup_nil, by simp⟩
  | succ n ih =>
      obtain ⟨β, hβ⟩ := Infinite.exists_notMem_finset L
      obtain ⟨βs, hlen, hnd, hfresh⟩ := ih (insert β L)
      refine ⟨β :: βs, by simp [hlen], List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro hmem
        exact hfresh β hmem (Finset.mem_insert_self β L)
      · intro γ hγ
        rcases List.mem_cons.mp hγ with rfl | hγ
        · exact hβ
        · exact fun hL => hfresh γ hγ (Finset.mem_insert_of_mem hL)

/-- A cofinitely quantified premise has an instance. -/
theorem Lifetime.exists_of_cofinite {L : Finset Lifetime} {n : Nat}
    {P : List Lifetime → Prop}
    (h : ∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L) → P βs) :
    ∃ βs : List Lifetime, P βs := by
  obtain ⟨βs, hlen, hnd, hfresh⟩ := Lifetime.exists_fresh_list L n
  exact ⟨βs, h βs hlen hnd hfresh⟩

end BorrowCheck.BC

end
