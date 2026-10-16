/-
  BorrowCheck.BC.Termination — termination measure for the predicates that open
  function-pointer binders

  Several predicates of the reference (`doc/BC/04-lifetimes.typ`,
  `doc/BC/09-callable.typ`, `doc/BC/12-well-formed.typ`,
  `doc/BC/17-strong-reorg.typ`, `doc/Proofs/llbca.typ`) recurse on
  `open(β⃗, τ)` when they go inside a function pointer, which is not a structural
  subterm. They are defined by well-founded recursion on `Value.size`, a size
  which ignores the contents of the lifetimes (every lifetime slot counts for
  one), so that opening a binder preserves it.

  This module is the only definition-support module allowed to contain
  theorems: the termination proofs of the definitions need them.
-/
module

public import BorrowCheck.BC.Env

@[expose] public section

namespace BorrowCheck.BC

mutual
/-- The size of a type, ignoring the contents of its lifetimes. -/
def Value.size : Value → Nat
  | .lit _ => 1
  | .var _ => 1
  | .tuple τs => 1 + Values.size τs
  | .mutBorrow _ τ_p τ_c => 2 + τ_p.size + τ_c.size
  | .shrBorrow _ τ => 2 + τ.size
  | .mutLoan _ τ => 2 + τ.size
  | .shrLoan _ τ => 2 + τ.size
  | .resBorrow _ τ_p _ τ_f => 3 + τ_p.size + τ_f.size
  | .resLoan _ τ_p τ_c _ τ_f => 3 + τ_p.size + τ_c.size + τ_f.size
  | .box τ => 1 + τ.size
  | .adt _ _ τs => 1 + Values.size τs
  | .cons _ _ τs υs => 1 + Values.size τs + Values.size υs
  | .bot τ => 1 + τ.size
  | .fnPtr _ _ τs τ => 1 + Values.size τs + τ.size
  | .symbolic _ _ => 1
  | .ifThenElse _ τ₀ τ₁ => 1 + τ₀.size + τ₁.size

/-- The size of a list of types (every cell counts for one, so that the size of
    a list is larger than the size of each of its elements). -/
def Values.size : List Value → Nat
  | [] => 0
  | τ :: τs => 1 + τ.size + Values.size τs
end

mutual
theorem Value.size_openLft (k : Nat) (βs : List (Option Lifetime)) :
    ∀ τ : Value, (τ.openLft k βs).size = τ.size
  | .lit _ => by simp [Value.openLft, Value.size]
  | .var _ => by simp [Value.openLft, Value.size]
  | .tuple τs => by
      simp only [Value.openLft, Value.size, Values.size_map_openLft k βs τs]
  | .mutBorrow _ τ_p τ_c => by
      simp only [Value.openLft, Value.size, Value.size_openLft k βs τ_p,
        Value.size_openLft k βs τ_c]
  | .shrBorrow _ τ => by simp only [Value.openLft, Value.size, Value.size_openLft k βs τ]
  | .mutLoan _ τ => by simp only [Value.openLft, Value.size, Value.size_openLft k βs τ]
  | .shrLoan _ τ => by simp only [Value.openLft, Value.size, Value.size_openLft k βs τ]
  | .resBorrow _ τ_p _ τ_f => by
      simp only [Value.openLft, Value.size, Value.size_openLft k βs τ_p,
        Value.size_openLft k βs τ_f]
  | .resLoan _ τ_p τ_c _ τ_f => by
      simp only [Value.openLft, Value.size, Value.size_openLft k βs τ_p,
        Value.size_openLft k βs τ_c, Value.size_openLft k βs τ_f]
  | .box τ => by simp only [Value.openLft, Value.size, Value.size_openLft k βs τ]
  | .adt _ _ τs => by
      simp only [Value.openLft, Value.size, Values.size_map_openLft k βs τs]
  | .cons _ _ τs υs => by
      simp only [Value.openLft, Value.size, Values.size_map_openLft k βs τs,
        Values.size_map_openLft k βs υs]
  | .bot τ => by simp only [Value.openLft, Value.size, Value.size_openLft k βs τ]
  | .fnPtr _ _ τs τ => by
      simp only [Value.openLft, Value.size, Values.size_map_openLft (k + 1) βs τs,
        Value.size_openLft (k + 1) βs τ]
  | .symbolic _ _ => by simp [Value.openLft, Value.size]
  | .ifThenElse _ τ₀ τ₁ => by
      simp only [Value.openLft, Value.size, Value.size_openLft k βs τ₀,
        Value.size_openLft k βs τ₁]

theorem Values.size_map_openLft (k : Nat) (βs : List (Option Lifetime)) :
    ∀ τs : List Value, Values.size (τs.map (Value.openLft k βs)) = Values.size τs
  | [] => by simp [Values.size]
  | τ :: τs => by
      simp only [List.map_cons, Values.size, Value.size_openLft k βs τ,
        Values.size_map_openLft k βs τs]
end

/-- Opening a binder preserves the size. -/
@[simp]
theorem Value.size_openBody (βs : List (Option Lifetime)) (τ : Value) :
    (τ.openBody βs).size = τ.size :=
  Value.size_openLft 0 βs τ

/-- Opening a binder preserves the size of a list of types. -/
@[simp]
theorem Values.size_map_openBody (βs : List (Option Lifetime)) (τs : List Value) :
    Values.size (τs.map (·.openBody βs)) = Values.size τs :=
  Values.size_map_openLft 0 βs τs

/-- An element of a list is smaller than the list. -/
theorem Values.size_lt_of_mem {τ : Value} :
    ∀ {τs : List Value}, τ ∈ τs → τ.size < Values.size τs
  | [], h => by simp at h
  | τ' :: τs, h => by
      simp only [Values.size]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := Values.size_lt_of_mem h
        omega

/-- An element of a list is smaller than the list. -/
theorem Values.size_getElem_lt {τs : List Value} {i : Nat} (hi : i < τs.length) :
    τs[i].size < Values.size τs :=
  Values.size_lt_of_mem (List.getElem_mem hi)

/-- `decreasing_by` tactic for the definitions by well-founded recursion on
    `Value.size` / `Values.size`. -/
macro "value_size_decreasing" : tactic =>
  `(tactic| (
    all_goals
      simp only [Value.size, Values.size, Value.size_openBody,
        Values.size_map_openBody] at *
    all_goals
      first
        | omega
        | (have := Values.size_lt_of_mem (by assumption); omega)
        | (have := Values.size_getElem_lt (by assumption); omega)
        | (have := Values.size_lt_of_mem (List.getElem_mem (by assumption)); omega)))

end BorrowCheck.BC

end
