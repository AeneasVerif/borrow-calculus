module

public import BorrowCheck.BC.Lifetime

/-!
# Lifetimes of types: free and bound lifetimes

Basic facts about `LftVar` and the coercion `Option Lifetime → Option LftVar`.

The coercion `Option Lifetime → Option LftVar` elaborates through Lean's monad
lift, as `x >>= fun a => pure (LftVar.free a)`, which `simp` normalizes to
`x.bind fun a => some (LftVar.free a)`. Both are rewritten to `LftVar.ofOpt x`
(displayed `↑x`), the simp normal form used by the proofs.
-/

@[expose] public section

namespace BorrowCheck.BC

@[simp] theorem LftVar.ofOpt_none : LftVar.ofOpt none = none := rfl

@[simp] theorem LftVar.ofOpt_some (α : Lifetime) :
    LftVar.ofOpt (some α) = some (.free α) := rfl

@[simp] theorem LftVar.bind_free_eq_ofOpt (a : Option Lifetime) :
    (a.bind fun α => some (LftVar.free α)) = LftVar.ofOpt a := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftVar.monadLift_eq_ofOpt (a : Option Lifetime) :
    (a >>= fun α => pure (LftVar.free α)) = LftVar.ofOpt a := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftVar.ofOpt_inj {a b : Option Lifetime} :
    LftVar.ofOpt a = LftVar.ofOpt b ↔ a = b := by
  constructor
  · intro h
    cases a with
    | none => cases b with
      | none => rfl
      | some β => cases h
    | some α => cases b with
      | none => cases h
      | some β => cases h; rfl
  · intro h
    rw [h]

@[simp] theorem LftVar.ofOpt_eq_none {a : Option Lifetime} :
    LftVar.ofOpt a = none ↔ a = none := by
  cases a with
  | none => simp
  | some α => simp

@[simp] theorem LftVar.ofOpt_eq_some_free {a : Option Lifetime} {α : Lifetime} :
    LftVar.ofOpt a = some (.free α) ↔ a = some α := by
  cases a with
  | none => simp
  | some β => simp

@[simp] theorem LftVar.ofOpt_ne_some_bound {a : Option Lifetime} {b : BoundLft} :
    LftVar.ofOpt a ≠ some (.bound b) := by
  cases a with
  | none => simp
  | some β => simp

@[simp] theorem LftVar.free_inj {α β : Lifetime} :
    LftVar.free α = LftVar.free β ↔ α = β :=
  ⟨LftVar.free.inj, congrArg _⟩

@[simp] theorem LftVar.toFree?_ofOpt (a : Option Lifetime) :
    LftVar.toFree? (LftVar.ofOpt a) = a := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftVar.freeLifetimes_ofOpt (a : Option Lifetime) :
    LftVar.freeLifetimes (LftVar.ofOpt a) = a.toList.toFinset := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftVar.freeLifetimes_none :
    LftVar.freeLifetimes none = ∅ := rfl

@[simp] theorem LftVar.freeLifetimes_free (α : Lifetime) :
    LftVar.freeLifetimes (some (.free α)) = {α} := rfl

@[simp] theorem LftVar.freeLifetimes_bound (b : BoundLft) :
    LftVar.freeLifetimes (some (.bound b)) = ∅ := rfl

@[simp] theorem LftVar.mem_freeLifetimes {a : Option LftVar} {α : Lifetime} :
    α ∈ LftVar.freeLifetimes a ↔ a = some (.free α) := by
  rcases a with _ | ⟨β⟩ | b
  · simp
  · simp [eq_comm]
  · simp

end BorrowCheck.BC

end
