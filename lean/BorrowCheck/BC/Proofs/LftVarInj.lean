module

public import BorrowCheck.BC.Proofs.LftVar

/-!
# Equations between coerced optional free lifetimes

Simp lemmas turning an equation between a coerced optional free lifetime and a
free lifetime, or the empty lifetime, into an equation between optional free
lifetimes (used by `subst_free`).
-/

@[expose] public section

namespace BorrowCheck.BC

@[simp] theorem LftVar.monadLift_eq_some_free {a : Option Lifetime} {b : Lifetime} :
    (a >>= fun α => pure (LftVar.free α)) = some (LftVar.free b) ↔ a = some b := by
  cases a with
  | none => simp
  | some α => simp

@[simp] theorem LftVar.some_free_eq_monadLift {a : Option Lifetime} {b : Lifetime} :
    some (LftVar.free b) = (a >>= fun α => pure (LftVar.free α)) ↔ some b = a := by
  cases a with
  | none => simp
  | some α => simp

@[simp] theorem LftVar.monadLift_eq_none {a : Option Lifetime} :
    (a >>= fun α => pure (LftVar.free α)) = none ↔ a = none := by
  cases a with
  | none => simp
  | some α => simp

@[simp] theorem LftVar.none_eq_monadLift {a : Option Lifetime} :
    none = (a >>= fun α => pure (LftVar.free α)) ↔ none = a := by
  cases a with
  | none => simp
  | some α => simp

end BorrowCheck.BC

end
