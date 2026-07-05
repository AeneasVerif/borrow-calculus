import BorrowCheck.BC.Lifetime

namespace BorrowCheck.BC

/-- Literal types -/
inductive Literal where
  | bool : Literal
  | u32 : Literal
  | i32 : Literal
  deriving DecidableEq, Inhabited

/-- BC values/types -/
inductive Value where
  | lit : Literal → Value
  | pair : Value → Value → Value
  | mutBorrow : Lifetime → Value → Value → Value
  | shrBorrow : Lifetime → Value → Value → Value
  | mutLoan : Lifetime → Value → Value
  | shrLoan : Lifetime → Value → Value
  | box : Value → Value
  | bot : Value → Value
  deriving DecidableEq, Inhabited

/-- A variable binder: either a named variable or anonymous. -/
inductive Binder where
  | named : String → Binder
  | anon : Binder
  deriving DecidableEq, Inhabited

/-- A BC environment: a list of (binder, type) pairs. -/
structure Env where
  bindings : List (Binder × Value)
  deriving DecidableEq, Inhabited

end BorrowCheck.BC
