/-
  LLBC^α grammar definitions
-/
import BorrowCheck.LLBC.Env

namespace BorrowCheck.LLBCA

abbrev Lifetime := BC.Lifetime
abbrev LoanId := LLBC.LoanId
abbrev Binder := BC.Binder

/-- LLBC^α values -/
inductive Value where
  | lit : BC.Literal.Val → Value
  | pair : Value → Value → Value
  | mutLoan : LoanId → Lifetime → BC.Value → Value
  | mutBorrow : LoanId → Lifetime → BC.Value → Value → Value
  | shrLoan : LoanId → Lifetime → Value → BC.Value → Value
  | shrBorrow : LoanId → Lifetime → Value → Value → Value
  | box : Value → Value
  | bot : BC.Value → Value
  deriving Inhabited

/-- An LLBC^α environment: a list of (typed binder, value) pairs.
    Reuses the LLBC typed binder (binder + BC type). -/
structure Env where
  bindings : List (LLBC.TypedBinder × Value)
  deriving Inhabited

def Env.lookup (env : Env) (i : Nat) : Option Value :=
  (env.bindings[i]?).map Prod.snd

def Env.update (env : Env) (i : Nat) (v : Value) : Env :=
  match env.bindings[i]? with
  | some (tb, _) => { bindings := env.bindings.set i (tb, v) }
  | none => env

def Env.findIndex (env : Env) (x : String) : Option Nat :=
  env.bindings.findIdx? (fun (tb, _) => tb.binder == .named x)

end BorrowCheck.LLBCA
