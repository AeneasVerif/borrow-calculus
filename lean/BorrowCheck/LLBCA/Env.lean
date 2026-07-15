/-
  LLBC^α grammar definitions
-/
import BorrowCheck.LLBC.Env

namespace BorrowCheck.LLBCA

abbrev Lifetime := BC.Lifetime
abbrev LoanId := LLBC.LoanId
abbrev Binder := BC.Binder

abbrev Literal := BC.Literal.Val

/-- LLBC^α values -/
inductive Value where
  | lit : Literal → Value
  | pair : Value → Value → Value
  | mutLoan : LoanId → Lifetime → BC.Value → Value
  | mutBorrow : LoanId → Lifetime → BC.Value → Value → Value
  | shrLoan : LoanId → Lifetime → Value → BC.Value → Value
  | shrBorrow : LoanId → Lifetime → BC.Value → BC.Value → Value
  | box : Value → Value
  | bot : BC.Value → Value
  deriving Inhabited

abbrev TypedBinder := LLBC.TypedBinder

/-- An LLBC^α environment: a list of (typed binder, value) pairs.
    Reuses the LLBC typed binder (binder + BC type). -/
structure Env where
  bindings : List (TypedBinder × Value)
  deriving Inhabited

def Env.lookup (env : Env) (i : Nat) : Option Value :=
  (env.bindings[i]?).map Prod.snd

def Env.lookupVar (env : Env) (x : String) : Option Value :=
  (env.bindings.find? (fun (b, _) =>
    match (b : TypedBinder).binder with
    | .named y => x = y
    | .anon => false)).map Prod.snd

def Env.findVarPos (env : Env) (x : String) : Option Nat :=
  env.bindings.findIdx? (fun (b, _) => b.binder == .named x)

def Env.update (env : Env) (i : Nat) (τ : Value) : Env :=
  match env.bindings[i]? with
  | some (b, _) => { bindings := env.bindings.set i (b, τ) }
  | none => env

end BorrowCheck.LLBCA
