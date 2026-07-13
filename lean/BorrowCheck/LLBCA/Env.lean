/-
  BorrowCheck.LLBCA.Defs — LLBC^α grammar definitions

  LLBC^α is LLBC with type annotations (lifetimes + BC types).

  Simplifications:
  - Pairs instead of tuples
  - No ADTs / constructors
  - No reserved borrows
  - No symbolic values
-/
import BorrowCheck.LLBC.Env

namespace BorrowCheck.LLBCA

abbrev Lifetime := BC.Lifetime
abbrev LoanId := LLBC.LoanId
abbrev Binder := BC.Binder

/-- LLBC^α values (annotated with lifetimes and BC types).

  Simplified grammar:
  - `bool b` — boolean value
  - `u32 n` — u32 value
  - `i32 n` — i32 value
  - `pair v₁ v₂` — (v₁, v₂)
  - `mutLoan ℓ α τ` — ML ℓ α τ
  - `mutBorrow ℓ α τ_promise v_cur` — MB ℓ α (τ_promise | v_cur)
  - `shrLoan ℓ α v τ` — SL ℓ α v τ
  - `shrBorrow ℓ α v_promise v_cur` — SB ℓ α (v_promise | v_cur)
  - `box v` — Box v
  - `bot τ` — ⊥(τ)
-/
inductive Value where
  | bool : Bool → Value
  | u32 : UInt32 → Value
  | i32 : Int32 → Value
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
