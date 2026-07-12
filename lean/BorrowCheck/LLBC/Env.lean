/-
  BorrowCheck.LLBC.Defs — LLBC grammar definitions

  Simplifications:
  - No shared loans/borrows
  - Pairs instead of tuples
  - No ADTs / constructors
  - No reserved borrows
  - No symbolic values
-/
import BorrowCheck.BC.Env

namespace BorrowCheck.LLBC

/-- A unique loan identifier. -/
structure LoanId where
  id : Nat
  deriving DecidableEq, Inhabited

/-- Convert a digit character to its Unicode subscript equivalent. -/
private def digitToSubscript (c : Char) : Char :=
  match c with
  | '0' => '₀' | '1' => '₁' | '2' => '₂' | '3' => '₃' | '4' => '₄'
  | '5' => '₅' | '6' => '₆' | '7' => '₇' | '8' => '₈' | '9' => '₉'
  | c => c

/-- Convert a natural number to Unicode subscript digits. -/
def toSubscript (n : Nat) : String :=
  (toString n).map digitToSubscript

instance : Repr LoanId where
  reprPrec l _ := s!"ℓ{toSubscript l.id}"

instance : ToString LoanId where
  toString l := s!"ℓ{toSubscript l.id}"

abbrev Binder := BC.Binder

/-- LLBC values (concrete values, no lifetimes, loan ids instead).

  Simplified grammar:
  - `bool b` — boolean value
  - `u32 n` — u32 value
  - `i32 n` — i32 value
  - `pair v₁ v₂` — (v₁, v₂)
  - `mutLoan ℓ` — ML ℓ
  - `mutBorrow ℓ v` — MB ℓ v
  - `box v` — Box v
  - `bot` — ⊥
-/
inductive Value where
  | bool : Bool → Value
  | u32 : UInt32 → Value
  | i32 : Int32 → Value
  | pair : Value → Value → Value
  | mutLoan : LoanId → Value
  | mutBorrow : LoanId → Value → Value
  | box : Value → Value
  | bot : Value
  deriving Inhabited

/-- An LLBC binder: a binder with a BC type annotation. -/
structure TypedBinder where
  binder : Binder
  ty : BC.Value
  deriving Inhabited

/-- An LLBC environment: a list of (typed binder, value) pairs. -/
structure Env where
  bindings : List (TypedBinder × Value)
  deriving Inhabited

def Env.lookup (env : Env) (i : Nat) : Option Value :=
  (env.bindings[i]?).map Prod.snd

def Env.update (env : Env) (i : Nat) (v : Value) : Env :=
  match env.bindings[i]? with
  | some (tb, _) => { bindings := env.bindings.set i (tb, v) }
  | none => env

def Env.findIndex (env : Env) (x : String) : Option Nat :=
  env.bindings.findIdx? (fun (tb, _) => tb.binder == .named x)

end BorrowCheck.LLBC
