/-
  BorrowCheck.LLBC.Defs — LLBC grammar definitions

  Simplifications:
  - No shared loans/borrows
  - No ADTs / constructors
  - No reserved borrows
  - No symbolic values
-/
module

public import BorrowCheck.BC.Env

@[expose] public section

namespace BorrowCheck.LLBC

/-- A unique loan identifier. -/
structure LoanId where
  id : Nat
  deriving DecidableEq, Inhabited

/-- Convert a digit character to its Unicode subscript equivalent. -/
def digitToSubscript (c : Char) : Char :=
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
  - `lit lv` — literal value
  - `tuple vs` — (v₀, ..., vₙ)
  - `mutLoan ℓ` — ML ℓ
  - `mutBorrow ℓ v` — MB ℓ v
  - `box v` — Box v
  - `bot` — ⊥
-/
inductive Value where
  | lit : BC.Literal.Val → Value
  | tuple : List Value → Value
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

end
