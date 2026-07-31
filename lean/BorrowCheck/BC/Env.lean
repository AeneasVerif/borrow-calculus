import Mathlib.Data.Finset.Basic
import BorrowCheck.BC.Lifetime

namespace BorrowCheck.BC

/-- Literal.Ty types -/
inductive Literal.Ty where
  | bool : Literal.Ty
  | u32 : Literal.Ty
  | i32 : Literal.Ty
  deriving DecidableEq, Inhabited

/-- A concrete literal value. -/
inductive Literal.Val where
  | bool : Bool → Literal.Val
  | u32 : UInt32 → Literal.Val
  | i32 : Int32 → Literal.Val
  deriving DecidableEq, Inhabited

/-- The type corresponding to a concrete literal value. -/
def Literal.Val.ty : Literal.Val → Literal.Ty
  | .bool _ => .bool
  | .u32 _ => .u32
  | .i32 _ => .i32

/-- BC values/types -/
inductive Value where
  | lit : Literal.Ty → Value
  | pair : Value → Value → Value
  | mutBorrow : Option Lifetime → Value → Value → Value
  | shrBorrow : Option Lifetime → Value → Value
  | mutLoan : Option Lifetime → Value → Value
  | shrLoan : Option Lifetime → Value → Value
  | box : Value → Value
  | bot : Value → Value
  deriving DecidableEq, Inhabited

/-- The BC type corresponding to a literal value. -/
def Literal.Val.toType (lv : Literal.Val) : Value :=
  .lit lv.ty

/-- Lifetimes occurring in a BC type. Bottom annotations are intentionally ignored. -/
def Value.lifetimes : Value → Finset Lifetime
  | .lit _ => ∅
  | .pair τ₁ τ₂ => τ₁.lifetimes ∪ τ₂.lifetimes
  | .mutBorrow α τ_p τ_c =>
      α.toList.toFinset ∪ τ_p.lifetimes ∪ τ_c.lifetimes
  | .shrBorrow α τ => α.toList.toFinset ∪ τ.lifetimes
  | .mutLoan α τ => α.toList.toFinset ∪ τ.lifetimes
  | .shrLoan α τ => α.toList.toFinset ∪ τ.lifetimes
  | .box τ => τ.lifetimes
  | .bot _ => ∅

/-- A variable binder for the pointer languages (LLBC / LLBCA): either a named variable
    or an anonymous temporary. The Borrow Calculus itself only uses named bindings — its
    environments map variable names (`String`) directly — so `BC.Env` does not use this
    type. It is kept here as the shared binder definition aliased by `LLBC` and `LLBCA`. -/
inductive Binder where
  | named : String → Binder
  | anon : Binder
  deriving DecidableEq, Inhabited

/-- A BC environment: a list of (variable name, type) pairs. BC bindings are always named;
    there are no anonymous bindings in the Borrow Calculus. -/
structure Env where
  bindings : List (String × Value)
  deriving DecidableEq, Inhabited

def Env.lookup (env : Env) (i : Nat) : Option Value :=
  (env.bindings[i]?).map Prod.snd

def Env.lookupVar (env : Env) (x : String) : Option Value :=
  (env.bindings.find? (fun (y, _) => x = y)).map Prod.snd

def Env.findVarPos (env : Env) (x : String) : Option Nat :=
  env.bindings.findIdx? (fun (y, _) => y == x)

def Env.update (env : Env) (i : Nat) (τ : Value) : Env :=
  match env.bindings[i]? with
  | some (b, _) => { bindings := env.bindings.set i (b, τ) }
  | none => env

end BorrowCheck.BC
