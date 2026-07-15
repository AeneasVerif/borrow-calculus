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
  | mutBorrow : Lifetime → Value → Value → Value
  | shrBorrow : Lifetime → Value → Value → Value
  | mutLoan : Lifetime → Value → Value
  | shrLoan : Lifetime → Value → Value
  | box : Value → Value
  | bot : Value → Value
  deriving DecidableEq, Inhabited

/-- The BC type corresponding to a literal value. -/
def Literal.Val.toType (lv : Literal.Val) : Value :=
  .lit lv.ty

/-- A variable binder: either a named variable or anonymous. -/
inductive Binder where
  | named : String → Binder
  | anon : Binder
  deriving DecidableEq, Inhabited

/-- A BC environment: a list of (binder, type) pairs. -/
structure Env where
  bindings : List (Binder × Value)
  deriving DecidableEq, Inhabited

def Env.lookup (env : Env) (i : Nat) : Option Value :=
  (env.bindings[i]?).map Prod.snd

def Env.lookupVar (env : Env) (x : String) : Option Value :=
  (env.bindings.find? (fun (b, _) =>
    match (b : Binder) with
    | .named y => x = y
    | .anon => false)).map Prod.snd

def Env.findVarPos (env : Env) (x : String) : Option Nat :=
  env.bindings.findIdx? (fun (b, _) => b == .named x)

def Env.update (env : Env) (i : Nat) (τ : Value) : Env :=
  match env.bindings[i]? with
  | some (b, _) => { bindings := env.bindings.set i (b, τ) }
  | none => env

end BorrowCheck.BC
