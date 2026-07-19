/-
  LLBC^α grammar definitions
-/
import BorrowCheck.LLBC.Env
import BorrowCheck.BC.Rvalue

namespace BorrowCheck.LLBCA

abbrev Lifetime := BC.Lifetime
abbrev LoanId := LLBC.LoanId
abbrev Binder := BC.Binder

abbrev Literal := BC.Literal.Val

/-- Place projections (reused from BC): `deref`, `.1`, `.2`. LLBC^α operands, rvalues, and
    statements share BC's surface syntax; only the *values* differ. -/
abbrev Projs := BC.Projs

/-- LLBC^α values.

    This mechanization covers the **BC-supported subset**. The following LLBC^α value forms
    from the hand-written reference (`doc/Proofs/llbca.typ`) are **out of scope** because the
    Borrow Calculus target (`BC.Value`, which LLBC^α converts to via `ToBC`) cannot represent
    them: reserved loans `RL(ℓ,v)`, reserved borrows `RB(ℓ)`, constructors `Cons(v⃗)`, and
    symbolic values. They are intentionally omitted. -/
inductive Value where
  | lit : Literal → Value
  | pair : Value → Value → Value
  /-- Mutable loan `ML ℓ α τ`: carries only a *type* annotation `τ` (not a value); it cannot
      be projected into. -/
  | mutLoan : LoanId → Lifetime → BC.Value → Value
  /-- Mutable borrow `MB ℓ α (τ_p | v_cur)`: promise *type* `τ_p` and current *value* `v_cur`. -/
  | mutBorrow : LoanId → Lifetime → BC.Value → Value → Value
  /-- Shared loan `SL ℓ α v`: carries the shared *value* `v` (its BC type is recovered by
      recursing through `ToBC`). -/
  | shrLoan : LoanId → Lifetime → Value → Value
  /-- Shared borrow `SB ℓ p α τ`: points to the shared loan identified by `ℓ`; `p` is the list
      of projections from that loan reaching the borrowed sub-value; `α` is the lifetime and
      `τ` the (single) type. -/
  | shrBorrow : LoanId → Projs → Lifetime → BC.Value → Value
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

/-- Prepend an anonymous binding `_ : τ ↦ v` to the front of the environment. Used by the
    assignment rule, which moves the value being overwritten to a fresh anonymous binding. -/
def Env.pushAnon (env : Env) (τ : BC.Value) (v : Value) : Env :=
  ⟨(⟨.anon, τ⟩, v) :: env.bindings⟩

end BorrowCheck.LLBCA
