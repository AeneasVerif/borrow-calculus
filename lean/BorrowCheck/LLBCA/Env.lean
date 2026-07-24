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
  /-- Mutable loan `ML ℓ α_s α τ_s τ_f`: fixed shared lifetime/type and evolving current
      lifetime/future type. It carries no value and cannot be projected into. -/
  | mutLoan : LoanId → Lifetime → Lifetime → BC.Value → BC.Value → Value
  /-- Mutable borrow `MB ℓ α (τ_p | v_cur)`: promise *type* `τ_p` and current *value* `v_cur`. -/
  | mutBorrow : LoanId → Lifetime → BC.Value → Value → Value
  /-- Virtual mutable loan `VML α_s α v τ_s τ_f`: fixed shared lifetime/type and evolving
      current lifetime/future type, without a concrete loan identifier. -/
  | virtualMutLoan : Lifetime → Lifetime → Value → BC.Value → BC.Value → Value
  /-- Shared loan `SL ℓ α v`: carries the shared *value* `v` (its BC type is recovered by
      recursing through `ToBC`). -/
  | shrLoan : LoanId → Lifetime → Value → Value
  /-- Shared borrow `SB ℓ p α τ`: points to the shared loan identified by `ℓ`; `p` is the list
      of projections from that loan reaching the borrowed sub-value; `α` is the lifetime and
      `τ` the (single) type. -/
  | shrBorrow : LoanId → Projs → Lifetime → BC.Value → Value
  | box : Value → Value
  /-- Bottom `⊥(v?, τ)`: `none` is a real bottom; `some v` is a value viewed at bottom type. -/
  | bot : Option Value → BC.Value → Value
  deriving Inhabited

/-- Loan identifiers occurring in a value, including values hidden by virtual wrappers. -/
def Value.loans : Value → List LoanId
  | .lit _ => []
  | .pair v₁ v₂ => v₁.loans ++ v₂.loans
  | .mutLoan ℓ _ _ _ _ => [ℓ]
  | .mutBorrow ℓ _ _ v_cur => ℓ :: v_cur.loans
  | .virtualMutLoan _ _ v _ _ => v.loans
  | .shrLoan ℓ _ v => ℓ :: v.loans
  | .shrBorrow ℓ _ _ _ => [ℓ]
  | .box v => v.loans
  | .bot none _ => []
  | .bot (some v) _ => v.loans

def Value.loanSet (v : Value) : Finset LoanId :=
  v.loans.toFinset

@[simp] theorem Value.loanSet_pair (v₁ v₂ : Value) :
    (Value.pair v₁ v₂).loanSet = v₁.loanSet ∪ v₂.loanSet := by
  ext ℓ
  simp [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_mutBorrow (ℓ : LoanId) (α : Lifetime)
    (τ : BC.Value) (v : Value) :
    (Value.mutBorrow ℓ α τ v).loanSet = insert ℓ v.loanSet := by
  ext k
  simp [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_shrLoan (ℓ : LoanId) (α : Lifetime) (v : Value) :
    (Value.shrLoan ℓ α v).loanSet = insert ℓ v.loanSet := by
  ext k
  simp [Value.loanSet, Value.loans]

@[simp] theorem Value.loanSet_virtualMutLoan (α_s α : Lifetime) (v : Value)
    (τ_s τ_f : BC.Value) :
    (Value.virtualMutLoan α_s α v τ_s τ_f).loanSet = v.loanSet := by
  rfl

@[simp] theorem Value.loanSet_box (v : Value) :
    (Value.box v).loanSet = v.loanSet := by
  rfl

@[simp] theorem Value.loanSet_bot_some (v : Value) (τ : BC.Value) :
    (Value.bot (some v) τ).loanSet = v.loanSet := by
  rfl

/-- Lifetimes occurring in an LLBC^α value. A bottom's BC annotation is ignored. -/
def Value.lifetimes : Value → Finset Lifetime
  | .lit _ => ∅
  | .pair v₁ v₂ => v₁.lifetimes ∪ v₂.lifetimes
  | .mutLoan _ α_s α τ_s τ_f =>
      {α_s, α} ∪ τ_s.lifetimes ∪ τ_f.lifetimes
  | .mutBorrow _ α τ_p v => {α} ∪ τ_p.lifetimes ∪ v.lifetimes
  | .virtualMutLoan α_s α v τ_s τ_f =>
      {α_s, α} ∪ v.lifetimes ∪ τ_s.lifetimes ∪ τ_f.lifetimes
  | .shrLoan _ α v => {α} ∪ v.lifetimes
  | .shrBorrow _ _ α τ => {α} ∪ τ.lifetimes
  | .box v => v.lifetimes
  | .bot none _ => ∅
  | .bot (some v) _ => v.lifetimes

abbrev TypedBinder := LLBC.TypedBinder

/-- An LLBC^α environment: a list of (typed binder, value) pairs.
    Reuses the LLBC typed binder (binder + BC type). -/
structure Env where
  bindings : List (TypedBinder × Value)
  deriving Inhabited

def Env.loans (Ω : Env) : List LoanId :=
  Ω.bindings.flatMap (fun (_, v) => v.loans)

def Env.loanSet (Ω : Env) : Finset LoanId :=
  Ω.loans.toFinset

def Env.lifetimeSet (Ω : Env) : Finset Lifetime :=
  Ω.bindings.foldl (fun acc (_, v) => acc ∪ v.lifetimes) ∅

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

/-- Prepend an anonymous binding `_ ↦ v` (with a placeholder type annotation) to the front of the
    environment. Used to *hold* intermediate operand results (e.g. tuple components) and by
    `WellFormedVal`. -/
def Env.consAnon (v : Value) (env : Env) : Env :=
  ⟨(⟨.anon, .bot (.lit .bool)⟩, v) :: env.bindings⟩

/-- Prepend a list of anonymous *held* bindings to the front of the environment (the head of the
    list ends up at position `0`). Used to thread the stack of intermediate operand results
    through operand evaluation. -/
def Env.consAnonList : List Value → Env → Env
  | [], env => env
  | v :: vs, env => Env.consAnon v (Env.consAnonList vs env)

@[simp] theorem Env.consAnonList_nil (env : Env) : Env.consAnonList [] env = env := rfl

@[simp] theorem Env.consAnonList_cons (v : Value) (vs : List Value) (env : Env) :
    Env.consAnonList (v :: vs) env = Env.consAnon v (Env.consAnonList vs env) := rfl

end BorrowCheck.LLBCA
