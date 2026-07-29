/-
  BorrowCheck.LLBCA.EvalRvalue — Operand and rvalue evaluation for LLBC^α

  Unlike BC (whose evaluation produces *types*), LLBC^α evaluation produces *values*: the
  environment `Ω` holds LLBC^α values, and operand/rvalue evaluation yields an LLBC^α value.
  Where the hand-written reference relates a promise *type* `τ_p` (or a target type `τ_c`) to
  an evaluated *value* `v` — e.g. `compat(τ_p, τ_c)` or `Γ ⊢ v ≤ˢ τ_c` — we mechanize it by
  converting the value with `ToBC` and using the corresponding BC relation on the resulting
  type.

  Out of scope (see `Env.lean`): `Cons` operands, reserved borrows/loans.
-/
import BorrowCheck.LLBCA.Path
import BorrowCheck.LLBCA.ToBC
import BorrowCheck.LLBCA.Compatibility
import BorrowCheck.LLBCA.Typing
import BorrowCheck.LLBCA.Subtyping
import BorrowCheck.LLBCA.SharedSubtyping
import BorrowCheck.BC.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftGe PathElem Operand Rvalue BinOp UnOp)

/-! ### Loan freshness

A loan identifier is *fresh* for an environment when it does not occur anywhere in it. -/

/-- `ℓ` is fresh for `Ω`: it occurs in no binding of `Ω`. -/
def Env.FreshLoan (Ω : Env) (ℓ : LoanId) : Prop :=
  ℓ ∉ Ω.loans

/-! ### Structural value predicates

`moveable` and `assignable` inspect the shape of a value (a value is moveable/assignable when
all of its loans sit behind the appropriate indirection). They mirror BC's `Value.isMoveable`
/ `Value.isAssignable`, but on LLBC^α values. -/

/-- Is this value moveable? (All loans behind a borrow *or* a box.) -/
@[simp]
def Value.isMoveable : Value → Bool
  | .lit _ => true
  | .pair v₁ v₂ => v₁.isMoveable && v₂.isMoveable
  | .mutBorrow .. => true
  | .shrBorrow .. => true
  | .box _ => true
  | .mutLoan .. => false
  | .virtualMutLoan .. => false
  | .shrLoan .. => false
  | .bot .. => true

/-- Is this value assignable? (All loans behind a borrow; a box is not enough.) -/
@[simp]
def Value.isAssignable : Value → Bool
  | .lit _ => true
  | .pair v₁ v₂ => v₁.isAssignable && v₂.isAssignable
  | .mutBorrow .. => true
  | .shrBorrow .. => true
  | .box v => v.isAssignable
  | .mutLoan .. => false
  | .virtualMutLoan .. => false
  | .shrLoan .. => false
  | .bot .. => true

/-! ### Copyable and copy

`Copyable` / `Copy` mirror BC's, but on LLBC^α values. Copying a shared loan copies its inner
value. -/

inductive Copyable : Value → Prop where
  /-- Copyable-Literal -/
  | lit : ∀ {v : Value} {lv : Literal}, v = .lit lv → Copyable v
  /-- Copyable-SharedBorrow -/
  | shrBorrow : ∀ {v : Value} {ℓ : LoanId} {p : Projs} {α : Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ p α τ → Copyable v
  /-- Copyable-Tuple -/
  | pair : ∀ {v v₁ v₂ : Value}, v = .pair v₁ v₂ → Copyable v₁ → Copyable v₂ → Copyable v
  /-- Copyable-SharedLoan -/
  | shrLoan : ∀ {v v_inner : Value} {ℓ : LoanId} {α : Lifetime},
      v = .shrLoan ℓ α v_inner → Copyable v_inner → Copyable v

inductive Copy : LftCtx → Env → Value → Value → Prop where
  /-- Copy-Literal -/
  | lit : ∀ {Γ : LftCtx} {Ω : Env} {v v' : Value} {lv : Literal},
      v = .lit lv → v' = .lit lv → Copy Γ Ω v v'
  /-- Copy-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {Ω : Env} {v v' v_l v_a : Value}
      {ℓ : LoanId} {P : Projs} {α α' β : Lifetime} {τ_b τ' : BC.Value}
      {π π' : BC.Path},
      v = .shrBorrow ℓ P α τ_b →
      v' = .shrBorrow ℓ P β τ' →
      EnvRead Ω π (.shrLoan ℓ α' v_l) →
      PlaceEval Γ Ω π v_l P .immut v_a π' →
      SharedSubtypeVT Γ Ω v_a τ' →
      LftGe Γ α' β →
      Copy Γ Ω v v'
  /-- Copy-Tuple -/
  | pair : ∀ {Γ : LftCtx} {Ω : Env} {v v' v₁ v₂ v₁' v₂' : Value},
      v = .pair v₁ v₂ → v' = .pair v₁' v₂' →
      Copy Γ Ω v₁ v₁' → Copy Γ Ω v₂ v₂' → Copy Γ Ω v v'
  /-- Copy-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {Ω : Env} {v v' v_inner : Value}
      {ℓ : LoanId} {α : Lifetime},
      v = .shrLoan ℓ α v_inner → Copy Γ Ω v_inner v' → Copy Γ Ω v v'
  | virtualMutLoanSkip : ∀ {Γ : LftCtx} {Ω : Env} {v v' v_inner : Value}
      {α_s α : Lifetime} {τ_s τ_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      Copy Γ Ω v_inner v' → Copy Γ Ω v v'
  | botSkip : ∀ {Γ : LftCtx} {Ω : Env} {v v' v_inner : Value}
      {τ : BC.Value},
      v = .bot (some v_inner) τ → Copy Γ Ω v_inner v' → Copy Γ Ω v v'

/-! ### Operand evaluation

`Γ, Ω ⊢ op ⇓ (v, Ω')`. -/

inductive EvalOp : LftCtx → Env → Operand → Value → Env → Prop where
  /-- Op-Move -/
  | move : ∀ {Γ Ω op v Ω' p π τ_v τ_bot},
      op = .move p →
      Place Γ Ω p .mut v π →
      v.isMoveable = true →
      ToBC v τ_v →
      BC.Compat τ_v τ_bot →
      EnvWrite Ω π (.bot none τ_bot) Ω' →
      EvalOp Γ Ω op v Ω'
  /-- Op-Copy (read capability) -/
  | copy : ∀ {Γ Ω op v v' v_c Ω' p π},
      op = .copy p →
      Place Γ Ω p .immut v π →
      Copy Γ Ω v v' →
      Subtype Γ Ω Ω.loanSet v' v_c →
      Ω' = Ω →
      EvalOp Γ Ω op v_c Ω'
  /-- Op-Literal -/
  | lit : ∀ {Γ Ω op v Ω' lv},
      op = .lit lv →
      v = .lit lv →
      Ω' = Ω →
      EvalOp Γ Ω op v Ω'
  /-- Op-Tuple. The intermediate result `v₁` of the first operand is *held* as an anonymous
      binding while the second operand is evaluated (and carried through unchanged), so that the
      environment in which `op₂` runs is well-formed even when `v₁` is a borrow. The held binding
      is popped in the final result. -/
  | pair : ∀ {Γ Ω op v Ω' op₁ op₂ v₁ v₂ Ω₁},
      op = .pair op₁ op₂ →
      v = .pair v₁ v₂ →
      EvalOp Γ Ω op₁ v₁ Ω₁ →
      EvalOp Γ (Env.consAnon v₁ Ω₁) op₂ v₂ (Env.consAnon v₁ Ω') →
      EvalOp Γ Ω op v Ω'

/-! ### Rvalue evaluation

`Γ, Ω ⊢ rv ⇓ (v, Ω')`. -/

inductive EvalRv : LftCtx → Env → Rvalue → Value → Env → Prop where
  /-- an operand is an rvalue -/
  | op : ∀ {Γ Ω rv v Ω' o},
      rv = .op o →
      EvalOp Γ Ω o v Ω' →
      EvalRv Γ Ω rv v Ω'
  /-- Rv-MutableBorrow. The accessed value `v_c` becomes the current value of the new mutable
      borrow; the promise type `τ_p` must be compatible with `v_c`'s type. -/
  | mutBorrow : ∀ {Γ Ω rv v Ω' p v_c τ_p τ_c π α β ℓ},
      rv = .mutBorrow p →
      Place Γ Ω p .mut v_c π →
      ToBC v_c τ_c →
      BC.Compat τ_p τ_c →
      BC.Value.AllLive Γ τ_p →
      LftLive Γ β →
      LftGe Γ α β →
      Ω.FreshLoan ℓ →
      EnvWrite Ω π (.mutLoan ℓ α α τ_p τ_p) Ω' →
      v = .mutBorrow ℓ β τ_p v_c →
      EvalRv Γ Ω rv v Ω'
  /-- Rv-SharedBorrow-Fresh. The accessed value is explicitly retargeted to the value stored in
      the new shared loan; the loan-id set records all identifiers already used by `Ω`. -/
  | shrBorrowFresh : ∀ {Γ Ω rv v Ω' p v_a v_l τ_c π α β ℓ},
      rv = .shrBorrow p →
      Place Γ Ω p .noShrDeref v_a π →
      LftLive Γ β →
      LftGe Γ α β →
      Subtype Γ Ω Ω.loanSet v_a v_l →
      SharedSubtypeVT Γ Ω v_l τ_c →
      Value.AllLive Γ v_l →
      BC.Value.AllLive Γ τ_c →
      Ω.FreshLoan ℓ →
      ℓ ∉ v_l.loanSet →
      EnvWrite Ω π (.shrLoan ℓ α v_l) Ω' →
      v = .shrBorrow ℓ [] β τ_c →
      EvalRv Γ Ω rv v Ω'
  /-- Rv-SharedBorrow-Borrow: extend an existing shared borrow by projections `P`. -/
  | shrBorrowBorrow : ∀ {Γ Ω rv v p v_l v_a τ_b τ_c π_b π_l π α α' β ℓ P_b P},
      rv = .shrBorrow (p ++ P) →
      Place Γ Ω p .immut (.shrBorrow ℓ P_b α τ_b) π_b →
      EnvRead Ω π_l (.shrLoan ℓ α' v_l) →
      LftLive Γ β →
      LftGe Γ α' β →
      PlaceEval Γ Ω π_l v_l (P_b ++ P) (.deref β) v_a π →
      SharedSubtypeVT Γ Ω v_a τ_c →
      BC.Value.AllLive Γ τ_c →
      v = .shrBorrow ℓ (P_b ++ P) β τ_c →
      EvalRv Γ Ω rv v Ω
  /-- Rv-SharedBorrow-Loan: borrow a projection from an existing shared loan. -/
  | shrBorrowLoan : ∀ {Γ Ω rv v p v_l v_a τ_c π π' α β ℓ P},
      rv = .shrBorrow (p ++ P) →
      Place Γ Ω p .immut (.shrLoan ℓ α v_l) π →
      LftLive Γ β →
      LftGe Γ α β →
      PlaceEval Γ Ω (π ++ [PathElem.loan]) v_l P (.deref β) v_a π' →
      SharedSubtypeVT Γ Ω v_a τ_c →
      BC.Value.AllLive Γ τ_c →
      v = .shrBorrow ℓ P β τ_c →
      EvalRv Γ Ω rv v Ω
  /-- Rv-BoolNeg (computes the negated boolean value via `bool_neg`) -/
  | boolNeg : ∀ {Γ Ω rv v Ω' o b},
      rv = .unOp .neg o →
      EvalOp Γ Ω o (.lit (.bool b)) Ω' →
      v = .lit (.bool (!b)) →
      EvalRv Γ Ω rv v Ω'
  /-- Rv-U32Add (computes the sum via `u32_add`; `UInt32` addition wraps, as in Rust) -/
  | u32Add : ∀ {Γ Ω rv v Ω' o₁ o₂ Ω₁ n m},
      rv = .binOp .add o₁ o₂ →
      EvalOp Γ Ω o₁ (.lit (.u32 n)) Ω₁ →
      EvalOp Γ Ω₁ o₂ (.lit (.u32 m)) Ω' →
      v = .lit (.u32 (n + m)) →
      EvalRv Γ Ω rv v Ω'
  /-- Rv-New -/
  | new : ∀ {Γ Ω rv v Ω' o v_inner},
      rv = .new o →
      EvalOp Γ Ω o v_inner Ω' →
      v = .box v_inner →
      EvalRv Γ Ω rv v Ω'

end BorrowCheck.LLBCA
