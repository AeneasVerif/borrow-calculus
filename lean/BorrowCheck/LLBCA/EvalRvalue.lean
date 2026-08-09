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
import BorrowCheck.BC.EvalRvalue
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftGe PathElem Operand Rvalue BinOp UnOp)

/-! ### Loan freshness

A loan identifier is *fresh* for an environment when it does not occur anywhere in it. -/

/-- `ℓ` is fresh for `Ω`: it occurs in no binding of `Ω`. -/
@[typst "efresh" [true, true] false]
def Env.FreshLoan (Ω : Env) (ℓ : LoanId) : Prop :=
  ℓ ∉ Ω.loans

/-! ### Structural value predicates

`moveable` and `assignable` inspect the shape of a value (a value is moveable/assignable when
all of its loans sit behind the appropriate indirection). They mirror BC's `Value.isMoveable`
/ `Value.isAssignable`, but on LLBC^α values. -/

mutual
  /-- Is this value moveable? (All loans behind a borrow *or* a box.) -/
  @[simp, typst "vmoveable"]
  def Value.isMoveable : Value → Bool
    | .lit _ => true
    | .tuple vs => valuesMoveable vs
    | .mutBorrow .. => true
    | .deadMutBorrow .. => true
    | .shrBorrow .. => true
    | .deadShrBorrow .. => true
    | .box _ => true
    | .mutLoan .. => false
    | .virtualMutLoan .. => false
    | .fakeMutLoan .. => false
    | .shrLoan .. => false
    | .bot .. => true

  def valuesMoveable : List Value → Bool
    | [] => true
    | v :: vs => v.isMoveable && valuesMoveable vs
end

mutual
  /-- Is this value assignable? (All loans behind a borrow; a box is not enough.) -/
  @[simp, typst "vassignable"]
  def Value.isAssignable : Value → Bool
    | .lit _ => true
    | .tuple vs => valuesAssignable vs
    | .mutBorrow .. => true
    | .deadMutBorrow .. => true
    | .shrBorrow .. => true
    | .deadShrBorrow .. => true
    | .box v => v.isAssignable
    | .mutLoan .. => false
    | .virtualMutLoan .. => false
    | .fakeMutLoan .. => false
    | .shrLoan .. => false
    | .bot .. => true

  def valuesAssignable : List Value → Bool
    | [] => true
    | v :: vs => v.isAssignable && valuesAssignable vs
end

/-! ### Copy -/

@[rules "Copy rules", "Copy", typst "jacopy" [true, true, true]]
inductive Copy : LftCtx → Value → Value → Prop where
  /-- Copy-Literal -/
  | lit : ∀ {Γ : LftCtx} {v v' : Value} {lv : Literal},
      v = .lit lv → v' = .lit lv → Copy Γ v v'
  /-- Copy-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {v v' : Value}
      {ℓ : LoanId} {P : Projs} {α₀ β : Lifetime}
      {α : Option Lifetime} {τ₀ τ τ' : BC.Value},
      v = .shrBorrow ℓ P α₀ τ₀ α τ →
      v' = .shrBorrow ℓ P β τ' (some β) τ' →
      BC.SharedSubtype Γ τ₀ τ' →
      LftGe Γ α₀ β →
      Copy Γ v v'
  /-- Copy-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {v v' : Value} {vs vs' : List Value},
      v = .tuple vs →
      v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length),
        Copy Γ vs[i] vs'[i]) →
      Copy Γ v v'
  /-- Copy-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {v v' v_inner : Value}
      {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan ℓ α v_inner → Copy Γ v_inner v' → Copy Γ v v'
  | virtualMutLoanSkip : ∀ {Γ : LftCtx} {v v' v_inner : Value}
      {α₀ α : Lifetime} {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      Copy Γ v_inner v' → Copy Γ v v'
  | fakeMutLoanSkip : ∀ {Γ : LftCtx} {v v' v_inner : Value}
      {α : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      Copy Γ v_inner v' → Copy Γ v v'
  | deadMutBorrowSkip : ∀ {Γ : LftCtx} {v v' v_inner : Value}
      {α : Option Lifetime} {τ_p τ_c : BC.Value},
      v = .deadMutBorrow α τ_p τ_c (some v_inner) →
      Copy Γ v_inner v' → Copy Γ v v'
  | deadShrBorrowSkip : ∀ {Γ : LftCtx} {v v' v_inner : Value}
      {α : Option Lifetime} {τ : BC.Value},
      v = .deadShrBorrow α τ (some v_inner) →
      Copy Γ v_inner v' → Copy Γ v v'
  | botSkip : ∀ {Γ : LftCtx} {v v' v_inner : Value}
      {τ : BC.Value},
      v = .bot (some v_inner) τ → Copy Γ v_inner v' → Copy Γ v v'

/-! ### Operand evaluation

`Γ, Ω ⊢ op ⇓ (v, Ω')`. -/

@[rules "Operand evaluation rules", "Op", typst "jevalop" [true, true, true, true, true]]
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
      Copy Γ v v' →
      Subtype Γ Ω.loanSet v' v_c →
      Ω' = Ω →
      EvalOp Γ Ω op v_c Ω'
  /-- Op-Literal -/
  | lit : ∀ {Γ Ω op v Ω' lv},
      op = .lit lv →
      v = .lit lv →
      Ω' = Ω →
      EvalOp Γ Ω op v Ω'
  /-- Op-Tuple. Previously evaluated components are held in anonymous
      bindings while later components are evaluated. -/
  | tuple : ∀ {Γ Ω op v Ω'} {ops : List Operand}
      {vs : List Value} {Ωs : List Env},
      op = .tuple ops →
      v = .tuple vs →
      (henvs : Ωs.length = ops.length + 1) →
      Ωs[0] = Ω →
      Ωs[ops.length] = Ω' →
      (hvalues : vs.length = ops.length) →
      (∀ i (hi : i < ops.length),
        EvalOp Γ
          (Env.consAnonList (vs.take i).reverse
            Ωs[i])
          ops[i]
          vs[i]
          (Env.consAnonList (vs.take i).reverse
            Ωs[i + 1])) →
      EvalOp Γ Ω op v Ω'

/-! ### Rvalue evaluation

`Γ, Ω ⊢ rv ⇓ (v, Ω')`. -/

@[rules "Rvalue evaluation rules", "Rv", typst "jevalrv" [true, true, true, true, true]]
inductive EvalRv : LftCtx → Env → Rvalue → Value → Env → Prop where
  /-- an operand is an rvalue -/
  | op : ∀ {Γ Ω rv v Ω' o},
      rv = .op o →
      EvalOp Γ Ω o v Ω' →
      EvalRv Γ Ω rv v Ω'
  /-- Rv-MutableBorrow. The accessed value `v_c` becomes the current value of the new mutable
      borrow; the promise type `τ_p` must be compatible with `v_c`'s type. -/
  | mutBorrow : ∀ {Γ Ω rv v Ω' p v_c τ_p τ_c π ℓ} {α β : Lifetime},
      rv = .mutBorrow p →
      Place Γ Ω p .mut v_c π →
      ToBC v_c τ_c →
      BC.Compat τ_p τ_c →
      BC.Value.AllLive Γ τ_p →
      LftLive Γ β →
      LftGe Γ α β →
      Ω.FreshLoan ℓ →
      EnvWrite Ω π (.mutLoan ℓ α α τ_p []) Ω' →
      v = .mutBorrow ℓ α (some β) τ_p v_c →
      EvalRv Γ Ω rv v Ω'
  /-- Rv-SharedBorrow-Fresh. The accessed value is explicitly retargeted to the value stored in
      the new shared loan; the loan-id set records all identifiers already used by `Ω`. -/
  | shrBorrowFresh : ∀ {Γ Ω rv v Ω' p v_a v_l τ_c π ℓ}
      {α β : Lifetime},
      rv = .shrBorrow p →
      Place Γ Ω p .noShrDeref v_a π →
      LftLive Γ β →
      LftGe Γ α β →
      Subtype Γ Ω.loanSet v_a v_l →
      SharedSubtypeVT Γ v_l τ_c →
      Value.AllValidLifetimes Γ v_l →
      BC.Value.AllLive Γ τ_c →
      Ω.FreshLoan ℓ →
      ℓ ∉ v_l.loanSet →
      EnvWrite Ω π (.shrLoan ℓ (some α) v_l) Ω' →
      v = .shrBorrow ℓ [] β τ_c (some β) τ_c →
      EvalRv Γ Ω rv v Ω'
  /-- Rv-SharedBorrow-Borrow: extend an existing shared borrow by projections `P`. -/
  | shrBorrowBorrow : ∀ {Γ Ω rv v p τ₀ τ τ_c τ'_c π_b Pi ℓ P_b P}
      {α₀ β : Lifetime} {α : Option Lifetime},
      rv = .shrBorrow (p ++ .deref :: P) →
      Place Γ Ω p .immut (.shrBorrow ℓ P_b α₀ τ₀ α τ) π_b →
      BC.Access Γ τ₀ P (.deref β) τ_c Pi →
      LftGe Γ α₀ β →
      BC.SharedSubtype Γ τ_c τ'_c →
      v = .shrBorrow ℓ (P_b ++ P) β τ'_c (some β) τ'_c →
      EvalRv Γ Ω rv v Ω
  /-- Rv-SharedBorrow-Loan: borrow a projection from an existing shared loan. -/
  | shrBorrowLoan : ∀ {Γ Ω rv v p v_l v_a τ_c π π' α β ℓ P},
      rv = .shrBorrow (p ++ P) →
      Place Γ Ω p .immut (.shrLoan ℓ (some α) v_l) π →
      LftLive Γ β →
      LftGe Γ α β →
      PlaceEval Γ Ω (π ++ [PathElem.loan]) v_l P (.deref β) v_a π' →
      SharedSubtypeVT Γ v_a τ_c →
      BC.Value.AllLive Γ τ_c →
      v = .shrBorrow ℓ P β τ_c (some β) τ_c →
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

/-! ### DocGen annotations -/
attribute [docRule "Literal"] Copy.lit
attribute [docRule "SharedBorrow"] Copy.shrBorrow
attribute [docRule "Tuple"] Copy.tuple
attribute [docRule "SharedLoan"] Copy.shrLoan
attribute [docRule "VirtualMutableLoan-Skip"] Copy.virtualMutLoanSkip
attribute [docRule "FakeMutableLoan-Skip"] Copy.fakeMutLoanSkip
attribute [docRule "DeadMutableBorrow-Skip"] Copy.deadMutBorrowSkip
attribute [docRule "DeadSharedBorrow-Skip"] Copy.deadShrBorrowSkip
attribute [docRule "Bottom-Skip"] Copy.botSkip
attribute [docRule "Move"] EvalOp.move
attribute [docRule "Copy"] EvalOp.copy
attribute [docRule "Literal"] EvalOp.lit
attribute [docRule "Tuple"] EvalOp.tuple
attribute [docRule "Op"] EvalRv.op
attribute [docRule "MutableBorrow"] EvalRv.mutBorrow
attribute [docRule "SharedBorrow-Fresh"] EvalRv.shrBorrowFresh
attribute [docRule "SharedBorrow-Borrow"] EvalRv.shrBorrowBorrow
attribute [docRule "SharedBorrow-Loan"] EvalRv.shrBorrowLoan
attribute [docRule "BoolNeg"] EvalRv.boolNeg
attribute [docRule "U32Add"] EvalRv.u32Add
attribute [docRule "New"] EvalRv.new

end BorrowCheck.LLBCA
