import Mathlib.Data.Finset.Basic
import BorrowCheck.LLBCA.ToBC
import BorrowCheck.LLBCA.Compatibility
import BorrowCheck.BC.Subtyping
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftDead LftGe LftLe)

/-- Almost-equal shared subtyping on BC types, used only by the LLBC^α proofs. The types
    are structurally equal except that exposed shared loans may have longer lifetimes on
    the right, or new exposed shared loans may be added on the right. There is deliberately
    no shared-borrow congruence rule: shared borrows are opaque, so their lifetime and
    complete inner type can only be related by reflexivity. -/
@[rules "Almost-equal shared subtyping rules", "EqSharedSubtype"]
inductive EqSharedSubtype : LftCtx → BC.Value → BC.Value → Prop where
  /-- EqSharedSubtype-Refl -/
  | refl : ∀ {Γ : LftCtx} {v₀ v₁ : BC.Value},
      v₀ = v₁ →
      EqSharedSubtype Γ v₀ v₁
  /-- EqSharedSubtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : BC.Value}
      {α : Option Lifetime} {τ_p τ_c τ'_c : BC.Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow α τ_p τ'_c →
      EqSharedSubtype Γ τ_c τ'_c →
      EqSharedSubtype Γ v₀ v₁
  /-- EqSharedSubtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {v₀ v₁ : BC.Value}
      {α : Option Lifetime} {τ τ' : BC.Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan α τ' →
      EqSharedSubtype Γ τ τ' →
      EqSharedSubtype Γ v₀ v₁
  /-- EqSharedSubtype-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {v₀ v₁ : BC.Value}
      {α β : Option Lifetime} {τ τ' : BC.Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      EqSharedSubtype Γ τ τ' →
      EqSharedSubtype Γ v₀ v₁
  /-- EqSharedSubtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Γ : LftCtx} {v₀ v₁ : BC.Value}
      {α : Option Lifetime} {τ τ' : BC.Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      EqSharedSubtype Γ τ τ' →
      EqSharedSubtype Γ v₀ v₁
  /-- EqSharedSubtype-Box -/
  | box : ∀ {Γ : LftCtx} {v₀ v₁ τ τ' : BC.Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      EqSharedSubtype Γ τ τ' →
      EqSharedSubtype Γ v₀ v₁
  /-- EqSharedSubtype-Tuple -/
  | pair : ∀ {Γ : LftCtx} {v₀ v₁ τ₁ τ₂ τ'₁ τ'₂ : BC.Value},
      v₀ = .pair τ₁ τ₂ →
      v₁ = .pair τ'₁ τ'₂ →
      EqSharedSubtype Γ τ₁ τ'₁ →
      EqSharedSubtype Γ τ₂ τ'₂ →
      EqSharedSubtype Γ v₀ v₁
  /-- EqSharedSubtype-Bot -/
  | bot : ∀ {Γ : LftCtx} {v₀ v₁ τ τ' : BC.Value},
      v₀ = .bot τ →
      v₁ = .bot τ' →
      EqSharedSubtype Γ τ τ' →
      EqSharedSubtype Γ v₀ v₁

/-- The stored future views form a chain of ordinary BC subtypes. -/
def subtypeSequence (Γ : LftCtx) : BC.Value → List BC.Value → Prop
  | _, [] => True
  | τ, τ' :: τ_seq => BC.Subtype Γ τ τ' ∧ subtypeSequence Γ τ' τ_seq

/-- Shared subtyping from an LLBC^α value to a BC type, `Γ ⊢ v ≤ˢ τ`. This judgement is
    fully environment-free: mutable borrows, shared borrows, and their dead counterparts use
    only their own stored initial lifetime/type views, so no rule looks up a matching loan. -/
inductive SharedSubtypeVT : LftCtx → Value → BC.Value → Prop where
  /-- SharedSubtype-Literal -/
  | lit : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value} {lv : Literal},
      v = .lit lv →
      τ = lv.toType →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-Tuple -/
  | pair : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {v₁ v₂ : Value} {τ₁ τ₂ : BC.Value},
      v = .pair v₁ v₂ →
      τ = .pair τ₁ τ₂ →
      SharedSubtypeVT Γ v₁ τ₁ →
      SharedSubtypeVT Γ v₂ τ₂ →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ (some α₀) β →
      BC.Compat τ_p τ'_p →
      SharedSubtypeVT Γ v_c τ'_c →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value}
      {v_inner : Option Value},
      v = .deadMutBorrow α τ_p τ_c v_inner →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      BC.Compat τ_p τ'_p →
      BC.SharedSubtype Γ τ_c τ'_c →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-DeadMutableBorrow-Skip -/
  | deadMutBorrowSkip : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ_p τ_c : BC.Value} {v_inner : Value},
      v = .deadMutBorrow α τ_p τ_c (some v_inner) →
      SharedSubtypeVT Γ v_inner τ →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-SharedBorrow (uses the borrow's stored initial view `τ₀`, not a
      loan lookup). -/
  | shrBorrow : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α β : Option Lifetime} {τ_b τ' : BC.Value},
      v = .shrBorrow ℓ P α₀ τ₀ α τ_b →
      τ = .shrBorrow β τ' →
      LftGe Γ (some α₀) β →
      BC.SharedSubtype Γ τ₀ τ' →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α β : Option Lifetime} {τ_b τ' : BC.Value}
      {v_inner : Option Value},
      v = .deadShrBorrow α τ_b v_inner →
      τ = .shrBorrow β τ' →
      LftGe Γ α β →
      BC.SharedSubtype Γ τ_b τ' →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-DeadSharedBorrow-Skip -/
  | deadShrBorrowSkip : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ_b : BC.Value} {v_inner : Value},
      v = .deadShrBorrow α τ_b (some v_inner) →
      SharedSubtypeVT Γ v_inner τ →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α₀ α : Lifetime} {β : Option Lifetime}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan ℓ α₀ α τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.SharedSubtype Γ (.mutLoan β τ_view) τ →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α₀ α : Lifetime} {β : Option Lifetime} {v_inner : Value}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.SharedSubtype Γ (.mutLoan β τ_view) τ →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-FakeMutableLoan -/
  | fakeMutLoan : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .fakeMutLoan α v_inner →
      τ = .mutLoan β τ' →
      LftLe Γ α β →
      SharedSubtypeVT Γ v_inner τ' →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-VirtualMutableLoan-Skip -/
  | virtualMutLoanSkip : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α₀ α : Lifetime} {v_inner : Value}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      SharedSubtypeVT Γ v_inner τ →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-FakeMutableLoan-Skip -/
  | fakeMutLoanSkip : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {v_inner : Value},
      v = .fakeMutLoan α v_inner →
      SharedSubtypeVT Γ v_inner τ →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .shrLoan ℓ α v_inner →
      τ = .shrLoan β τ' →
      LftGe Γ α β →
      SharedSubtypeVT Γ v_inner τ' →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-Box -/
  | box : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ' : BC.Value},
      v = .box v_inner →
      τ = .box τ' →
      SharedSubtypeVT Γ v_inner τ' →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-Bot-Bot -/
  | botBot : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {v_inner : Option Value} {τ₀ τ_b : BC.Value},
      v = .bot v_inner τ₀ →
      τ = .bot τ_b →
      BC.Compat τ₀ τ_b →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-Bot-Enter -/
  | botEnter : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ₀ : BC.Value},
      v = .bot (some v_inner) τ₀ →
      SharedSubtypeVT Γ v_inner τ →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-Bot -/
  | bot : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {τ_b : BC.Value},
      τ = .bot τ_b →
      CompatType v τ_b →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-SharedLoan-Left -/
  | shrLoanLeft : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α : Option Lifetime} {v_inner : Value},
      v = .shrLoan ℓ α v_inner →
      SharedSubtypeVT Γ v_inner τ →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ' : BC.Value},
      τ = .mutLoan α τ' →
      SharedSubtypeVT (Γ.kill α) v τ' →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-SharedLoan-Dead-Right -/
  | shrLoanDeadRight : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ' : BC.Value},
      τ = .shrLoan α τ' →
      LftDead Γ α →
      SharedSubtypeVT Γ v τ' →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ_p τ_c : BC.Value},
      τ = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      CompatType v (.mutBorrow α τ_p τ_c) →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ_b : BC.Value},
      τ = .shrBorrow α τ_b →
      LftDead Γ α →
      CompatType v (.shrBorrow α τ_b) →
      SharedSubtypeVT Γ v τ

attribute [aesop safe]
  SharedSubtypeVT.lit SharedSubtypeVT.pair
  SharedSubtypeVT.mutBorrow SharedSubtypeVT.deadMutBorrow
  SharedSubtypeVT.deadMutBorrowSkip
  SharedSubtypeVT.shrBorrow SharedSubtypeVT.deadShrBorrow
  SharedSubtypeVT.deadShrBorrowSkip
  SharedSubtypeVT.mutLoan
  SharedSubtypeVT.virtualMutLoan
  SharedSubtypeVT.fakeMutLoan
  SharedSubtypeVT.virtualMutLoanSkip
  SharedSubtypeVT.fakeMutLoanSkip
  SharedSubtypeVT.shrLoan SharedSubtypeVT.box SharedSubtypeVT.botBot
  SharedSubtypeVT.botEnter SharedSubtypeVT.bot
  SharedSubtypeVT.shrLoanLeft SharedSubtypeVT.mutLoanRight
  SharedSubtypeVT.shrLoanDeadRight
  SharedSubtypeVT.mutBorrowDeadRight SharedSubtypeVT.shrBorrowDeadRight

mutual

/-- Explicit subtyping/retargeting between LLBC^α values, `Γ, Λ ⊢ v ≤ v'`. This judgement is
    environment-free apart from the lifetime context `Γ` and the set `Λ` of loan identifiers
    already in use; rules which introduce a shared loan require freshness with respect to
    both `Λ` and the source value. -/
@[rules "LLBCα subtyping rules", "Subtype"]
inductive Subtype : LftCtx → Finset LoanId → Value → Value → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value},
      v = v' →
      Subtype Γ Λ v v'
  /-- Subtype-Trans -/
  | transRule : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v₀ v₁ v₂ : Value},
      Subtype Γ Λ v₀ v₁ →
      Subtype Γ (Λ ∪ v₀.loanSet) v₁ v₂ →
      Subtype Γ Λ v₀ v₂
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ'_p : BC.Value} {v_c v'_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      v' = .mutBorrow ℓ α₀ β τ'_p v'_c →
      LftGe Γ α β →
      BC.Subtype Γ τ'_p τ_p →
      Subtype Γ (insert ℓ Λ) v_c v'_c →
      Subtype Γ Λ v v'
  /-- Subtype-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value}
      {v_inner : Option Value},
      v = .deadMutBorrow α τ_p τ_c v_inner →
      v' = .deadMutBorrow β τ'_p τ'_c v_inner →
      LftGe Γ α β →
      BC.Subtype Γ τ'_p τ_p →
      BC.Subtype Γ τ_c τ'_c →
      Subtype Γ Λ v v'
  /-- Subtype-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α β : Option Lifetime} {τ τ' : BC.Value},
      v = .shrBorrow ℓ P α₀ τ₀ α τ →
      v' = .shrBorrow ℓ P α₀ τ₀ β τ' →
      LftGe Γ α β →
      BC.SharedSubtype Γ τ τ' →
      Subtype Γ Λ v v'
  /-- Subtype-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ τ' : BC.Value}
      {v_inner : Option Value},
      v = .deadShrBorrow α τ v_inner →
      v' = .deadShrBorrow β τ' v_inner →
      LftGe Γ α β →
      BC.SharedSubtype Γ τ τ' →
      Subtype Γ Λ v v'
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {α₀ α β : Lifetime}
      {τ_f : BC.Value} {τ_seq τ'_seq : List BC.Value},
      v = .mutLoan ℓ α₀ α τ_f τ_seq →
      v' = .mutLoan ℓ α₀ β τ_f τ'_seq →
      LftLe Γ (some α) (some β) →
      List.IsPrefix τ_seq τ'_seq →
      subtypeSequence Γ τ_f τ'_seq →
      Subtype Γ Λ v v'
  /-- Subtype-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α₀ α β : Lifetime}
      {τ_f τ_v : BC.Value} {τ_seq τ'_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      v' = .virtualMutLoan α₀ β v'_inner τ_f τ'_seq →
      LftLe Γ (some α) (some β) →
      List.IsPrefix τ_seq τ'_seq →
      Subtype Γ Λ v_inner v'_inner →
      subtypeSequence Γ τ_f τ'_seq →
      ToBC v'_inner τ_v →
      BC.Subtype (Γ.kill (some α₀)) τ_v τ_f →
      Forgettable Γ (some α₀) true v'_inner →
      Subtype Γ Λ v v'
  /-- Subtype-FakeMutableLoan -/
  | fakeMutLoan : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α β : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      v' = .fakeMutLoan β v'_inner →
      LftLe Γ α β →
      Subtype Γ Λ v_inner v'_inner →
      Subtype Γ Λ v v'
  /-- Subtype-VirtualMutableLoan-Dead-Left -/
  | virtualMutLoanDeadLeft : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner : Value} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value} (vl : List Value),
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      LftDead Γ (some α) →
      vl.length = (τ_f :: τ_seq).length + 1 →
      vl[0]? = some v_inner →
      vl[(τ_f :: τ_seq).length]? = some v' →
      (∀ i, i < (τ_f :: τ_seq).length →
        Subtype Γ Λ
          (vl[i]?.getD default)
          (vl[i + 1]?.getD default)) →
      (∀ i, i < (τ_f :: τ_seq).length →
        ToBC
          (vl[i + 1]?.getD default)
          ((τ_f :: τ_seq)[i]?.getD default)) →
      Subtype Γ Λ v v'
  /-- Subtype-FakeMutableLoan-Dead-Left -/
  | fakeMutLoanDeadLeft : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner : Value} {α : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      LftDead Γ α →
      Subtype Γ Λ v_inner v' →
      Subtype Γ Λ v v'
  /-- Subtype-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {ℓ : LoanId} {α β : Option Lifetime},
      v = .shrLoan ℓ α v_inner →
      v' = .shrLoan ℓ β v'_inner →
      LftLe Γ α β →
      Subtype Γ (insert ℓ Λ) v_inner v'_inner →
      Subtype Γ Λ v v'
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner : Value} {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan ℓ α v_inner →
      LftDead Γ α →
      Subtype Γ (insert ℓ Λ) v_inner v' →
      Subtype Γ Λ v v'
  /-- Subtype-Box -/
  | box : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' v_inner v'_inner : Value},
      v = .box v_inner →
      v' = .box v'_inner →
      Subtype Γ Λ v_inner v'_inner →
      Subtype Γ Λ v v'
  /-- Subtype-Tuple -/
  | pair : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' v₁ v₂ v'₁ v'₂ : Value},
      v = .pair v₁ v₂ →
      v' = .pair v'₁ v'₂ →
      Subtype Γ (Λ ∪ v₂.loanSet) v₁ v'₁ →
      Subtype Γ ((Λ ∪ v₁.loanSet) ∪ v'₁.loanSet) v₂ v'₂ →
      Subtype Γ Λ v v'
  /-- Subtype-Bot -/
  | bot : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {τ_b : BC.Value},
      v = v_inner →
      v' = .bot (some v'_inner) τ_b →
      Subtype Γ Λ v_inner v'_inner →
      Forgettable Γ none false v'_inner →
      CompatType v'_inner τ_b →
      Subtype Γ Λ v v'
  /-- Subtype-Bot-Bot-Empty -/
  | botBotEmpty : ∀ {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {τ τ_b : BC.Value},
      v = .bot none τ →
      v' = .bot none τ_b →
      BC.Compat τ τ_b →
      Subtype Γ Λ v v'
  /-- Subtype-Bot-Bot-Value -/
  | botBotValue : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner w_inner : Value} {τ τ' : BC.Value},
      v = .bot (some v_inner) τ →
      v' = .bot (some w_inner) τ' →
      BC.Compat τ τ' →
      Subtype Γ Λ v_inner w_inner →
      Forgettable Γ none false w_inner →
      CompatType w_inner τ' →
      Subtype Γ Λ v v'
  /-- Subtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' : Value} {α : Option Lifetime} {τ_p τ_c : BC.Value},
      v' = .deadMutBorrow α τ_p τ_c (some v) →
      LftDead Γ α →
      Forgettable Γ none false v →
      BC.Compat τ_p τ_c →
      CompatType v (.mutBorrow α τ_p τ_c) →
      Subtype Γ Λ v v'
  /-- Subtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' : Value} {α : Option Lifetime} {τ : BC.Value},
      v' = .deadShrBorrow α τ (some v) →
      LftDead Γ α →
      Forgettable Γ none false v →
      CompatType v (.shrBorrow α τ) →
      Subtype Γ Λ v v'
  /-- Subtype-VirtualMutableLoan-Right -/
  | virtualMutLoanRight : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α : Lifetime}
      {τ_f τ_v : BC.Value} {τ_seq : List BC.Value},
      v = v_inner →
      v' = .virtualMutLoan α α v'_inner τ_f τ_seq →
      BC.LftLive Γ α →
      Subtype Γ Λ v_inner v'_inner →
      Forgettable Γ (some α) true v'_inner →
      ToBC v'_inner τ_v →
      BC.Subtype (Γ.kill (some α)) τ_v τ_f →
      subtypeSequence Γ τ_f τ_seq →
      Subtype Γ Λ v v'
  /-- Subtype-FakeMutableLoan-Right -/
  | fakeMutLoanRight : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α : Option Lifetime},
      v = v_inner →
      v' = .fakeMutLoan α v'_inner →
      Subtype Γ Λ v_inner v'_inner →
      Subtype Γ Λ v v'
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {ℓ : LoanId} {α : Option Lifetime},
      v = v_inner →
      v' = .shrLoan ℓ α v'_inner →
      ℓ ∉ Λ →
      ℓ ∉ v.loanSet →
      Subtype Γ (insert ℓ Λ) v_inner v'_inner →
      Subtype Γ Λ v v'

/-- Forgettability of an LLBC^α value, `Γ, α? ⊢_inside v ≤ ⊥`. The structural judgement
    mirrors BC forgettability: `α?` is the most recent mutable-borrow lifetime being tracked
    and `inside` records whether the current position is inside a mutable borrow. It has no
    environment parameter and performs no loan lookup. -/
inductive Forgettable : LftCtx → Option Lifetime → Bool → Value → Prop where
  /-- Forgettable-Literal -/
  | lit : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {lv : Literal},
      v = .lit lv →
      Forgettable Γ α inside v
  /-- Forgettable-Tuple -/
  | pair : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v v₀ v₁ : Value},
      v = .pair v₀ v₁ →
      Forgettable Γ α inside v₀ →
      Forgettable Γ α inside v₁ →
      Forgettable Γ α inside v
  /-- Forgettable-MutableBorrow: the structural counterpart of the canonical BC rule. -/
  | mutBorrow : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v v_c : Value} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_p τ_c : BC.Value},
      v = .mutBorrow ℓ β₀ β τ_p v_c →
      ToBC v_c τ_c →
      BC.Subtype (Γ.kill β) τ_c τ_p →
      Forgettable Γ β true v_c →
      Forgettable Γ α inside v
  /-- Forgettable-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {β : Option Lifetime} {τ_p τ_c : BC.Value}
      {v_inner : Option Value},
      v = .deadMutBorrow β τ_p τ_c v_inner →
      BC.Forgettable Γ α inside (.mutBorrow β τ_p τ_c) →
      Forgettable Γ α inside v
  /-- Forgettable-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {ℓ : LoanId} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan ℓ β₀ β τ_f τ_seq →
      BC.Forgettable Γ α inside (.mutLoan (some β) (latestFuture τ_f τ_seq)) →
      Forgettable Γ α inside v
  /-- Forgettable-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v v_inner : Value} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan β₀ β v_inner τ_f τ_seq →
      BC.Forgettable Γ α inside (.mutLoan (some β) (latestFuture τ_f τ_seq)) →
      Forgettable Γ α inside v_inner →
      Forgettable Γ α inside v
  /-- Forgettable-FakeMutableLoan -/
  | fakeMutLoan : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v v_inner : Value} {β : Option Lifetime},
      v = .fakeMutLoan β v_inner →
      (inside = true ∨ LftDead Γ β) →
      Forgettable Γ α inside v_inner →
      Forgettable Γ α inside v
  /-- Forgettable-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v v_inner : Value} {ℓ : LoanId} {β : Option Lifetime},
      v = .shrLoan ℓ β v_inner →
      (inside = true ∨ LftDead Γ β) →
      Forgettable Γ α inside v_inner →
      Forgettable Γ α inside v
  /-- Forgettable-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {ℓ : LoanId} {P : Projs} {β₀ : Lifetime} {τ₀ : BC.Value}
      {β : Option Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ P β₀ τ₀ β τ →
      Forgettable Γ α inside v
  /-- Forgettable-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {β : Option Lifetime} {τ : BC.Value}
      {v_inner : Option Value},
      v = .deadShrBorrow β τ v_inner →
      Forgettable Γ α inside v
  /-- Forgettable-Box -/
  | box : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v v_inner : Value},
      v = .box v_inner →
      Forgettable Γ α inside v_inner →
      Forgettable Γ α inside v
  /-- Forgettable-Bottom -/
  | bot : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {v_inner : Option Value} {τ : BC.Value},
      v = .bot v_inner τ →
      Forgettable Γ α inside v

end

/-- LLBCα subtyping is antitone in the set of reserved loan identifiers. -/
theorem Subtype.narrowLoans
    {Γ : LftCtx} {Λ Λ' : Finset LoanId} {v v' : Value}
    (hsub : Subtype Γ Λ' v v')
    (hΛ : Λ ⊆ Λ') :
    Subtype Γ Λ v v' := by
  revert Λ
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Λ' v v' _ =>
      ∀ Λ, Λ ⊆ Λ' → Subtype Γ Λ v v')
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intros
    subst_vars
    exact .refl rfl
  case transRule =>
    intro Λ' v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ Λ hΛ
    exact .transRule
      (ih₀₁ Λ hΛ)
      (ih₁₂ (Λ ∪ v₀.loanSet)
        (Finset.union_subset_union hΛ subset_rfl))
  case mutBorrow =>
    intros
    subst_vars
    exact .mutBorrow rfl rfl (by assumption) (by assumption)
      (by aesop)
  case deadMutBorrow =>
    intros
    subst_vars
    exact .deadMutBorrow rfl rfl (by assumption)
      (by assumption) (by assumption)
  case shrBorrow =>
    intros
    subst_vars
    exact .shrBorrow rfl rfl (by assumption) (by assumption)
  case deadShrBorrow =>
    intros
    subst_vars
    exact .deadShrBorrow rfl rfl (by assumption) (by assumption)
  case mutLoan =>
    intros
    subst_vars
    exact .mutLoan rfl rfl (by assumption)
      (by assumption) (by assumption)
  case virtualMutLoan =>
    intros
    subst_vars
    exact .virtualMutLoan rfl rfl (by assumption) (by assumption)
      (by aesop) (by assumption) (by assumption)
      (by assumption) (by assumption)
  case fakeMutLoan =>
    intros
    subst_vars
    exact .fakeMutLoan rfl rfl (by assumption) (by aesop)
  case virtualMutLoanDeadLeft =>
    intro Λ' v v' v_inner α₀ α τ_f τs vl
      hv hdead hlen hfirst hlast hsubs htos ih Λ hΛ
    subst v
    exact .virtualMutLoanDeadLeft vl rfl hdead hlen
      hfirst hlast (fun i hi => ih i hi Λ hΛ) htos
  case fakeMutLoanDeadLeft =>
    intros
    subst_vars
    exact .fakeMutLoanDeadLeft rfl (by assumption) (by aesop)
  case shrLoan =>
    intros
    subst_vars
    exact .shrLoan rfl rfl (by assumption) (by aesop)
  case shrLoanDeadLeft =>
    intros
    subst_vars
    exact .shrLoanDeadLeft rfl (by assumption) (by aesop)
  case box =>
    intros
    subst_vars
    exact .box rfl rfl (by aesop)
  case pair =>
    intro Λ' v v' v₁ v₂ v'₁ v'₂ hv hv' hleft hright
      ihleft ihright Λ hΛ
    subst v
    subst v'
    exact .pair rfl rfl
      (ihleft (Λ ∪ v₂.loanSet)
        (Finset.union_subset_union hΛ subset_rfl))
      (ihright ((Λ ∪ v₁.loanSet) ∪ v'₁.loanSet)
        (Finset.union_subset_union
          (Finset.union_subset_union hΛ subset_rfl) subset_rfl))
  case bot =>
    intros
    subst_vars
    exact .bot rfl rfl (by aesop) (by assumption) (by assumption)
  case botBotEmpty =>
    intros
    subst_vars
    exact .botBotEmpty rfl rfl (by assumption)
  case botBotValue =>
    intros
    subst_vars
    exact .botBotValue rfl rfl (by assumption) (by aesop)
      (by assumption) (by assumption)
  case mutBorrowDeadRight =>
    intros
    subst_vars
    exact .mutBorrowDeadRight rfl (by assumption)
      (by assumption) (by assumption) (by assumption)
  case shrBorrowDeadRight =>
    intros
    subst_vars
    exact .shrBorrowDeadRight rfl (by assumption)
      (by assumption) (by assumption)
  case virtualMutLoanRight =>
    intros
    subst_vars
    exact .virtualMutLoanRight rfl rfl (by assumption) (by aesop)
      (by assumption) (by assumption) (by assumption) (by assumption)
  case fakeMutLoanRight =>
    intros
    subst_vars
    exact .fakeMutLoanRight rfl rfl (by aesop)
  case shrLoanRight =>
    intro Λ' v v' v_inner v'_inner ℓ α hv hv' hfresh hfreshValue
      hinner ih Λ hΛ
    subst v
    subst v'
    exact .shrLoanRight rfl rfl
      (fun hmem => hfresh (hΛ hmem))
      hfreshValue
      (ih (insert ℓ Λ) (Finset.insert_subset_insert ℓ hΛ))
  case lit => intros; trivial
  case pair => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

/-- Successive subtyping steps whose targets realize the stored BC future
    views, ending at `v_f`. -/
def subtypedValSequence (Γ : LftCtx) (Λ : Finset LoanId)
    (v : Value) : List BC.Value → Value → Prop
  | [], v_f => v = v_f
  | τ :: τ_seq, v_f =>
      ∃ v', Subtype Γ Λ v v' ∧ ToBC v' τ ∧
        subtypedValSequence Γ (Λ ∪ v.loanSet) v' τ_seq v_f

/-- Typing of an LLBC^α value as a BC type: exact conversion followed by
    ordinary BC subtyping. -/
def HasType (Γ : LftCtx) (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ', ToBC v τ' ∧ BC.Subtype Γ τ' τ

theorem subtypedValSequence.exists_chain
    {Γ : LftCtx} {Λ : Finset LoanId} {v v_f : Value}
    {τ_seq : List BC.Value}
    (h : subtypedValSequence Γ Λ v τ_seq v_f) :
    ∃ vl : List Value,
      vl.length = τ_seq.length + 1 ∧
      vl[0]? = some v ∧
      vl[τ_seq.length]? = some v_f ∧
      (∀ i, i < τ_seq.length →
        Subtype Γ Λ
          (vl[i]?.getD default)
          (vl[i + 1]?.getD default)) ∧
      (∀ i, i < τ_seq.length →
        ToBC (vl[i + 1]?.getD default) (τ_seq[i]?.getD default)) := by
  induction τ_seq generalizing Λ v with
  | nil =>
      simp [subtypedValSequence] at h
      subst v_f
      exact ⟨[v], by simp⟩
  | cons τ τ_seq ih =>
      simp only [subtypedValSequence] at h
      obtain ⟨v', hle, hto, hrest⟩ := h
      obtain ⟨vl, hlen, hfirst, hlast, hles, htos⟩ := ih hrest
      refine ⟨v :: vl, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · simp
      · simpa [hlen] using hlast
      · intro i hi
        cases i with
        | zero => simpa [hfirst] using hle
        | succ i =>
            have hi' : i < τ_seq.length := Nat.succ_lt_succ_iff.mp hi
            simpa using (hles i hi').narrowLoans
              Finset.subset_union_left
      · intro i hi
        cases i with
        | zero => simpa [hfirst] using hto
        | succ i =>
            have hi' : i < τ_seq.length := Nat.succ_lt_succ_iff.mp hi
            simpa using htos i hi'

/-- Canonical presentation of Subtype-VirtualMutableLoan-Dead-Left. -/
theorem Subtype.virtualMutLoanDeadLeftRule {Γ : LftCtx}
    {Λ : Finset LoanId} {v v' v_inner : Value}
    {α₀ α : Lifetime} {τ_f : BC.Value}
    {τ_seq : List BC.Value}
    (hv : v = .virtualMutLoan α₀ α v_inner τ_f τ_seq)
    (hdead : LftDead Γ (some α))
    (hseq : subtypedValSequence Γ Λ v_inner
      (τ_f :: τ_seq) v') :
    Subtype Γ Λ v v' := by
  obtain ⟨vl, hlen, hfirst, hlast, hsub, hto⟩ :=
    subtypedValSequence.exists_chain hseq
  exact .virtualMutLoanDeadLeft vl hv hdead hlen hfirst
    hlast hsub hto

end BorrowCheck.LLBCA
