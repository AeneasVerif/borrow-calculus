import Mathlib.Data.Finset.Basic
import BorrowCheck.LLBCA.ToBC
import BorrowCheck.LLBCA.Compatibility
import BorrowCheck.BC.Subtyping
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftDead LftGe LftLe)

/-- The stored future views form a chain of ordinary BC subtypes. -/
@[typst "psubtype_sequence" [true, true, true] false]
def subtypeSequence (Γ : LftCtx) : BC.Value → List BC.Value → Prop
  | _, [] => True
  | τ, τ' :: τ_seq => BC.Subtype Γ τ τ' ∧ subtypeSequence Γ τ' τ_seq

/-- Shared subtyping from an LLBC^α value to a BC type, `Γ ⊢ v ≤ˢ τ`. This judgement is
    fully environment-free: mutable borrows, shared borrows, and their dead counterparts use
    only their own stored initial lifetime/type views, so no rule looks up a matching loan. -/
@[rules "Shared subtyping from LLBCα values to BC types", "SharedSubtype", typst "jshared_type" [true, true, true]]
inductive SharedSubtypeVT : LftCtx → Value → BC.Value → Prop where
  /-- SharedSubtype-Literal -/
  | lit : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value} {lv : Literal},
      v = .lit lv →
      τ = lv.toType →
      SharedSubtypeVT Γ v τ
  /-- SharedSubtype-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {vs : List Value} {τs : List BC.Value},
      v = .tuple vs →
      τ = .tuple τs →
      (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length),
        SharedSubtypeVT Γ vs[i] τs[i]) →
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

mutual

/-- Explicit subtyping/retargeting between LLBC^α values, `Γ, Λ ⊢ v ≤ v'`. This judgement is
    environment-free apart from the lifetime context `Γ` and the set `Λ` of loan identifiers
    already in use; rules which introduce a shared loan require freshness with respect to
    both `Λ` and the source value. -/
@[rules "LLBCα subtyping rules", "Subtype", typst "javsubtype" [true, true, true, true]]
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
      (hlen : vl.length = (τ_f :: τ_seq).length + 1) →
      vl[0] = v_inner →
      vl[(τ_f :: τ_seq).length] = v' →
      (∀ i (hi : i < (τ_f :: τ_seq).length),
        Subtype Γ Λ
          vl[i]
          vl[i + 1]) →
      (∀ i (hi : i < (τ_f :: τ_seq).length),
        ToBC vl[i + 1] (τ_f :: τ_seq)[i]) →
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
  | tuple : ∀ {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' : Value} {vs vs' : List Value},
      v = .tuple vs →
      v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length),
        Subtype Γ
          ((Λ ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
            (Value.tuple (vs'.take i)).loanSet)
          vs[i]
          vs'[i]) →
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
@[rules "LLBCα forgettability rules", "Forgettable", typst "jforgetv" [true, true, true, true]]
inductive Forgettable : LftCtx → Option Lifetime → Bool → Value → Prop where
  /-- Forgettable-Literal -/
  | lit : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {lv : Literal},
      v = .lit lv →
      Forgettable Γ α inside v
  /-- Forgettable-Tuple -/
  | tuple : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {vs : List Value},
      v = .tuple vs →
      (∀ i (hi : i < vs.length),
        Forgettable Γ α inside vs[i]) →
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
  /-- Forgettable-MutableBorrow-Endable -/
  | mutBorrowEndable : ∀
      {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v v_c : Value} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_p τ_c : BC.Value},
      v = .mutBorrow ℓ β₀ β τ_p v_c →
      ToBC v_c τ_c →
      BC.Subtype Γ τ_c τ_p →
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

/-- Successive subtyping steps whose targets realize the stored BC future
    views, ending at `v_f`. -/
@[typst "psubtyped_val_sequence" [true, true, true, true, true] false]
def subtypedValSequence (Γ : LftCtx) (Λ : Finset LoanId)
    (v : Value) : List BC.Value → Value → Prop
  | [], v_f => v = v_f
  | τ :: τ_seq, v_f =>
      ∃ v', Subtype Γ Λ v v' ∧ ToBC v' τ ∧
        subtypedValSequence Γ (Λ ∪ v.loanSet) v' τ_seq v_f

/-- Typing of an LLBC^α value as a BC type: exact conversion followed by
    ordinary BC subtyping. -/
@[typst "phas_type" [true, true, true]]
def HasType (Γ : LftCtx) (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ', ToBC v τ' ∧ BC.Subtype Γ τ' τ

/-! ### DocGen annotations -/
attribute [docRule "Refl"] Subtype.refl
attribute [docRule "Trans"] Subtype.transRule
attribute [docRule "MutableBorrow"] Subtype.mutBorrow
attribute [docRule "DeadMutableBorrow"] Subtype.deadMutBorrow
attribute [docRule "SharedBorrow"] Subtype.shrBorrow
attribute [docRule "DeadSharedBorrow"] Subtype.deadShrBorrow
attribute [docRule "MutableLoan"] Subtype.mutLoan
attribute [docRule "VirtualMutableLoan"] Subtype.virtualMutLoan
attribute [docRule "FakeMutableLoan"] Subtype.fakeMutLoan
attribute [docRule "FakeMutableLoan-Dead-Left"] Subtype.fakeMutLoanDeadLeft
attribute [docRule "SharedLoan"] Subtype.shrLoan
attribute [docRule "Box"] Subtype.box
attribute [docRule "Tuple"] Subtype.tuple
attribute [docRule "Bot"] Subtype.bot
attribute [docRule "Bot-Bot-Empty"] Subtype.botBotEmpty
attribute [docRule "Bot-Bot-Value"] Subtype.botBotValue
attribute [docRule "MutableBorrow-Dead-Right"] Subtype.mutBorrowDeadRight
attribute [docRule "SharedBorrow-Dead-Right"] Subtype.shrBorrowDeadRight
attribute [docRule "SharedLoan-Dead-Left"] Subtype.shrLoanDeadLeft
attribute [docRule "VirtualMutableLoan-Right"] Subtype.virtualMutLoanRight
attribute [docRule "FakeMutableLoan-Right"] Subtype.fakeMutLoanRight
attribute [docRule "SharedLoan-Right"] Subtype.shrLoanRight
attribute [docRule "Literal"] Forgettable.lit
attribute [docRule "Tuple"] Forgettable.tuple
attribute [docRule "MutableBorrow"] Forgettable.mutBorrow
attribute [docRule "MutableBorrow-Endable"] Forgettable.mutBorrowEndable
attribute [docRule "DeadMutableBorrow"] Forgettable.deadMutBorrow
attribute [docRule "MutableLoan"] Forgettable.mutLoan
attribute [docRule "VirtualMutableLoan"] Forgettable.virtualMutLoan
attribute [docRule "FakeMutableLoan"] Forgettable.fakeMutLoan
attribute [docRule "SharedLoan"] Forgettable.shrLoan
attribute [docRule "SharedBorrow"] Forgettable.shrBorrow
attribute [docRule "DeadSharedBorrow"] Forgettable.deadShrBorrow
attribute [docRule "Box"] Forgettable.box
attribute [docRule "Bottom"] Forgettable.bot
attribute [docRule "Literal"] SharedSubtypeVT.lit
attribute [docRule "MutableBorrow"] SharedSubtypeVT.mutBorrow
attribute [docRule "DeadMutableBorrow"] SharedSubtypeVT.deadMutBorrow
attribute [docRule "DeadMutableBorrow-Skip"] SharedSubtypeVT.deadMutBorrowSkip
attribute [docRule "SharedBorrow"] SharedSubtypeVT.shrBorrow
attribute [docRule "DeadSharedBorrow"] SharedSubtypeVT.deadShrBorrow
attribute [docRule "DeadSharedBorrow-Skip"] SharedSubtypeVT.deadShrBorrowSkip
attribute [docRule "MutableLoan"] SharedSubtypeVT.mutLoan
attribute [docRule "VirtualMutableLoan"] SharedSubtypeVT.virtualMutLoan
attribute [docRule "FakeMutableLoan"] SharedSubtypeVT.fakeMutLoan
attribute [docRule "VirtualMutableLoan-Skip"] SharedSubtypeVT.virtualMutLoanSkip
attribute [docRule "FakeMutableLoan-Skip"] SharedSubtypeVT.fakeMutLoanSkip
attribute [docRule "SharedLoan"] SharedSubtypeVT.shrLoan
attribute [docRule "Box"] SharedSubtypeVT.box
attribute [docRule "Tuple"] SharedSubtypeVT.tuple
attribute [docRule "Bot-Bot"] SharedSubtypeVT.botBot
attribute [docRule "Bot-Enter"] SharedSubtypeVT.botEnter
attribute [docRule "Bot"] SharedSubtypeVT.bot
attribute [docRule "SharedLoan-Left"] SharedSubtypeVT.shrLoanLeft
attribute [docRule "MutableLoan-Right"] SharedSubtypeVT.mutLoanRight
attribute [docRule "SharedLoan-Dead-Right"] SharedSubtypeVT.shrLoanDeadRight
attribute [docRule "MutableBorrow-Dead-Right"] SharedSubtypeVT.mutBorrowDeadRight
attribute [docRule "SharedBorrow-Dead-Right"] SharedSubtypeVT.shrBorrowDeadRight

end BorrowCheck.LLBCA
