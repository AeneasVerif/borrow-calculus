import Mathlib.Data.Finset.Basic
import BorrowCheck.LLBCA.ToBC
import BorrowCheck.LLBCA.Compatibility
import BorrowCheck.BC.Subtyping
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftDead LftGe LftLe)

/-- The stored future views form a chain of ordinary BC subtypes. -/
@[typst "psubtype_sequence" [true, true, true, true] false]
def subtypeSequence (Δ : TyVarCtx) (Γ : LftCtx) :
    BC.Value → List BC.Value → Prop
  | _, [] => True
  | τ, τ' :: τ_seq =>
      BC.Subtype Δ.toBC Γ τ τ' ∧ subtypeSequence Δ Γ τ' τ_seq

/-- Shared subtyping from an LLBC^α value to a BC type, `Γ ⊢ v ≤ˢ τ`. This judgement is
    fully environment-free: mutable borrows, shared borrows, and their dead counterparts use
    only their own stored initial lifetime/type views, so no rule looks up a matching loan. -/
@[rules "Shared subtyping from LLBCα values to BC types", "SharedSubtype", typst "jshared_type" [true, true, true, true]]
inductive SharedSubtypeVT : TyVarCtx → LftCtx → Value → BC.Value → Prop where
  /-- SharedSubtype-Literal -/
  | lit : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value} {lv : Literal},
      v = .lit lv →
      τ = lv.toType →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-Var -/
  | var : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {name : String} {v_inner : Value},
      v = .var name v_inner →
      τ = .var name →
      Δ.Contains name →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-Tuple -/
  | tuple : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {vs : List Value} {τs : List BC.Value},
      v = .tuple vs →
      τ = .tuple τs →
      (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length),
        SharedSubtypeVT Δ Γ vs[i] τs[i]) →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-MutableBorrow -/
  | mutBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ'_p τ'_c : BC.Value} {v_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ (some α₀) β →
      BC.Compat τ_p τ'_p →
      SharedSubtypeVT Δ Γ v_c τ'_c →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value}
      {v_inner : Option Value},
      v = .deadMutBorrow α τ_p τ_c v_inner →
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      BC.Compat τ_p τ'_p →
      BC.SharedSubtype Δ.toBC Γ τ_c τ'_c →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-DeadMutableBorrow-Skip -/
  | deadMutBorrowSkip : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ_p τ_c : BC.Value} {v_inner : Value},
      v = .deadMutBorrow α τ_p τ_c (some v_inner) →
      SharedSubtypeVT Δ Γ v_inner τ →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-SharedBorrow (uses the borrow's stored initial view `τ₀`, not a
      loan lookup). -/
  | shrBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α β : Option Lifetime} {τ_b τ' : BC.Value},
      v = .shrBorrow ℓ P α₀ τ₀ α τ_b →
      τ = .shrBorrow β τ' →
      LftGe Γ (some α₀) β →
      BC.SharedSubtype Δ.toBC Γ τ₀ τ' →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α β : Option Lifetime} {τ_b τ' : BC.Value}
      {v_inner : Option Value},
      v = .deadShrBorrow α τ_b v_inner →
      τ = .shrBorrow β τ' →
      LftGe Γ α β →
      BC.SharedSubtype Δ.toBC Γ τ_b τ' →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-DeadSharedBorrow-Skip -/
  | deadShrBorrowSkip : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ_b : BC.Value} {v_inner : Value},
      v = .deadShrBorrow α τ_b (some v_inner) →
      SharedSubtypeVT Δ Γ v_inner τ →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-MutableLoan -/
  | mutLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α₀ α : Lifetime} {β : Option Lifetime}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan ℓ α₀ α τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.SharedSubtype Δ.toBC Γ (.mutLoan β τ_view) τ →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α₀ α : Lifetime} {β : Option Lifetime} {v_inner : Value}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.SharedSubtype Δ.toBC Γ (.mutLoan β τ_view) τ →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-FakeMutableLoan -/
  | fakeMutLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .fakeMutLoan α v_inner →
      τ = .mutLoan β τ' →
      LftLe Γ α β →
      SharedSubtypeVT Δ Γ v_inner τ' →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-VirtualMutableLoan-Skip -/
  | virtualMutLoanSkip : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α₀ α : Lifetime} {v_inner : Value}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      SharedSubtypeVT Δ Γ v_inner τ →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-FakeMutableLoan-Skip -/
  | fakeMutLoanSkip : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {v_inner : Value},
      v = .fakeMutLoan α v_inner →
      SharedSubtypeVT Δ Γ v_inner τ →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-SharedLoan (the lifetimes of the shared loans are unconstrained) -/
  | shrLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .shrLoan ℓ α v_inner →
      τ = .shrLoan β τ' →
      SharedSubtypeVT Δ Γ v_inner τ' →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-Box -/
  | box : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ' : BC.Value},
      v = .box v_inner →
      τ = .box τ' →
      SharedSubtypeVT Δ Γ v_inner τ' →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-Bot-Bot -/
  | botBot : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {v_inner : Option Value} {τ₀ τ_b : BC.Value},
      v = .bot v_inner τ₀ →
      τ = .bot τ_b →
      BC.Compat τ₀ τ_b →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-Bot-Enter -/
  | botEnter : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ₀ : BC.Value},
      v = .bot (some v_inner) τ₀ →
      SharedSubtypeVT Δ Γ v_inner τ →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-Bot -/
  | bot : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {τ_b : BC.Value},
      τ = .bot τ_b →
      CompatType v τ_b →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-SharedLoan-Left -/
  | shrLoanLeft : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α : Option Lifetime} {v_inner : Value},
      v = .shrLoan ℓ α v_inner →
      SharedSubtypeVT Δ Γ v_inner τ →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ' : BC.Value},
      τ = .mutLoan α τ' →
      SharedSubtypeVT Δ (Γ.kill α) v τ' →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-SharedLoan-Right (no dead premise) -/
  | shrLoanRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ' : BC.Value},
      τ = .shrLoan α τ' →
      SharedSubtypeVT Δ Γ v τ' →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ_p τ_c : BC.Value},
      τ = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      CompatType v (.mutBorrow α τ_p τ_c) →
      SharedSubtypeVT Δ Γ v τ
  /-- SharedSubtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
      {α : Option Lifetime} {τ_b : BC.Value},
      τ = .shrBorrow α τ_b →
      LftDead Γ α →
      CompatType v (.shrBorrow α τ_b) →
      SharedSubtypeVT Δ Γ v τ

/-- Loan set used at step `i` of `subtypedValSequence`.
    This explicit form lets the mutually inductive subtyping rule state the
    same accumulating-freshness condition without a forward reference. -/
def accumulatedLoanSet (Λ : Finset LoanId) (vs : List Value)
    (i : Nat) : Finset LoanId :=
  (vs.take i).foldl (fun loans v => loans ∪ v.loanSet) Λ

mutual

/-- Explicit subtyping/retargeting between LLBC^α values, `Γ, Λ ⊢ v ≤ v'`. This judgement is
    environment-free apart from the lifetime context `Γ` and the set `Λ` of loan identifiers
    already in use; rules which introduce a shared loan require freshness with respect to
    both `Λ` and the source value. -/
@[rules "LLBCα subtyping rules", "Subtype", typst "jsubv" [true, true, true, true, true]]
inductive Subtype : TyVarCtx → LftCtx → Finset LoanId → Value → Value → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value},
      v = v' →
      Subtype Δ Γ Λ v v'
  /-- Subtype-Trans -/
  | transRule : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
      {v₀ v₁ v₂ : Value},
      Subtype Δ Γ Λ v₀ v₁ →
      Subtype Δ Γ (Λ ∪ v₀.loanSet) v₁ v₂ →
      Subtype Δ Γ Λ v₀ v₂
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ'_p : BC.Value} {v_c v'_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p v_c →
      v' = .mutBorrow ℓ α₀ β τ'_p v'_c →
      LftGe Γ α β →
      BC.Subtype Δ.toBC Γ τ'_p τ_p →
      Subtype Δ Γ (insert ℓ Λ) v_c v'_c →
      Subtype Δ Γ Λ v v'
  /-- Subtype-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value}
      {v_inner : Option Value},
      v = .deadMutBorrow α τ_p τ_c v_inner →
      v' = .deadMutBorrow β τ'_p τ'_c v_inner →
      LftGe Γ α β →
      BC.Subtype Δ.toBC Γ τ'_p τ_p →
      BC.Subtype Δ.toBC Γ τ_c τ'_c →
      Subtype Δ Γ Λ v v'
  /-- Subtype-SharedBorrow -/
  | shrBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α β : Option Lifetime} {τ τ' : BC.Value},
      v = .shrBorrow ℓ P α₀ τ₀ α τ →
      v' = .shrBorrow ℓ P α₀ τ₀ β τ' →
      LftGe Γ α β →
      BC.SharedSubtype Δ.toBC Γ τ τ' →
      Subtype Δ Γ Λ v v'
  /-- Subtype-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {α β : Option Lifetime} {τ τ' : BC.Value}
      {v_inner : Option Value},
      v = .deadShrBorrow α τ v_inner →
      v' = .deadShrBorrow β τ' v_inner →
      LftGe Γ α β →
      BC.SharedSubtype Δ.toBC Γ τ τ' →
      Subtype Δ Γ Λ v v'
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {α₀ α β : Lifetime}
      {τ_f : BC.Value} {τ_seq τ'_seq : List BC.Value},
      v = .mutLoan ℓ α₀ α τ_f τ_seq →
      v' = .mutLoan ℓ α₀ β τ_f τ'_seq →
      LftLe Γ (some α) (some β) →
      List.IsPrefix τ_seq τ'_seq →
      subtypeSequence Δ Γ τ_f τ'_seq →
      Subtype Δ Γ Λ v v'
  /-- Subtype-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α₀ α β : Lifetime}
      {τ_f τ_v : BC.Value} {τ_seq τ'_seq : List BC.Value},
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      v' = .virtualMutLoan α₀ β v'_inner τ_f τ'_seq →
      LftLe Γ (some α) (some β) →
      List.IsPrefix τ_seq τ'_seq →
      Subtype Δ Γ Λ v_inner v'_inner →
      subtypeSequence Δ Γ τ_f τ'_seq →
      ToBC v'_inner τ_v →
      BC.Subtype Δ.toBC (Γ.kill (some α₀)) τ_v τ_f →
      Forgettable Δ Γ (some α₀) true v'_inner →
      Subtype Δ Γ Λ v v'
  /-- Subtype-FakeMutableLoan -/
  | fakeMutLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α β : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      v' = .fakeMutLoan β v'_inner →
      LftLe Γ α β →
      Subtype Δ Γ Λ v_inner v'_inner →
      Subtype Δ Γ Λ v v'
  /-- Subtype-VirtualMutableLoan-Dead-Left -/
  | virtualMutLoanDeadLeft : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner : Value} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value} (vl : List Value),
      v = .virtualMutLoan α₀ α v_inner τ_f τ_seq →
      LftDead Γ (some α) →
      (hlen : vl.length = (τ_f :: τ_seq).length + 1) →
      vl[0] = v_inner →
      vl[(τ_f :: τ_seq).length] = v' →
      (∀ i (hi : i < (τ_f :: τ_seq).length),
        Subtype Δ Γ (accumulatedLoanSet Λ vl i) vl[i] vl[i + 1]) →
      (∀ i (hi : i < (τ_f :: τ_seq).length),
        ToBC vl[i + 1] (τ_f :: τ_seq)[i]) →
      Subtype Δ Γ Λ v v'
  /-- Subtype-FakeMutableLoan-Dead-Left -/
  | fakeMutLoanDeadLeft : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner : Value} {α : Option Lifetime},
      v = .fakeMutLoan α v_inner →
      LftDead Γ α →
      Subtype Δ Γ Λ v_inner v' →
      Subtype Δ Γ Λ v v'
  /-- Subtype-SharedLoan -/
  | shrLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {ℓ : LoanId} {α β : Option Lifetime},
      v = .shrLoan ℓ α v_inner →
      v' = .shrLoan ℓ β v'_inner →
      LftLe Γ α β →
      Subtype Δ Γ (insert ℓ Λ) v_inner v'_inner →
      Subtype Δ Γ Λ v v'
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner : Value} {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan ℓ α v_inner →
      LftDead Γ α →
      Subtype Δ Γ (insert ℓ Λ) v_inner v' →
      Subtype Δ Γ Λ v v'
  /-- Subtype-Box -/
  | box : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId} {v v' v_inner v'_inner : Value},
      v = .box v_inner →
      v' = .box v'_inner →
      Subtype Δ Γ Λ v_inner v'_inner →
      Subtype Δ Γ Λ v v'
  /-- Subtype-Tuple -/
  | tuple : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' : Value} {vs vs' : List Value},
      v = .tuple vs →
      v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length),
        Subtype Δ Γ
          ((Λ ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
            (Value.tuple (vs'.take i)).loanSet)
          vs[i]
          vs'[i]) →
      Subtype Δ Γ Λ v v'
  /-- Subtype-Bot -/
  | bot : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {τ_b : BC.Value},
      v = v_inner →
      v' = .bot (some v'_inner) τ_b →
      Subtype Δ Γ Λ v_inner v'_inner →
      Forgettable Δ Γ none false v'_inner →
      CompatType v'_inner τ_b →
      Subtype Δ Γ Λ v v'
  /-- Subtype-Bot-Bot-Empty -/
  | botBotEmpty : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
      {τ τ_b : BC.Value},
      v = .bot none τ →
      v' = .bot none τ_b →
      BC.Compat τ τ_b →
      Subtype Δ Γ Λ v v'
  /-- Subtype-Bot-Bot-Value -/
  | botBotValue : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner w_inner : Value} {τ τ' : BC.Value},
      v = .bot (some v_inner) τ →
      v' = .bot (some w_inner) τ' →
      BC.Compat τ τ' →
      Subtype Δ Γ Λ v_inner w_inner →
      Forgettable Δ Γ none false w_inner →
      CompatType w_inner τ' →
      Subtype Δ Γ Λ v v'
  /-- Subtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' : Value} {α : Option Lifetime} {τ_p τ_c : BC.Value},
      v' = .deadMutBorrow α τ_p τ_c (some v) →
      LftDead Γ α →
      Forgettable Δ Γ none false v →
      BC.Compat τ_p τ_c →
      CompatType v (.mutBorrow α τ_p τ_c) →
      Subtype Δ Γ Λ v v'
  /-- Subtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' : Value} {α : Option Lifetime} {τ : BC.Value},
      v' = .deadShrBorrow α τ (some v) →
      LftDead Γ α →
      Forgettable Δ Γ none false v →
      CompatType v (.shrBorrow α τ) →
      Subtype Δ Γ Λ v v'
  /-- Subtype-VirtualMutableLoan-Right -/
  | virtualMutLoanRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α : Lifetime}
      {τ_f τ_v : BC.Value} {τ_seq : List BC.Value},
      v = v_inner →
      v' = .virtualMutLoan α α v'_inner τ_f τ_seq →
      BC.LftLive Γ α →
      Subtype Δ Γ Λ v_inner v'_inner →
      Forgettable Δ Γ (some α) true v'_inner →
      ToBC v'_inner τ_v →
      BC.Subtype Δ.toBC (Γ.kill (some α)) τ_v τ_f →
      subtypeSequence Δ Γ τ_f τ_seq →
      Subtype Δ Γ Λ v v'
  /-- Subtype-FakeMutableLoan-Right -/
  | fakeMutLoanRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α : Option Lifetime},
      v = v_inner →
      v' = .fakeMutLoan α v'_inner →
      Subtype Δ Γ Λ v_inner v'_inner →
      Subtype Δ Γ Λ v v'
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {ℓ : LoanId} {α : Option Lifetime},
      v = v_inner →
      v' = .shrLoan ℓ α v'_inner →
      ℓ ∉ Λ →
      ℓ ∉ v.loanSet →
      Subtype Δ Γ (insert ℓ Λ) v_inner v'_inner →
      Subtype Δ Γ Λ v v'

/-- Forgettability of an LLBC^α value, `Γ, α? ⊢_inside v ≤ ⊥`. The structural judgement
    mirrors BC forgettability: `α?` is the most recent mutable-borrow lifetime being tracked
    and `inside` records whether the current position is inside a mutable borrow. It has no
    environment parameter and performs no loan lookup. -/
@[rules "LLBCα forgettability rules", "Forgettable", typst "jforgetv" [true, true, true, true, true]]
inductive Forgettable :
    TyVarCtx → LftCtx → Option Lifetime → Bool → Value → Prop where
  /-- Forgettable-Var -/
  | var : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime}
      {inside : Bool} {v v_inner : Value} {name : String},
      v = .var name v_inner →
      TyVarForget Δ name →
      Forgettable Δ Γ α inside v
  /-- Forgettable-Literal -/
  | lit : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {lv : Literal},
      v = .lit lv →
      Forgettable Δ Γ α inside v
  /-- Forgettable-Tuple -/
  | tuple : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {vs : List Value},
      v = .tuple vs →
      (∀ i (hi : i < vs.length),
        Forgettable Δ Γ α inside vs[i]) →
      Forgettable Δ Γ α inside v
  /-- Forgettable-MutableBorrow: the structural counterpart of the canonical BC rule. -/
  | mutBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v v_c : Value} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_p τ_c : BC.Value},
      v = .mutBorrow ℓ β₀ β τ_p v_c →
      ToBC v_c τ_c →
      BC.Subtype Δ.toBC (Γ.kill β) τ_c τ_p →
      Forgettable Δ Γ β true v_c →
      Forgettable Δ Γ α inside v
  /-- Forgettable-MutableBorrow-Endable -/
  | mutBorrowEndable : ∀
      {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v v_c : Value} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_p τ_c : BC.Value},
      v = .mutBorrow ℓ β₀ β τ_p v_c →
      ToBC v_c τ_c →
      BC.Subtype Δ.toBC Γ τ_c τ_p →
      Forgettable Δ Γ α inside v
  /-- Forgettable-DeadMutableBorrow -/
  | deadMutBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {β : Option Lifetime} {τ_p τ_c : BC.Value}
      {v_inner : Option Value},
      v = .deadMutBorrow β τ_p τ_c v_inner →
      BC.Forgettable Δ.toBC Γ α inside (.mutBorrow β τ_p τ_c) →
      Forgettable Δ Γ α inside v
  /-- Forgettable-MutableLoan -/
  | mutLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {ℓ : LoanId} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .mutLoan ℓ β₀ β τ_f τ_seq →
      BC.Forgettable Δ.toBC Γ α inside
        (.mutLoan (some β) (latestFuture τ_f τ_seq)) →
      Forgettable Δ Γ α inside v
  /-- Forgettable-VirtualMutableLoan -/
  | virtualMutLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v v_inner : Value} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      v = .virtualMutLoan β₀ β v_inner τ_f τ_seq →
      BC.Forgettable Δ.toBC Γ α inside
        (.mutLoan (some β) (latestFuture τ_f τ_seq)) →
      Forgettable Δ Γ α inside v_inner →
      Forgettable Δ Γ α inside v
  /-- Forgettable-FakeMutableLoan -/
  | fakeMutLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v v_inner : Value} {β : Option Lifetime},
      v = .fakeMutLoan β v_inner →
      (inside = true ∨ LftDead Γ β) →
      Forgettable Δ Γ α inside v_inner →
      Forgettable Δ Γ α inside v
  /-- Forgettable-SharedLoan -/
  | shrLoan : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v v_inner : Value} {ℓ : LoanId} {β : Option Lifetime},
      v = .shrLoan ℓ β v_inner →
      (inside = true ∨ LftDead Γ β) →
      Forgettable Δ Γ α inside v_inner →
      Forgettable Δ Γ α inside v
  /-- Forgettable-SharedBorrow -/
  | shrBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {ℓ : LoanId} {P : Projs} {β₀ : Lifetime} {τ₀ : BC.Value}
      {β : Option Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ P β₀ τ₀ β τ →
      Forgettable Δ Γ α inside v
  /-- Forgettable-DeadSharedBorrow -/
  | deadShrBorrow : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {β : Option Lifetime} {τ : BC.Value}
      {v_inner : Option Value},
      v = .deadShrBorrow β τ v_inner →
      Forgettable Δ Γ α inside v
  /-- Forgettable-Box -/
  | box : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v v_inner : Value},
      v = .box v_inner →
      Forgettable Δ Γ α inside v_inner →
      Forgettable Δ Γ α inside v
  /-- Forgettable-Bottom -/
  | bot : ∀ {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value} {v_inner : Option Value} {τ : BC.Value},
      v = .bot v_inner τ →
      Forgettable Δ Γ α inside v

end

/-- Successive subtyping steps whose targets realize the stored BC future
    views, ending at `v_f`. -/
@[typst "psubtyped_val_sequence" [true, true, true, true, true, true] false]
def subtypedValSequence (Δ : TyVarCtx) (Γ : LftCtx) (Λ : Finset LoanId)
    (v : Value) : List BC.Value → Value → Prop
  | [], v_f => v = v_f
  | τ :: τ_seq, v_f =>
      ∃ v', Subtype Δ Γ Λ v v' ∧ ToBC v' τ ∧
        subtypedValSequence Δ Γ (Λ ∪ v.loanSet) v' τ_seq v_f

/-- Typing of an LLBC^α value as a BC type: exact conversion followed by
    ordinary BC subtyping. -/
@[typst "phas_type" [true, true, true, true]]
def HasType (Δ : TyVarCtx) (Γ : LftCtx)
    (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ', ToBC v τ' ∧ BC.Subtype Δ.toBC Γ τ' τ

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
attribute [docRule "Var"] Forgettable.var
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
attribute [docRule "Var"] SharedSubtypeVT.var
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
attribute [docRule "SharedLoan-Right"] SharedSubtypeVT.shrLoanRight
attribute [docRule "MutableBorrow-Dead-Right"] SharedSubtypeVT.mutBorrowDeadRight
attribute [docRule "SharedBorrow-Dead-Right"] SharedSubtypeVT.shrBorrowDeadRight

end BorrowCheck.LLBCA
