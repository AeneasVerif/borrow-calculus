import Mathlib.Data.Finset.Basic
import BorrowCheck.LLBCA.Path
import BorrowCheck.LLBCA.Compatibility
import BorrowCheck.LLBCA.ToBC
import BorrowCheck.BC.Proofs.Subtyping
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftDead LftGe LftLe)

/-- Almost-equal shared subtyping on BC types, used only by the LLBC^α proofs. The types
    are structurally equal except that exposed shared loans may have longer lifetimes on
    the right. There is deliberately no shared-borrow congruence rule. -/
@[rules "Almost-equal shared subtyping rules", "EqSharedSubtype"]
inductive EqSharedSubtype : LftCtx → BC.Value → BC.Value → Prop where
  | refl : ∀ {Γ : LftCtx} {v₀ v₁ : BC.Value},
      v₀ = v₁ →
      EqSharedSubtype Γ v₀ v₁
  | mutBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : BC.Value}
      {α : Lifetime} {τ_p τ_c τ'_c : BC.Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow α τ_p τ'_c →
      EqSharedSubtype Γ τ_c τ'_c →
      EqSharedSubtype Γ v₀ v₁
  | mutLoan : ∀ {Γ : LftCtx} {v₀ v₁ : BC.Value}
      {α : Lifetime} {τ τ' : BC.Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan α τ' →
      EqSharedSubtype Γ τ τ' →
      EqSharedSubtype Γ v₀ v₁
  | shrLoan : ∀ {Γ : LftCtx} {v₀ v₁ : BC.Value}
      {α β : Lifetime} {τ τ' : BC.Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      EqSharedSubtype Γ τ τ' →
      EqSharedSubtype Γ v₀ v₁
  | shrLoanRight : ∀ {Γ : LftCtx} {v₀ v₁ : BC.Value}
      {α : Lifetime} {τ τ' : BC.Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      EqSharedSubtype Γ τ τ' →
      EqSharedSubtype Γ v₀ v₁
  | box : ∀ {Γ : LftCtx} {v₀ v₁ τ τ' : BC.Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      EqSharedSubtype Γ τ τ' →
      EqSharedSubtype Γ v₀ v₁
  | pair : ∀ {Γ : LftCtx} {v₀ v₁ τ₁ τ₂ τ'₁ τ'₂ : BC.Value},
      v₀ = .pair τ₁ τ₂ →
      v₁ = .pair τ'₁ τ'₂ →
      EqSharedSubtype Γ τ₁ τ'₁ →
      EqSharedSubtype Γ τ₂ τ'₂ →
      EqSharedSubtype Γ v₀ v₁
  | bot : ∀ {Γ : LftCtx} {v₀ v₁ τ τ' : BC.Value},
      v₀ = .bot τ →
      v₁ = .bot τ' →
      EqSharedSubtype Γ τ τ' →
      EqSharedSubtype Γ v₀ v₁

def Value.PartialMutBorrowLinked
    (Γ : LftCtx) (Ω : Env) (v : Value) : Prop :=
  ∀ {Q : BC.PathElems} {ℓ : LoanId} {β : Lifetime}
    {τ_p : BC.Value} {v_c : Value},
    Read v Q (.mutBorrow ℓ β τ_p v_c) →
    ∃ (π_l : BC.Path) (α_s α : Lifetime)
      (τ_s τ_f : BC.Value),
      EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f) ∧
      BC.LftLe Γ β α_s

def PartialSubtypeVT
    (Γ : LftCtx) (_Ω : Env) (v : Value) (τ : BC.Value) : Prop :=
  BC.PartialSubtype Γ v.toBC τ

inductive PartialForgettable :
    LftCtx → Env → Option Lifetime → Value → Prop where
  | lit : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v : Value} {lv : Literal},
      v = .lit lv →
      PartialForgettable Γ Ω track v
  | pair : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v v₀ v₁ : Value},
      v = .pair v₀ v₁ →
      PartialForgettable Γ Ω track v₀ →
      PartialForgettable Γ Ω track v₁ →
      PartialForgettable Γ Ω track v
  | mutLoan : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v : Value}
      {ℓ : LoanId} {α_s α : Lifetime} {τ_s τ_f : BC.Value},
      v = .mutLoan ℓ α_s α τ_s τ_f →
      BC.Forgettable Γ track (.mutLoan α τ_f) →
      PartialForgettable Γ Ω track v
  | mutBorrow : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v : Value}
      {ℓ : LoanId} {α_s α β : Lifetime}
      {τ_s τ_f τ_p : BC.Value} {v_c : Value} {π : BC.Path},
      v = .mutBorrow ℓ β τ_p v_c →
      EnvRead Ω π (.mutLoan ℓ α_s α τ_s τ_f) →
      PartialSubtypeVT (Γ.kill α) Ω v_c τ_f →
      PartialForgettable Γ Ω (some β) v_c →
      PartialForgettable Γ Ω track v
  | virtualMutLoanOuter : ∀ {Γ : LftCtx} {Ω : Env}
      {v v_inner : Value}
      {α_s α : Lifetime} {τ_s τ_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      BC.Forgettable Γ none (.mutLoan α τ_f) →
      PartialForgettable Γ Ω none v_inner →
      PartialForgettable Γ Ω none v
  | virtualMutLoanInner : ∀ {Γ : LftCtx} {Ω : Env}
      {v v_inner : Value} {α_s α β : Lifetime}
      {τ_s τ_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      BC.Forgettable Γ (some β) (.mutLoan α τ_f) →
      PartialForgettable Γ Ω (some β) v_inner →
      PartialForgettable Γ Ω (some β) v
  | shrLoan : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v v_inner : Value}
      {ℓ : LoanId} {α : Lifetime},
      v = .shrLoan ℓ α v_inner →
      BC.Forgettable Γ track (.shrLoan α v_inner.toBC) →
      PartialForgettable Γ Ω track v_inner →
      PartialForgettable Γ Ω track v
  | shrBorrow : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v : Value}
      {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ P α τ →
      PartialForgettable Γ Ω track v
  | box : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v v_inner : Value},
      v = .box v_inner →
      PartialForgettable Γ Ω track v_inner →
      PartialForgettable Γ Ω track v
  | botNone : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v : Value} {τ : BC.Value},
      v = .bot none τ →
      PartialForgettable Γ Ω track v
  | botSome : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v v_inner : Value} {τ : BC.Value},
      v = .bot (some v_inner) τ →
      PartialForgettable Γ Ω track v_inner →
      PartialForgettable Γ Ω track v

inductive PartialSubtype :
    LftCtx → Env → Finset LoanId → Value → Value → Prop where
  | refl : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' : Value},
      v = v' →
      PartialSubtype Γ Ω Λ v v'
  | mutBorrow : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_c v'_c : Value} {ℓ : LoanId}
      {α_s α β β' : Lifetime}
      {τ_s τ_f τ_p τ'_p : BC.Value} {π : BC.Path},
      v = .mutBorrow ℓ β τ_p v_c →
      v' = .mutBorrow ℓ β' τ'_p v'_c →
      EnvRead Ω π (.mutLoan ℓ α_s α τ_s τ_f) →
      LftGe Γ β β' →
      PartialSubtype Γ Ω Λ v_c v'_c →
      PartialSubtype Γ Ω Λ v v'
  | shrBorrow : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' : Value} {ℓ : LoanId} {P : Projs}
      {α β : Lifetime} {τ τ' : BC.Value},
      v = .shrBorrow ℓ P α τ →
      v' = .shrBorrow ℓ P β τ' →
      LftGe Γ α β →
      BC.SharedSubtype Γ τ τ' →
      PartialSubtype Γ Ω Λ v v'
  | mutLoan : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' : Value} {ℓ : LoanId} {α_s α β : Lifetime}
      {τ_s τ'_s τ_f τ'_f : BC.Value},
      v = .mutLoan ℓ α_s α τ_s τ_f →
      v' = .mutLoan ℓ α_s β τ'_s τ'_f →
      LftLe Γ α β →
      EqSharedSubtype Γ τ_s τ'_s →
      BC.Subtype Γ τ'_s τ'_f →
      BC.Subtype Γ τ_f τ'_f →
      PartialSubtype Γ Ω Λ v v'
  | virtualMutLoan : ∀ {Γ : LftCtx} {Ω : Env}
      {Λ : Finset LoanId} {v v' v_inner v'_inner : Value}
      {α_s α β : Lifetime} {τ_s τ'_s τ_f τ'_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      v' = .virtualMutLoan α_s β v'_inner τ'_s τ'_f →
      LftLe Γ α β →
      EqSharedSubtype Γ τ_s τ'_s →
      BC.Subtype Γ τ'_s τ'_f →
      BC.SharedSubtype Γ τ'_s τ'_f →
      BC.Subtype Γ τ_f τ'_f →
      PartialSubtype Γ Ω Λ v_inner v'_inner →
      PartialSubtypeVT Γ Ω v'_inner τ'_f →
      PartialSubtype Γ Ω Λ v v'
  | shrLoan : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value}
      {ℓ : LoanId} {α β : Lifetime},
      v = .shrLoan ℓ α v_inner →
      v' = .shrLoan ℓ β v'_inner →
      LftLe Γ α β →
      PartialSubtype Γ Ω Λ v_inner v'_inner →
      PartialSubtype Γ Ω Λ v v'
  | box : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value},
      v = .box v_inner →
      v' = .box v'_inner →
      PartialSubtype Γ Ω Λ v_inner v'_inner →
      PartialSubtype Γ Ω Λ v v'
  | pair : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v₀ v₁ v'₀ v'₁ : Value},
      v = .pair v₀ v₁ →
      v' = .pair v'₀ v'₁ →
      PartialSubtype Γ Ω Λ v₀ v'₀ →
      PartialSubtype Γ Ω (Λ ∪ v'₀.loanSet) v₁ v'₁ →
      PartialSubtype Γ Ω Λ v v'
  | bot : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {τ τ' : BC.Value},
      v = v_inner →
      v' = .bot (some v'_inner) τ →
      PartialSubtype Γ Ω Λ v_inner v'_inner →
      PartialForgettable Γ Ω none v'_inner →
      ToBC v'_inner τ' →
      BC.Compat τ' τ →
      PartialSubtype Γ Ω Λ v v'
  | botBotEmpty : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' : Value} {τ τ_b : BC.Value},
      v = .bot none τ →
      v' = .bot none τ_b →
      BC.Compat τ τ_b →
      PartialSubtype Γ Ω Λ v v'
  | botBotSameValue : ∀ {Γ : LftCtx} {Ω : Env}
      {Λ : Finset LoanId} {v v' v_inner : Value}
      {τ τ_b τ_v : BC.Value},
      v = .bot (some v_inner) τ →
      v' = .bot (some v_inner) τ_b →
      BC.Compat τ τ_b →
      ToBC v_inner τ_v →
      BC.Compat τ_v τ_b →
      PartialSubtype Γ Ω Λ v v'
  | botBotValue : ∀ {Γ : LftCtx} {Ω : Env}
      {Λ : Finset LoanId} {v v' v_inner w_inner : Value}
      {τ τ_b τ_w : BC.Value},
      v = .bot (some v_inner) τ →
      v' = .bot (some w_inner) τ_b →
      BC.Compat τ τ_b →
      PartialSubtype Γ Ω Λ v_inner w_inner →
      PartialForgettable Γ Ω none w_inner →
      ToBC w_inner τ_w →
      BC.Compat τ_w τ_b →
      PartialSubtype Γ Ω Λ v v'
  | mutLoanRight : ∀ {Γ : LftCtx} {Ω : Env}
      {Λ : Finset LoanId} {v v' v_inner v'_inner : Value}
      {α_s α : Lifetime} {τ_s τ_f : BC.Value},
      v = v_inner →
      v' = .virtualMutLoan α_s α v'_inner τ_s τ_f →
      LftLe Γ α_s α →
      BC.Subtype Γ τ_s τ_f →
      BC.SharedSubtype Γ τ_s τ_f →
      PartialSubtype Γ Ω Λ v_inner v'_inner →
      PartialSubtypeVT Γ Ω v'_inner τ_f →
      PartialForgettable Γ Ω (some α) v_inner →
      PartialSubtype Γ Ω Λ v v'
  | shrLoanRight : ∀ {Γ : LftCtx} {Ω : Env}
      {Λ : Finset LoanId} {v v' v_inner v'_inner : Value}
      {ℓ : LoanId} {α : Lifetime},
      v = v_inner →
      v' = .shrLoan ℓ α v'_inner →
      ℓ ∉ Λ →
      PartialSubtype Γ Ω (insert ℓ Λ) v_inner v'_inner →
      PartialSubtype Γ Ω Λ v v'

/-- Environment-indexed shared subtyping from an LLBC^α value to a BC type. Shared borrows
    follow their matching shared loan instead of converting the borrow annotation directly. -/
inductive SharedSubtypeVT : LftCtx → Env → Value → BC.Value → Prop where
  | lit : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {lv : Literal} {τ_lit : BC.Value},
      v = .lit lv →
      τ = τ_lit →
      τ_lit = lv.toType →
      SharedSubtypeVT Γ Ω v τ
  | pair : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {v₁ v₂ : Value} {τ₁ τ₂ : BC.Value},
      v = .pair v₁ v₂ →
      τ = .pair τ₁ τ₂ →
      SharedSubtypeVT Γ Ω v₁ τ₁ →
      SharedSubtypeVT Γ Ω v₂ τ₂ →
      SharedSubtypeVT Γ Ω v τ
  | mutBorrow : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α_s α β γ : Lifetime} {τ_s τ_f τ_p τ'_p τ'_c : BC.Value}
      {v_c : Value} {π : BC.Path},
      v = .mutBorrow ℓ β τ_p v_c →
      τ = .mutBorrow γ τ'_p τ'_c →
      EnvRead Ω π (.mutLoan ℓ α_s α τ_s τ_f) →
      LftGe Γ α_s γ →
      BC.Compat τ_p τ'_p →
      SharedSubtypeVT Γ Ω v_c τ'_c →
      SharedSubtypeVT Γ Ω v τ
  | shrBorrow : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {P : Projs} {α α' β : Lifetime}
      {τ_b τ' : BC.Value} {π π' : BC.Path} {v_l v' : Value},
      v = .shrBorrow ℓ P α τ_b →
      τ = .shrBorrow β τ' →
      EnvRead Ω π (.shrLoan ℓ α' v_l) →
      PlaceEval Γ Ω π v_l P (.deref β) v' π' →
      SharedSubtypeVT Γ Ω v' τ' →
      LftGe Γ α' β →
      SharedSubtypeVT Γ Ω v τ
  | mutLoan : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α_s α β : Lifetime} {τ_s τ_f τ' : BC.Value},
      v = .mutLoan ℓ α_s α τ_s τ_f →
      τ = .mutLoan β τ' →
      LftLe Γ α_s β →
      BC.SharedSubtype Γ τ_s τ' →
      SharedSubtypeVT Γ Ω v τ
  | virtualMutLoan : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {α_s α β : Lifetime} {v_inner : Value} {τ_s τ_f τ' : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      τ = .mutLoan β τ' →
      LftLe Γ α_s β →
      BC.SharedSubtype Γ τ_s τ' →
      SharedSubtypeVT Γ Ω v τ
  | virtualMutLoanSkip : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {α_s α : Lifetime} {v_inner : Value} {τ_s τ_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      SharedSubtypeVT Γ Ω v_inner τ →
      SharedSubtypeVT Γ Ω v τ
  | virtualMutLoanDeadLeft : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value} {α_s α : Lifetime}
      {v_inner : Value} {τ_s τ_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      LftDead Γ α_s →
      BC.SharedSubtype Γ τ_s τ →
      SharedSubtypeVT Γ Ω v τ
  | shrLoan : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α β : Lifetime} {v_inner : Value} {τ' : BC.Value},
      v = .shrLoan ℓ α v_inner →
      τ = .shrLoan β τ' →
      LftGe Γ α β →
      SharedSubtypeVT Γ Ω v_inner τ' →
      SharedSubtypeVT Γ Ω v τ
  | box : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ' : BC.Value},
      v = .box v_inner →
      τ = .box τ' →
      SharedSubtypeVT Γ Ω v_inner τ' →
      SharedSubtypeVT Γ Ω v τ
  | botBot : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {v_inner : Option Value} {τ₀ τ_b : BC.Value},
      v = .bot v_inner τ₀ →
      τ = .bot τ_b →
      BC.Compat τ₀ τ_b →
      SharedSubtypeVT Γ Ω v τ
  | botEnter : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {v_inner : Value} {τ₀ : BC.Value},
      v = .bot (some v_inner) τ₀ →
      SharedSubtypeVT Γ Ω v_inner τ →
      SharedSubtypeVT Γ Ω v τ
  | bot : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {τ_v τ_b : BC.Value},
      τ = .bot τ_b →
      SharedSubtypeVT Γ Ω v τ_v →
      BC.Compat τ_v τ_b →
      SharedSubtypeVT Γ Ω v τ
  | mutBorrowDeadRight : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value} {α : Lifetime}
      {τ₀ τ_p τ_c : BC.Value},
      τ = .mutBorrow α τ_p τ_c →
      SharedSubtypeVT Γ Ω v τ₀ →
      LftDead Γ α →
      BC.Compat τ₀ (.mutBorrow α τ_p τ_c) →
      SharedSubtypeVT Γ Ω v τ
  | shrBorrowDeadRight : ∀ {Γ : LftCtx} {Ω : Env}
      {v : Value} {τ : BC.Value} {α : Lifetime} {τ₀ τ_b : BC.Value},
      τ = .shrBorrow α τ_b →
      SharedSubtypeVT Γ Ω v τ₀ →
      LftDead Γ α →
      BC.Compat τ₀ (.shrBorrow α τ_b) →
      SharedSubtypeVT Γ Ω v τ
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α_s α : Lifetime} {τ_s τ_f : BC.Value},
      v = .mutLoan ℓ α_s α τ_s τ_f →
      LftDead Γ α_s →
      BC.SharedSubtype Γ τ_s τ →
      SharedSubtypeVT Γ Ω v τ
  | shrLoanLeft : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {ℓ : LoanId} {α : Lifetime} {v_inner : Value},
      v = .shrLoan ℓ α v_inner →
      SharedSubtypeVT Γ Ω v_inner τ →
      SharedSubtypeVT Γ Ω v τ
  | mutLoanRight : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {α : Lifetime} {τ' : BC.Value},
      τ = .mutLoan α τ' →
      SharedSubtypeVT Γ Ω v τ' →
      SharedSubtypeVT Γ Ω v τ
  | shrLoanDeadRight : ∀ {Γ : LftCtx} {Ω : Env} {v : Value} {τ : BC.Value}
      {α : Lifetime} {τ' : BC.Value},
      τ = .shrLoan α τ' →
      LftDead Γ α →
      SharedSubtypeVT Γ Ω v τ' →
      SharedSubtypeVT Γ Ω v τ

attribute [aesop safe]
  SharedSubtypeVT.lit SharedSubtypeVT.pair
  SharedSubtypeVT.mutBorrow
  SharedSubtypeVT.shrBorrow SharedSubtypeVT.mutLoan
  SharedSubtypeVT.virtualMutLoan SharedSubtypeVT.virtualMutLoanSkip
  SharedSubtypeVT.virtualMutLoanDeadLeft
  SharedSubtypeVT.shrLoan SharedSubtypeVT.box SharedSubtypeVT.botBot
  SharedSubtypeVT.botEnter SharedSubtypeVT.bot
  SharedSubtypeVT.mutBorrowDeadRight SharedSubtypeVT.shrBorrowDeadRight
  SharedSubtypeVT.mutLoanDeadLeft SharedSubtypeVT.shrLoanLeft
  SharedSubtypeVT.mutLoanRight SharedSubtypeVT.shrLoanDeadRight


mutual

/-- Explicit subtyping/retargeting between LLBC^α values. `Λ` contains loan identifiers already
    in use; rules which introduce a shared loan require freshness with respect to `Λ`. -/
@[rules "LLBCα subtyping rules", "Subtype"]
inductive Subtype : LftCtx → Env → Finset LoanId → Value → Value → Prop where
  | refl : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId} {v v' : Value},
      v = v' →
      Subtype Γ Ω Λ v v'
  | mutBorrow : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {α_s α_l α β : Lifetime} {τ_s τ_f : BC.Value}
      {π : BC.Path}
      {τ_p τ'_p : BC.Value} {v_c v'_c : Value},
      v = .mutBorrow ℓ α τ_p v_c →
      v' = .mutBorrow ℓ β τ'_p v'_c →
      EnvRead Ω π (.mutLoan ℓ α_s α_l τ_s τ_f) →
      LftGe Γ α β →
      BC.Subtype Γ τ'_p τ_p →
      Subtype Γ Ω Λ v_c v'_c →
      Subtype Γ Ω Λ v v'
  | shrBorrow : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {P : Projs} {α β : Lifetime}
      {τ τ' : BC.Value},
      v = .shrBorrow ℓ P α τ →
      v' = .shrBorrow ℓ P β τ' →
      LftGe Γ α β →
      BC.SharedSubtype Γ τ τ' →
      Subtype Γ Ω Λ v v'
  | mutLoan : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId} {v v' : Value}
      {ℓ : LoanId} {α_s α β : Lifetime}
      {τ_s τ'_s τ_f τ'_f : BC.Value},
      v = .mutLoan ℓ α_s α τ_s τ_f →
      v' = .mutLoan ℓ α_s β τ'_s τ'_f →
      LftLe Γ α β →
      EqSharedSubtype Γ τ_s τ'_s →
      BC.Subtype Γ τ'_s τ'_f →
      BC.Subtype Γ τ_f τ'_f →
      Subtype Γ Ω Λ v v'
  | virtualMutLoan : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α_s α β : Lifetime}
      {τ_s τ'_s τ_f τ'_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      v' = .virtualMutLoan α_s β v'_inner τ'_s τ'_f →
      LftLe Γ α β →
      EqSharedSubtype Γ τ_s τ'_s →
      BC.Subtype Γ τ'_s τ'_f →
      BC.SharedSubtype Γ τ'_s τ'_f →
      BC.Subtype Γ τ_f τ'_f →
      Subtype Γ Ω Λ v_inner v'_inner →
      HasType Γ Ω v'_inner τ'_f →
      Subtype Γ Ω Λ v v'
  | shrLoan : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {ℓ : LoanId} {α β : Lifetime},
      v = .shrLoan ℓ α v_inner →
      v' = .shrLoan ℓ β v'_inner →
      LftLe Γ α β →
      Subtype Γ Ω Λ v_inner v'_inner →
      Subtype Γ Ω Λ v v'
  | box : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId} {v v' v_inner v'_inner : Value},
      v = .box v_inner →
      v' = .box v'_inner →
      Subtype Γ Ω Λ v_inner v'_inner →
      Subtype Γ Ω Λ v v'
  | pair : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId} {v v' v₁ v₂ v'₁ v'₂ : Value},
      v = .pair v₁ v₂ →
      v' = .pair v'₁ v'₂ →
      Subtype Γ Ω Λ v₁ v'₁ →
      Subtype Γ Ω (Λ ∪ v'₁.loanSet) v₂ v'₂ →
      Subtype Γ Ω Λ v v'
  | bot : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {τ τ' : BC.Value},
      v = v_inner →
      v' = .bot (some v'_inner) τ →
      Subtype Γ Ω Λ v_inner v'_inner →
      Forgettable Γ Ω none v'_inner →
      ToBC v'_inner τ' →
      BC.Forgettable Γ none τ' →
      BC.Compat τ' τ →
      Subtype Γ Ω Λ v v'
  | botBotEmpty : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId} {v v' : Value}
      {τ τ_b : BC.Value},
      v = .bot none τ →
      v' = .bot none τ_b →
      BC.Compat τ τ_b →
      Subtype Γ Ω Λ v v'
  | botBotSameValue : ∀ {Γ : LftCtx} {Ω : Env}
      {Λ : Finset LoanId} {v v' v_inner : Value}
      {τ τ_b τ_v : BC.Value},
      v = .bot (some v_inner) τ →
      v' = .bot (some v_inner) τ_b →
      BC.Compat τ τ_b →
      ToBC v_inner τ_v →
      BC.Compat τ_v τ_b →
      Subtype Γ Ω Λ v v'
  | botBotValue : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_inner w_inner : Value} {τ τ_b τ_w : BC.Value},
      v = .bot (some v_inner) τ →
      v' = .bot (some w_inner) τ_b →
      BC.Compat τ τ_b →
      Subtype Γ Ω Λ v_inner w_inner →
      Forgettable Γ Ω none w_inner →
      ToBC w_inner τ_w →
      BC.Forgettable Γ none τ_w →
      BC.Compat τ_w τ_b →
      Subtype Γ Ω Λ v v'
  | mutLoanRight : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α_s α : Lifetime}
      {τ'_s τ_s τ_f : BC.Value},
      v = v_inner →
      v' = .virtualMutLoan α_s α v'_inner τ_s τ_f →
      LftLe Γ α_s α →
      Subtype Γ Ω Λ v_inner v'_inner →
      ToBC v'_inner τ'_s →
      EqSharedSubtype Γ τ'_s τ_s →
      SharedSubtypeVT Γ Ω v'_inner τ_s →
      BC.Subtype (Γ.kill α) τ_s τ_f →
      BC.SharedSubtype (Γ.kill α) τ_s τ_f →
      HasType (Γ.kill α) Ω v'_inner τ_f →
      Forgettable Γ Ω (some α) v_inner →
      Subtype Γ Ω Λ v v'
  | shrLoanRight : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {ℓ : LoanId}
      {α : Lifetime},
      v = v_inner →
      v' = .shrLoan ℓ α v'_inner →
      ℓ ∉ Λ →
      Subtype Γ Ω (insert ℓ Λ) v_inner v'_inner →
      Subtype Γ Ω Λ v v'

inductive Forgettable : LftCtx → Env → Option Lifetime → Value → Prop where
  | lit : ∀ {Γ : LftCtx} {Ω : Env} {track : Option Lifetime}
      {v : Value} {lv : Literal},
      v = .lit lv → Forgettable Γ Ω track v
  | pair : ∀ {Γ : LftCtx} {Ω : Env} {track : Option Lifetime}
      {v v₀ v₁ : Value},
      v = .pair v₀ v₁ →
      Forgettable Γ Ω track v₀ →
      Forgettable Γ Ω track v₁ →
      Forgettable Γ Ω track v
  | mutLoan : ∀ {Γ : LftCtx} {Ω : Env} {track : Option Lifetime}
      {v : Value} {ℓ : LoanId} {α_s α : Lifetime}
      {τ_s τ_f : BC.Value},
      v = .mutLoan ℓ α_s α τ_s τ_f →
      BC.Forgettable Γ track (.mutLoan α τ_f) →
      Forgettable Γ Ω track v
  | mutBorrow : ∀ {Γ : LftCtx} {Ω : Env} {track : Option Lifetime}
      {v v_c : Value} {ℓ : LoanId} {α_s α β : Lifetime}
      {τ_s τ_f τ_p : BC.Value} {π : BC.Path},
      v = .mutBorrow ℓ β τ_p v_c →
      EnvRead Ω π (.mutLoan ℓ α_s α τ_s τ_f) →
      PartialSubtypeVT (Γ.kill α) Ω v_c τ_f →
      Forgettable Γ Ω (some β) v_c →
      Forgettable Γ Ω track v
  | virtualMutLoanOuter : ∀ {Γ : LftCtx} {Ω : Env}
      {v v_inner : Value}
      {α_s α : Lifetime} {τ_s τ_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      BC.Forgettable Γ none (.mutLoan α τ_f) →
      Forgettable Γ Ω none v_inner →
      Forgettable Γ Ω none v
  | virtualMutLoanInner : ∀ {Γ : LftCtx} {Ω : Env}
      {v v_inner : Value} {α_s α β : Lifetime}
      {τ_s τ_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      BC.Forgettable Γ (some β) (.mutLoan α τ_f) →
      Forgettable Γ Ω (some β) v_inner →
      Forgettable Γ Ω (some β) v
  | shrLoan : ∀ {Γ : LftCtx} {Ω : Env} {track : Option Lifetime}
      {v v_inner : Value} {ℓ : LoanId} {α : Lifetime} {τ : BC.Value},
      v = .shrLoan ℓ α v_inner →
      ToBC v_inner τ →
      BC.Forgettable Γ track (.shrLoan α τ) →
      Forgettable Γ Ω track v_inner →
      Forgettable Γ Ω track v
  | shrBorrow : ∀ {Γ : LftCtx} {Ω : Env} {track : Option Lifetime}
      {v : Value} {ℓ : LoanId} {P : Projs} {α : Lifetime} {τ : BC.Value},
      v = .shrBorrow ℓ P α τ → Forgettable Γ Ω track v
  | box : ∀ {Γ : LftCtx} {Ω : Env} {track : Option Lifetime}
      {v v_inner : Value},
      v = .box v_inner →
      Forgettable Γ Ω track v_inner →
      Forgettable Γ Ω track v
  | botNone : ∀ {Γ : LftCtx} {Ω : Env} {track : Option Lifetime}
      {v : Value} {τ : BC.Value},
      v = .bot none τ → Forgettable Γ Ω track v
  | botSome : ∀ {Γ : LftCtx} {Ω : Env} {track : Option Lifetime}
      {v v_inner : Value} {τ : BC.Value},
      v = .bot (some v_inner) τ →
      Forgettable Γ Ω track v_inner →
      Forgettable Γ Ω track v

inductive HasType : LftCtx → Env → Value → BC.Value → Prop where
  | intro : ∀ {Γ : LftCtx} {Ω : Env} {v v' : Value} {τ : BC.Value},
      Subtype Γ Ω Ω.loanSet v v' →
      ToBC v' τ →
      HasType Γ Ω v τ

end

end BorrowCheck.LLBCA
