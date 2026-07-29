import Mathlib.Data.Finset.Basic
import BorrowCheck.LLBCA.Path
import BorrowCheck.LLBCA.Compatibility
import BorrowCheck.LLBCA.ToBC
import BorrowCheck.BC.Proofs.Subtyping
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftGe LftLe)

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

def PartialHasType
    (Γ : LftCtx) (Ω : Env) (v : Value) (τ : BC.Value) : Prop :=
  BC.PartialSubtype Γ v.toBC τ ∧
  v.PartialMutBorrowLinked Γ Ω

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
      BC.Compat τ_p τ'_p →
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
      BC.PartialSubtype Γ τ'_s τ'_f →
      BC.PartialSubtype Γ τ_f τ'_f →
      Subtype Γ Ω Λ v v'
  | virtualMutLoan : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α_s α β : Lifetime}
      {τ_s τ'_s τ_f τ'_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      v' = .virtualMutLoan α_s β v'_inner τ'_s τ'_f →
      LftLe Γ α β →
      EqSharedSubtype Γ τ_s τ'_s →
      BC.PartialSubtype Γ τ'_s τ'_f →
      BC.SharedSubtype Γ τ'_s τ'_f →
      BC.PartialSubtype Γ τ_f τ'_f →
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
      BC.PartialForgettable Γ none τ' →
      BC.Compat τ' τ →
      Subtype Γ Ω Λ v v'
  | botBotEmpty : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId} {v v' : Value}
      {τ τ_b : BC.Value},
      v = .bot none τ →
      v' = .bot none τ_b →
      BC.Compat τ τ_b →
      Subtype Γ Ω Λ v v'
  | botBotValue : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_inner w_inner : Value} {τ τ_b τ_w : BC.Value},
      v = .bot (some v_inner) τ →
      v' = .bot (some w_inner) τ_b →
      BC.Compat τ τ_b →
      Subtype Γ Ω Λ v_inner w_inner →
      Forgettable Γ Ω none w_inner →
      ToBC w_inner τ_w →
      BC.PartialForgettable Γ none τ_w →
      BC.Compat τ_w τ_b →
      Subtype Γ Ω Λ v v'
  | mutLoanRight : ∀ {Γ : LftCtx} {Ω : Env} {Λ : Finset LoanId}
      {v v' v_inner v'_inner : Value} {α_s α : Lifetime}
      {τ_s τ_f : BC.Value},
      v = v_inner →
      v' = .virtualMutLoan α_s α v'_inner τ_s τ_f →
      LftLe Γ α_s α →
      BC.PartialSubtype Γ τ_s τ_f →
      BC.SharedSubtype Γ τ_s τ_f →
      Subtype Γ Ω Λ v_inner v'_inner →
      HasType Γ Ω v'_inner τ_f →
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
      BC.PartialForgettable Γ track (.mutLoan α τ_f) →
      Forgettable Γ Ω track v
  | mutBorrow : ∀ {Γ : LftCtx} {Ω : Env} {track : Option Lifetime}
      {v v_c : Value} {ℓ : LoanId} {α_s α β : Lifetime}
      {τ_s τ_f τ_p : BC.Value} {π : BC.Path},
      v = .mutBorrow ℓ β τ_p v_c →
      EnvRead Ω π (.mutLoan ℓ α_s α τ_s τ_f) →
      PartialHasType ((Γ.kill β).kill α) Ω v_c τ_f →
      Forgettable Γ Ω (some β) v_c →
      Forgettable Γ Ω track v
  | virtualMutLoan : ∀ {Γ : LftCtx} {Ω : Env}
      {track : Option Lifetime} {v v_inner : Value}
      {α_s α : Lifetime} {τ_s τ_f : BC.Value},
      v = .virtualMutLoan α_s α v_inner τ_s τ_f →
      BC.PartialForgettable Γ track (.mutLoan α τ_f) →
      Forgettable Γ Ω track v_inner →
      Forgettable Γ Ω track v
  | shrLoan : ∀ {Γ : LftCtx} {Ω : Env} {track : Option Lifetime}
      {v v_inner : Value} {ℓ : LoanId} {α : Lifetime} {τ : BC.Value},
      v = .shrLoan ℓ α v_inner →
      ToBC v_inner τ →
      BC.PartialForgettable Γ track (.shrLoan α τ) →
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
