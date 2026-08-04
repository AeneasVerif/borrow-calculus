import BorrowCheck.BC.Compatibility
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

def LftCtx.kill (Γ : LftCtx) : Option Lifetime → LftCtx
  | none => Γ
  | some α =>
      { live := Γ.live \ {α}
        frozen := Γ.frozen \ {α}
        constraints := Γ.constraints }

def LftCtx.killSet (Γ : LftCtx) (Alpha : Finset Lifetime) : LftCtx :=
  { live := Γ.live \ (Alpha : Set Lifetime)
    frozen := Γ.frozen \ (Alpha : Set Lifetime)
    constraints := Γ.constraints }

/-- Shared subtyping `Γ ⊢ τ ≤ˢ τ'`. Used to weaken shared borrows (and mutable borrows
seen through a shared borrow). It is self-recursive and only depends on `Compat`, not on
`Subtype`. Note that, compared to `Subtype`, the lifetime constraints on shared loans are
reversed. -/
@[rules "Shared subtyping rules", "SharedSubtype"]
inductive SharedSubtype : LftCtx → Value → Value → Prop where
  /-- SharedSubtype-Refl -/
  | refl : ∀ {Γ : LftCtx} {v₀ τ : Value},
      v₀ = τ →
      SharedSubtype Γ v₀ τ
  /-- SharedSubtype-MutableBorrow (promise: compatibility; current: shared subtyping) -/
  | mutBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      Compat τ_p τ'_p →
      SharedSubtype Γ τ_c τ'_c →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtype Γ τ τ' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      SharedSubtype Γ τ τ' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-SharedLoan (reversed lifetime constraint: α ≥ β) -/
  | shrLoan : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftGe Γ α β →
      SharedSubtype Γ τ τ' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-Box -/
  | box : ∀ {Γ : LftCtx} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      SharedSubtype Γ τ τ' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-Tuple -/
  | pair : ∀ {Γ : LftCtx} {v₀ v₁ τ₁ τ₂ τ'₁ τ'₂ : Value},
      v₀ = .pair τ₁ τ₂ →
      v₁ = .pair τ'₁ τ'₂ →
      SharedSubtype Γ τ₁ τ'₁ →
      SharedSubtype Γ τ₂ τ'₂ →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-Bot -/
  | bot : ∀ {Γ : LftCtx} {v₀ v₁ τ τ_p : Value},
      v₀ = τ →
      v₁ = .bot τ_p →
      Compat τ τ_p →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ_p τ_c : Value},
      v₁ = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      Compat v₀ (.mutBorrow α τ_p τ_c) →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ : Value},
      v₁ = .shrBorrow α τ →
      LftDead Γ α →
      Compat v₀ (.shrBorrow α τ) →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SharedSubtype Γ τ τ' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-SharedLoan-Left (no dead premise) -/
  | shrLoanLeft : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      SharedSubtype Γ τ τ' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SharedSubtype (Γ.kill α) τ τ' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-SharedLoan-Dead-Right -/
  | shrLoanDeadRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      LftDead Γ α →
      SharedSubtype Γ τ τ' →
      SharedSubtype Γ v₀ v₁

/-! Subtyping `Γ ⊢ τ ≤ τ'` and forgettability
`Γ, α? ⊢_inside τ ≤ ⊥`. -/
mutual

@[rules "Subtyping rules", "Subtype"]
inductive Subtype : LftCtx → Value → Value → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {Γ : LftCtx} {v₀ τ : Value},
      v₀ = τ →
      Subtype Γ v₀ τ
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →            -- β ≤ α
      Subtype Γ τ'_p τ_p →     -- τ'_p ≤ τ_p
      Subtype Γ τ_c τ'_c → -- τ_c ≤ τ'_c
      Subtype Γ v₀ v₁
  /-- Subtype-SharedBorrow (uses shared subtyping for the inner type) -/
  | shrBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtype Γ τ τ' →
      Subtype Γ v₀ v₁
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁
  /-- Subtype-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α β : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁
  /-- Subtype-Box -/
  | box : ∀ {Γ : LftCtx} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁
  /-- Subtype-Tuple -/
  | pair : ∀ {Γ : LftCtx} {v₀ v₁ τ₁ τ₂ τ'₁ τ'₂ : Value},
      v₀ = .pair τ₁ τ₂ →
      v₁ = .pair τ'₁ τ'₂ →
      Subtype Γ τ₁ τ'₁ →
      Subtype Γ τ₂ τ'₂ →
      Subtype Γ v₀ v₁
  /-- Subtype-Bot -/
  | bot : ∀ {Γ : LftCtx} {v₀ v₁ τ τ_b : Value},
      v₀ = τ →
      v₁ = .bot τ_b →
      Forgettable Γ none false τ →
      Compat τ_b τ →
      Subtype Γ v₀ v₁
  /-- Subtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ_p τ_c : Value},
      v₁ = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      Forgettable Γ none false v₀ →
      Compat τ_p τ_c →
      Compat v₀ (.mutBorrow α τ_p τ_c) →
      Subtype Γ v₀ v₁
  /-- Subtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ : Value},
      v₁ = .shrBorrow α τ →
      LftDead Γ α →
      Forgettable Γ none false v₀ →
      Compat v₀ (.shrBorrow α τ) →
      Subtype Γ v₀ v₁
  /-- Subtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁
  /-- Subtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      Subtype (Γ.kill α) τ τ' →
      Forgettable Γ α true τ →
      Subtype Γ v₀ v₁
  /-- Subtype-MutableLoan-Same -/
  | mutLoanSame : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Option Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁

@[rules "Forgettable rules", "Forgettable"]
inductive Forgettable :
    LftCtx → Option Lifetime → Bool → Value → Prop where
  /-- Forgettable-Box -/
  | box : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v τ : Value},
      v = .box τ →
      Forgettable Γ α inside τ →
      Forgettable Γ α inside v
  /-- Forgettable-Tuple -/
  | pair : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v τ₁ τ₂ : Value},
      v = .pair τ₁ τ₂ →
      Forgettable Γ α inside τ₁ →
      Forgettable Γ α inside τ₂ →
      Forgettable Γ α inside v
  /-- Forgettable-Literal -/
  | lit : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v : Value}
      {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      Forgettable Γ α inside v
  /-- Forgettable-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {α : Option Lifetime}
      {inside : Bool} {v : Value}
      {β : Option Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow β τ_p τ_c →
      Subtype (Γ.kill β) τ_c τ_p →
      Forgettable Γ β true τ_c →
      Forgettable Γ α inside v
  /-- Forgettable-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {α : Option Lifetime}
      {inside : Bool} {v : Value}
      {β : Option Lifetime} {τ : Value},
      v = .shrBorrow β τ →
      Forgettable Γ α inside v
  /-- Forgettable-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {α : Option Lifetime}
      {inside : Bool} {v : Value} {β : Option Lifetime} {τ : Value},
      v = .mutLoan β τ →
      Forgettable Γ α inside τ →
      (inside = true ∨ LftDead Γ β) →
      Forgettable Γ α inside v
  /-- Forgettable-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {α : Option Lifetime}
      {inside : Bool} {v : Value} {β : Option Lifetime} {τ : Value},
      v = .shrLoan β τ →
      Forgettable Γ α inside τ →
      (inside = true ∨ LftDead Γ β) →
      Forgettable Γ α inside v
  /-- Forgettable-Bot -/
  | bot : ∀ {Γ : LftCtx} {α : Option Lifetime} {inside : Bool}
      {v τ : Value},
      v = .bot τ →
      Forgettable Γ α inside v

end

def EquivType (Γ : LftCtx) (τ₁ τ₂ : Value) : Prop :=
  Subtype Γ τ₁ τ₂ ∧ Subtype Γ τ₂ τ₁

inductive PartialSubtype : LftCtx → Value → Value → Prop where
  | refl : ∀ {Γ : LftCtx} {τ τ' : Value},
      τ = τ' →
      PartialSubtype Γ τ τ'
  | mutBorrow : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      Compat τ_p τ'_p →
      PartialSubtype Γ τ_c τ'_c →
      PartialSubtype Γ τ τ'
  | shrBorrow : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α β : Option Lifetime} {σ σ' : Value},
      τ = .shrBorrow α σ →
      τ' = .shrBorrow β σ' →
      LftGe Γ α β →
      SharedSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | mutLoan : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α β : Option Lifetime} {σ σ' : Value},
      τ = .mutLoan α σ →
      τ' = .mutLoan β σ' →
      LftLe Γ α β →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | shrLoan : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α β : Option Lifetime} {σ σ' : Value},
      τ = .shrLoan α σ →
      τ' = .shrLoan β σ' →
      LftLe Γ α β →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | box : ∀ {Γ : LftCtx} {τ τ' σ σ' : Value},
      τ = .box σ →
      τ' = .box σ' →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | pair : ∀ {Γ : LftCtx} {τ τ' σ₀ σ₁ σ'₀ σ'₁ : Value},
      τ = .pair σ₀ σ₁ →
      τ' = .pair σ'₀ σ'₁ →
      PartialSubtype Γ σ₀ σ'₀ →
      PartialSubtype Γ σ₁ σ'₁ →
      PartialSubtype Γ τ τ'
  | bot : ∀ {Γ : LftCtx} {τ τ' σ σ_b : Value},
      τ = σ →
      τ' = .bot σ_b →
      Compat σ_b σ →
      PartialSubtype Γ τ τ'
  | mutBorrowDeadRight : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Option Lifetime} {τ_p τ_c : Value},
      τ' = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      Compat τ (.mutBorrow α τ_p τ_c) →
      PartialSubtype Γ τ τ'
  | shrBorrowDeadRight : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Option Lifetime} {σ : Value},
      τ' = .shrBorrow α σ →
      LftDead Γ α →
      Compat τ (.shrBorrow α σ) →
      PartialSubtype Γ τ τ'
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Option Lifetime} {σ σ' : Value},
      τ = .mutLoan α σ →
      τ' = σ' →
      LftDead Γ α →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Option Lifetime} {σ σ' : Value},
      τ = .shrLoan α σ →
      τ' = σ' →
      LftDead Γ α →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | mutLoanRight : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Option Lifetime} {σ σ' : Value},
      τ = σ →
      τ' = .mutLoan α σ' →
      PartialSubtype Γ σ σ' →
      Forgettable Γ α false σ →
      PartialSubtype Γ τ τ'
  | shrLoanRight : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Option Lifetime} {σ σ' : Value},
      τ = σ →
      τ' = .shrLoan α σ' →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'

/-- `Γ ⊢ τ` — every lifetime occurring in the type `τ` is live under `Γ`. Used as a
    well-formedness premise on promise types (so freshly-created loans/borrows are all-live). -/
def Value.AllLive (Γ : LftCtx) : Value → Prop
  | .lit _ => True
  | .pair a b => Value.AllLive Γ a ∧ Value.AllLive Γ b
  | .mutBorrow α τ_p τ_c =>
      LftLiveOpt Γ α ∧ Value.AllLive Γ τ_p ∧ Value.AllLive Γ τ_c
  | .shrBorrow α τ => LftLiveOpt Γ α ∧ Value.AllLive Γ τ
  | .mutLoan α τ => LftLiveOpt Γ α ∧ Value.AllLive Γ τ
  | .shrLoan α τ => LftLiveOpt Γ α ∧ Value.AllLive Γ τ
  | .box τ => Value.AllLive Γ τ
  | .bot _ => True

end BorrowCheck.BC
