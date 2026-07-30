import BorrowCheck.BC.Compatibility
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

def LftCtx.kill (Γ : LftCtx) (α : Lifetime) : LftCtx :=
  { live := Γ.live \ {α}
    frozen := Γ.frozen \ {α}
    constraints := Γ.constraints }

def LftCtx.killOpt (Γ : LftCtx) : Option Lifetime → LftCtx
  | none => Γ
  | some α => Γ.kill α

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
  | mutBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      Compat τ_p τ'_p →
      SharedSubtype Γ τ_c τ'_c →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtype Γ τ τ' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-MutableLoan (recurses under `Γ.kill β`, killing the longer lifetime) -/
  | mutLoan : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      SharedSubtype (Γ.kill β) τ τ' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-SharedLoan (reversed lifetime constraint: α ≥ β) -/
  | shrLoan : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ τ' : Value},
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
      {α : Lifetime} {τ_p τ_c : Value},
      v₁ = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      Compat v₀ (.mutBorrow α τ_p τ_c) →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Lifetime} {τ : Value},
      v₁ = .shrBorrow α τ →
      LftDead Γ α →
      Compat v₀ (.shrBorrow α τ) →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      SharedSubtype Γ τ τ' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-SharedLoan-Left (no dead premise) -/
  | shrLoanLeft : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      SharedSubtype Γ τ τ' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-MutableLoan-Right (recurses under `Γ.kill α`) -/
  | mutLoanRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      SharedSubtype (Γ.kill α) τ τ' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-SharedLoan-Dead-Right -/
  | shrLoanDeadRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      LftDead Γ α →
      SharedSubtype Γ τ τ' →
      SharedSubtype Γ v₀ v₁

/-! Subtyping `Γ ⊢ τ ≤ τ'` and forgettability `Γ, α? ⊢ τ ≤ ⊥`. -/
mutual

@[rules "Subtyping rules", "Subtype"]
inductive Subtype : LftCtx → Value → Value → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {Γ : LftCtx} {v₀ τ : Value},
      v₀ = τ →
      Subtype Γ v₀ τ
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →            -- β ≤ α
      Subtype Γ τ'_p τ_p →     -- τ'_p ≤ τ_p
      Subtype Γ τ_c τ'_c → -- τ_c ≤ τ'_c
      Subtype Γ v₀ v₁
  /-- Subtype-SharedBorrow (uses shared subtyping for the inner type) -/
  | shrBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
      SharedSubtype Γ τ τ' →
      Subtype Γ v₀ v₁
  /-- Subtype-MutableLoan -/
  | mutLoan : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      Subtype (Γ.kill β) τ τ' →
      Subtype Γ v₀ v₁
  /-- Subtype-SharedLoan -/
  | shrLoan : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ τ' : Value},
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
      Forgettable Γ none τ →
      Compat τ_b τ →
      Subtype Γ v₀ v₁
  /-- Subtype-MutableBorrow-Dead-Right -/
  | mutBorrowDeadRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Lifetime} {τ_p τ_c : Value},
      v₁ = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      Forgettable Γ none v₀ →
      Compat v₀ (.mutBorrow α τ_p τ_c) →
      Subtype Γ v₀ v₁
  /-- Subtype-SharedBorrow-Dead-Right -/
  | shrBorrowDeadRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value}
      {α : Lifetime} {τ : Value},
      v₁ = .shrBorrow α τ →
      LftDead Γ α →
      Forgettable Γ none v₀ →
      Compat v₀ (.shrBorrow α τ) →
      Subtype Γ v₀ v₁
  /-- Subtype-MutableLoan-Dead-Left -/
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁
  /-- Subtype-SharedLoan-Dead-Left -/
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁
  /-- Subtype-MutableLoan-Right -/
  | mutLoanRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      Subtype (Γ.kill α) τ τ' →
      Forgettable Γ (some α) τ →
      Subtype Γ v₀ v₁
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁

@[rules "Forgettable rules", "Forgettable"]
inductive Forgettable : LftCtx → Option Lifetime → Value → Prop where
  /-- Forgettable-Box -/
  | box : ∀ {Γ : LftCtx} {α : Option Lifetime} {v τ : Value},
      v = .box τ →
      Forgettable Γ α τ →
      Forgettable Γ α v
  /-- Forgettable-Tuple -/
  | pair : ∀ {Γ : LftCtx} {α : Option Lifetime} {v τ₁ τ₂ : Value},
      v = .pair τ₁ τ₂ →
      Forgettable Γ α τ₁ →
      Forgettable Γ α τ₂ →
      Forgettable Γ α v
  /-- Forgettable-Literal -/
  | lit : ∀ {Γ : LftCtx} {α : Option Lifetime} {v : Value}
      {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      Forgettable Γ α v
  /-- Forgettable-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {α : Option Lifetime} {v : Value}
      {β : Lifetime} {τ_p τ_c : Value},
      v = .mutBorrow β τ_p τ_c →
      Subtype (Γ.kill β) τ_c τ_p →
      Forgettable Γ (some β) τ_c →
      Forgettable Γ α v
  /-- Forgettable-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {α : Option Lifetime} {v : Value}
      {β : Lifetime} {τ : Value},
      v = .shrBorrow β τ →
      Forgettable Γ α v
  /-- Forgettable-MutableLoan-Outer -/
  | mutLoanOuter : ∀ {Γ : LftCtx} {v : Value}
      {β : Lifetime} {τ : Value},
      v = .mutLoan β τ →
      Forgettable Γ none τ →
      LftDead Γ β →
      Forgettable Γ none v
  /-- Forgettable-MutableLoan-Inner -/
  | mutLoanInner : ∀ {Γ : LftCtx} {v : Value}
      {α β : Lifetime} {τ : Value},
      v = .mutLoan β τ →
      Forgettable (Γ.kill β) (some α) τ →
      Forgettable Γ (some α) v
  /-- Forgettable-SharedLoan-Outer -/
  | shrLoanOuter : ∀ {Γ : LftCtx} {v : Value}
      {β : Lifetime} {τ : Value},
      v = .shrLoan β τ →
      Forgettable Γ none τ →
      LftDead Γ β →
      Forgettable Γ none v
  /-- Forgettable-SharedLoan-Inner -/
  | shrLoanInner : ∀ {Γ : LftCtx} {v : Value}
      {α β : Lifetime} {τ : Value},
      v = .shrLoan β τ →
      Forgettable Γ (some α) τ →
      Forgettable Γ (some α) v
  /-- Forgettable-Bot -/
  | bot : ∀ {Γ : LftCtx} {α : Option Lifetime} {v τ : Value},
      v = .bot τ →
      Forgettable Γ α v

end

def EquivType (Γ : LftCtx) (τ₁ τ₂ : Value) : Prop :=
  Subtype Γ τ₁ τ₂ ∧ Subtype Γ τ₂ τ₁

mutual

inductive PartialSubtype : LftCtx → Value → Value → Prop where
  | refl : ∀ {Γ : LftCtx} {τ τ' : Value},
      τ = τ' →
      PartialSubtype Γ τ τ'
  | mutBorrow : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α β : Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      τ = .mutBorrow α τ_p τ_c →
      τ' = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      Compat τ_p τ'_p →
      PartialSubtype Γ τ_c τ'_c →
      PartialSubtype Γ τ τ'
  | shrBorrow : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α β : Lifetime} {σ σ' : Value},
      τ = .shrBorrow α σ →
      τ' = .shrBorrow β σ' →
      LftGe Γ α β →
      SharedSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | mutLoan : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α β : Lifetime} {σ σ' : Value},
      τ = .mutLoan α σ →
      τ' = .mutLoan β σ' →
      LftLe Γ α β →
      PartialSubtype (Γ.kill β) σ σ' →
      PartialSubtype Γ τ τ'
  | shrLoan : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α β : Lifetime} {σ σ' : Value},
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
      {α : Lifetime} {τ_p τ_c : Value},
      τ' = .mutBorrow α τ_p τ_c →
      LftDead Γ α →
      Compat τ (.mutBorrow α τ_p τ_c) →
      PartialSubtype Γ τ τ'
  | shrBorrowDeadRight : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Lifetime} {σ : Value},
      τ' = .shrBorrow α σ →
      LftDead Γ α →
      Compat τ (.shrBorrow α σ) →
      PartialSubtype Γ τ τ'
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Lifetime} {σ σ' : Value},
      τ = .mutLoan α σ →
      τ' = σ' →
      LftDead Γ α →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Lifetime} {σ σ' : Value},
      τ = .shrLoan α σ →
      τ' = σ' →
      LftDead Γ α →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'
  | mutLoanRight : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Lifetime} {σ σ' : Value},
      τ = σ →
      τ' = .mutLoan α σ' →
      PartialSubtype (Γ.kill α) σ σ' →
      PartialForgettable Γ (some α) σ →
      PartialSubtype Γ τ τ'
  | shrLoanRight : ∀ {Γ : LftCtx} {τ τ' : Value}
      {α : Lifetime} {σ σ' : Value},
      τ = σ →
      τ' = .shrLoan α σ' →
      PartialSubtype Γ σ σ' →
      PartialSubtype Γ τ τ'

inductive PartialForgettable : LftCtx → Option Lifetime → Value → Prop where
  | box : ∀ {Γ : LftCtx} {track : Option Lifetime} {τ σ : Value},
      τ = .box σ →
      PartialForgettable Γ track σ →
      PartialForgettable Γ track τ
  | pair : ∀ {Γ : LftCtx} {track : Option Lifetime}
      {τ σ₀ σ₁ : Value},
      τ = .pair σ₀ σ₁ →
      PartialForgettable Γ track σ₀ →
      PartialForgettable Γ track σ₁ →
      PartialForgettable Γ track τ
  | lit : ∀ {Γ : LftCtx} {track : Option Lifetime}
      {τ : Value} {l : Literal.Ty},
      τ = .lit l →
      PartialForgettable Γ track τ
  | mutBorrow : ∀ {Γ : LftCtx} {track : Option Lifetime}
      {τ : Value} {β : Lifetime} {τ_p τ_c : Value},
      τ = .mutBorrow β τ_p τ_c →
      PartialSubtype (Γ.kill β) τ_c τ_p →
      PartialForgettable Γ (some β) τ_c →
      PartialForgettable Γ track τ
  | shrBorrow : ∀ {Γ : LftCtx} {track : Option Lifetime}
      {τ : Value} {β : Lifetime} {σ : Value},
      τ = .shrBorrow β σ →
      PartialForgettable Γ track τ
  | mutLoanOuter : ∀ {Γ : LftCtx} {τ : Value}
      {β : Lifetime} {σ : Value},
      τ = .mutLoan β σ →
      PartialForgettable Γ none σ →
      LftDead Γ β →
      PartialForgettable Γ none τ
  | mutLoanInner : ∀ {Γ : LftCtx} {τ : Value}
      {α β : Lifetime} {σ : Value},
      τ = .mutLoan β σ →
      PartialForgettable (Γ.kill β) (some α) σ →
      PartialForgettable Γ (some α) τ
  | shrLoanOuter : ∀ {Γ : LftCtx} {τ : Value}
      {β : Lifetime} {σ : Value},
      τ = .shrLoan β σ →
      PartialForgettable Γ none σ →
      LftDead Γ β →
      PartialForgettable Γ none τ
  | shrLoanInner : ∀ {Γ : LftCtx} {τ : Value}
      {α β : Lifetime} {σ : Value},
      τ = .shrLoan β σ →
      PartialForgettable Γ (some α) σ →
      PartialForgettable Γ (some α) τ
  | bot : ∀ {Γ : LftCtx} {track : Option Lifetime}
      {τ σ : Value},
      τ = .bot σ →
      PartialForgettable Γ track τ

end

/-- `Γ ⊢ τ` — every lifetime occurring in the type `τ` is live under `Γ`. Used as a
    well-formedness premise on promise types (so freshly-created loans/borrows are all-live). -/
def Value.AllLive (Γ : LftCtx) : Value → Prop
  | .lit _ => True
  | .pair a b => Value.AllLive Γ a ∧ Value.AllLive Γ b
  | .mutBorrow α τ_p τ_c => LftLive Γ α ∧ Value.AllLive Γ τ_p ∧ Value.AllLive Γ τ_c
  | .shrBorrow α τ => LftLive Γ α ∧ Value.AllLive Γ τ
  | .mutLoan α τ => LftLive Γ α ∧ Value.AllLive Γ τ
  | .shrLoan α τ => LftLive Γ α ∧ Value.AllLive Γ τ
  | .box τ => Value.AllLive Γ τ
  | .bot _ => True

end BorrowCheck.BC
