import BorrowCheck.BC.Compatibility
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

def LftCtx.kill (ctx : LftCtx) (α : Lifetime) : LftCtx :=
  { live := ctx.live \ {α}
    frozen := ctx.frozen \ {α}
    constraints := ctx.constraints }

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
  | mutBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ_p τ_p' τ_cur τ_cur' : Value},
      v₀ = .mutBorrow α τ_p τ_cur →
      v₁ = .mutBorrow β τ_p' τ_cur' →
      LftLe Γ β α →            -- β ≤ α
      Compat τ_p τ_p' →
      SharedSubtype Γ τ_cur τ_cur' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-MutableToSharedBorrow -/
  | mutToShrBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ_p τ_cur τ_cur' : Value},
      v₀ = .mutBorrow α τ_p τ_cur →
      v₁ = .shrBorrow β τ_cur' →
      LftLe Γ β α →
      SharedSubtype Γ τ_cur τ_cur' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-SharedBorrow -/
  | shrBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftLe Γ β α →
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
      LftLe Γ β α →
      SharedSubtype Γ τ τ' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-SharedToMutableLoan (recurses under `Γ.kill β`, killing the longer lifetime) -/
  | shrToMutLoan : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      SharedSubtype (Γ.kill β) τ τ' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-Box -/
  | box : ∀ {Γ : LftCtx} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      SharedSubtype Γ τ τ' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-Tuple -/
  | pair : ∀ {Γ : LftCtx} {v₀ v₁ τ₁ τ₂ τ₁' τ₂' : Value},
      v₀ = .pair τ₁ τ₂ →
      v₁ = .pair τ₁' τ₂' →
      SharedSubtype Γ τ₁ τ₁' →
      SharedSubtype Γ τ₂ τ₂' →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-Literal-Bot -/
  | litBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {l : Literal.Ty} {τ_b : Value},
      v₀ = .lit l →
      v₁ = .bot τ_b →
      Compat v₀ τ_b →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-MutableBorrow-Bot -/
  | mutBorrowBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ_p τ_cur τ_b : Value},
      v₀ = .mutBorrow α τ_p τ_cur →
      v₁ = .bot τ_b →
      Compat v₀ τ_b →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-SharedBorrow-Bot -/
  | shrBorrowBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ_b : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .bot τ_b →
      Compat v₀ τ_b →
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

/-- Subtyping `Γ ⊢ τ ≤ τ'`. -/
@[rules "Subtyping rules", "Subtype"]
inductive Subtype : LftCtx → Value → Value → Prop where
  /-- Subtype-Refl -/
  | refl : ∀ {Γ : LftCtx} {v₀ τ : Value},
      v₀ = τ →
      Subtype Γ v₀ τ
  /-- Subtype-MutableBorrow -/
  | mutBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ_p τ_p' τ_cur τ_cur' : Value},
      v₀ = .mutBorrow α τ_p τ_cur →
      v₁ = .mutBorrow β τ_p' τ_cur' →
      LftLe Γ β α →            -- β ≤ α
      Subtype Γ τ_p' τ_p →     -- τ_p' ≤ τ_p
      Subtype Γ τ_cur τ_cur' → -- τ_cur ≤ τ_cur'
      Subtype Γ v₀ v₁
  /-- Subtype-MutableToSharedBorrow -/
  | mutToShrBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ_p τ_cur τ_cur' τ_cur'' : Value},
      v₀ = .mutBorrow α τ_p τ_cur →
      v₁ = .shrBorrow β τ_cur'' →
      LftLe Γ β α →
      Subtype Γ τ_cur τ_cur' →
      SharedSubtype Γ τ_cur' τ_cur'' →
      Subtype Γ τ_cur τ_p →
      Subtype (Γ.kill α) τ_cur (.bot τ_cur) →
      Subtype Γ v₀ v₁
  /-- Subtype-SharedBorrow (uses shared subtyping for the inner type) -/
  | shrBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftLe Γ β α →
      SharedSubtype Γ τ τ' →
      Subtype Γ v₀ v₁
  /-- Subtype-MutableLoan (recurses under `Γ.kill β`, killing the longer lifetime) -/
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
  | pair : ∀ {Γ : LftCtx} {v₀ v₁ τ₁ τ₂ τ₁' τ₂' : Value},
      v₀ = .pair τ₁ τ₂ →
      v₁ = .pair τ₁' τ₂' →
      Subtype Γ τ₁ τ₁' →
      Subtype Γ τ₂ τ₂' →
      Subtype Γ v₀ v₁
  /-- Subtype-Literal-Bot -/
  | litBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {l : Literal.Ty} {τ_b : Value},
      v₀ = .lit l →
      v₁ = .bot τ_b →
      Compat v₀ τ_b →
      Subtype Γ v₀ v₁
  /-- Subtype-MutableBorrow-Bot -/
  | mutBorrowBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ_p τ_cur τ_b : Value},
      v₀ = .mutBorrow α τ_p τ_cur →
      v₁ = .bot τ_b →
      Compat v₀ τ_b →
      Subtype (Γ.kill α) τ_cur τ_p →
      Subtype (Γ.kill α) τ_cur (.bot τ_cur) →
      Subtype Γ v₀ v₁
  /-- Subtype-SharedBorrow-Bot (compatibility only) -/
  | shrBorrowBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ_b : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .bot τ_b →
      Compat v₀ τ_b →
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
  /-- Subtype-MutableLoan-Right (recurses under `Γ.kill α`) -/
  | mutLoanRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      Subtype (Γ.kill α) τ τ' →
      Subtype Γ v₀ v₁
  /-- Subtype-SharedLoan-Right -/
  | shrLoanRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁

def EquivType (Γ : LftCtx) (τ₁ τ₂ : Value) : Prop :=
  Subtype Γ τ₁ τ₂ ∧ Subtype Γ τ₂ τ₁

end BorrowCheck.BC
