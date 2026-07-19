import BorrowCheck.BC.Compatibility
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

def LftCtx.kill (Γ : LftCtx) (α : Lifetime) : LftCtx :=
  { live := Γ.live \ {α}
    frozen := Γ.frozen \ {α}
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
  | mutBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →            -- α ≥ β
      Compat τ_p τ'_p →
      SharedSubtype Γ τ_c τ'_c →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-MutableToSharedBorrow -/
  | mutToShrBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .shrBorrow β τ'_c →
      LftGe Γ α β →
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
  | pair : ∀ {Γ : LftCtx} {v₀ v₁ τ₁ τ₂ τ'₁ τ'₂ : Value},
      v₀ = .pair τ₁ τ₂ →
      v₁ = .pair τ'₁ τ'₂ →
      SharedSubtype Γ τ₁ τ'₁ →
      SharedSubtype Γ τ₂ τ'₂ →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-Literal-Bot -/
  | litBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {τ_lit : Literal.Ty} {τ_b : Value},
      v₀ = .lit τ_lit →
      v₁ = .bot τ_b →
      Compat v₀ τ_b →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-MutableBorrow-Bot -/
  | mutBorrowBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ_p τ_c τ_b : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .bot τ_b →
      Compat v₀ τ_b →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-SharedBorrow-Bot -/
  | shrBorrowBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ_b : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .bot τ_b →
      Compat v₀ τ_b →
      SharedSubtype Γ v₀ v₁
  /-- SharedSubtype-Bot-Bot: a bottom can be re-typed to any compatible bottom. -/
  | botBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {τ τ_b : Value},
      v₀ = .bot τ →
      v₁ = .bot τ_b →
      Compat τ τ_b →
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
  | mutBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ_p τ'_p τ_c τ'_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →            -- β ≤ α
      Subtype Γ τ'_p τ_p →     -- τ'_p ≤ τ_p
      Subtype Γ τ_c τ'_c → -- τ_c ≤ τ'_c
      Subtype Γ v₀ v₁
  /-- Subtype-MutableToSharedBorrow -/
  | mutToShrBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ_p τ_c τ'_c τ''_c : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .shrBorrow β τ''_c →
      LftGe Γ α β →
      Subtype Γ τ_c τ_p →
      Subtype (Γ.kill α) τ_c (.bot τ_c) →
      Subtype Γ τ_c τ'_c →
      SharedSubtype Γ τ'_c τ''_c →
      Subtype Γ v₀ v₁
  /-- Subtype-SharedBorrow (uses shared subtyping for the inner type) -/
  | shrBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ τ' : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .shrBorrow β τ' →
      LftGe Γ α β →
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
  | pair : ∀ {Γ : LftCtx} {v₀ v₁ τ₁ τ₂ τ'₁ τ'₂ : Value},
      v₀ = .pair τ₁ τ₂ →
      v₁ = .pair τ'₁ τ'₂ →
      Subtype Γ τ₁ τ'₁ →
      Subtype Γ τ₂ τ'₂ →
      Subtype Γ v₀ v₁
  /-- Subtype-Literal-Bot -/
  | litBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {τ_lit : Literal.Ty} {τ_b : Value},
      v₀ = .lit τ_lit →
      v₁ = .bot τ_b →
      Compat v₀ τ_b →
      Subtype Γ v₀ v₁
  /-- Subtype-MutableBorrow-Bot -/
  | mutBorrowBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ_p τ_c τ_b : Value},
      v₀ = .mutBorrow α τ_p τ_c →
      v₁ = .bot τ_b →
      Compat v₀ τ_b →
      Subtype (Γ.kill α) τ_c τ_p →
      Subtype (Γ.kill α) τ_c (.bot τ_c) →
      Subtype Γ v₀ v₁
  /-- Subtype-SharedBorrow-Bot (compatibility only) -/
  | shrBorrowBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ_b : Value},
      v₀ = .shrBorrow α τ →
      v₁ = .bot τ_b →
      Compat v₀ τ_b →
      Subtype Γ v₀ v₁
  /-- Subtype-Bot-Bot: a bottom can be re-typed to any compatible bottom. The reference writes
      an untyped `⊥`, so the type annotation on a bottom value is vestigial; two bottoms are
      interchangeable when their (forgotten) types are compatible. -/
  | botBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {τ τ_b : Value},
      v₀ = .bot τ →
      v₁ = .bot τ_b →
      Compat τ τ_b →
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
