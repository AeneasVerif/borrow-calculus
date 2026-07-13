import BorrowCheck.BC.Compatibility

namespace BorrowCheck.BC

def LftCtx.kill (ctx : LftCtx) (α : Lifetime) : LftCtx :=
  { live := ctx.live \ {α}
    frozen := ctx.frozen \ {α}
    constraints := ctx.constraints }

inductive Subtype : LftCtx → Value → Value → Prop where
  | refl : ∀ {Γ : LftCtx} {v₀ v₁ : Value},
      v₀ = v₁ →
      Subtype Γ v₀ v₁
  | mutBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ_p τ_p' τ_cur τ_cur' : Value},
      v₀ = .mutBorrow α τ_p τ_cur →
      v₁ = .mutBorrow β τ_p' τ_cur' →
      LftLe Γ β α →            -- β ≤ α
      Subtype Γ τ_p' τ_p →     -- τ_p' ≤ τ_p
      Subtype Γ τ_cur τ_cur' → -- τ_cur ≤ τ_cur'
      Subtype Γ v₀ v₁
  | shrBorrow : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ_p τ_cur τ_p' τ_cur' : Value},
      v₀ = .shrBorrow α τ_p τ_cur →
      v₁ = .shrBorrow β τ_p' τ_cur' →
      LftLe Γ β α →
      Subtype Γ τ_p' τ_p →
      Subtype Γ τ_cur τ_cur' →
      Subtype Γ v₀ v₁
  | mutLoan : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = .mutLoan β τ' →
      LftLe Γ α β →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁
  | shrLoan : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α β : Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = .shrLoan β τ' →
      LftLe Γ α β →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁
  | box : ∀ {Γ : LftCtx} {v₀ v₁ τ τ' : Value},
      v₀ = .box τ →
      v₁ = .box τ' →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁
  | pair : ∀ {Γ : LftCtx} {v₀ v₁ τ₀₁ τ₀₂ τ₁₁ τ₁₂ : Value},
      v₀ = .pair τ₀₁ τ₀₂ →
      v₁ = .pair τ₁₁ τ₁₂ →
      Subtype Γ τ₀₁ τ₁₁ →
      Subtype Γ τ₀₂ τ₁₂ →
      Subtype Γ v₀ v₁
  | litBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {l : Literal.Ty} {τ : Value},
      v₀ = .lit l →
      v₁ = .bot τ →
      Compat v₀ v₁ →
      Subtype Γ v₀ v₁
  | mutBorrowBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τpromise τcur τ : Value},
      v₀ = .mutBorrow α τpromise τcur →
      v₁ = .bot τ →
      Compat v₀ v₁ →
      Subtype (Γ.kill α) τcur τpromise →
      Subtype Γ v₀ v₁
  | shrBorrowBot : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ_p τ_cur τ' : Value},
      v₀ = .shrBorrow α τ_p τ_cur →
      v₁ = .bot τ' →
      Compat v₀ v₁ →
      Subtype (Γ.kill α) τ_cur (.bot τ') →
      Subtype Γ v₀ v₁
  | mutLoanDeadLeft : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ' : Value},
      v₀ = .mutLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁
  | shrLoanDeadLeft : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ' : Value},
      v₀ = .shrLoan α τ →
      v₁ = τ' →
      LftDead Γ α →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁
  | mutLoanRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .mutLoan α τ' →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁
  | shrLoanRight : ∀ {Γ : LftCtx} {v₀ v₁ : Value} {α : Lifetime} {τ τ' : Value},
      v₀ = τ →
      v₁ = .shrLoan α τ' →
      Subtype Γ τ τ' →
      Subtype Γ v₀ v₁

def EquivType (Γ : LftCtx) (τ₁ τ₂ : Value) : Prop :=
  Subtype Γ τ₁ τ₂ ∧ Subtype Γ τ₂ τ₁

end BorrowCheck.BC
