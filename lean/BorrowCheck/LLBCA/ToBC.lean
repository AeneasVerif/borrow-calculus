/-
  BorrowCheck.LLBCA.ToBC — Conversion from LLBC^α values to BC types
-/
import BorrowCheck.LLBCA.Env

namespace BorrowCheck.LLBCA

/-- Conversion judgement: `⊢ v ⇝ τ`
    Converts an LLBC^α value to its corresponding BC type. -/
inductive ToBC : Value → BC.Value → Prop where
  | lit : ∀ {v : Value} {τ : BC.Value} {lv : BC.Literal.Val},
      v = .lit lv →
      τ = lv.toType →
      ToBC v τ
  | pair : ∀ {v : Value} {τ : BC.Value} {v₁ v₂ : Value} {τ₁ τ₂ : BC.Value},
      v = .pair v₁ v₂ →
      τ = .pair τ₁ τ₂ →
      ToBC v₁ τ₁ →
      ToBC v₂ τ₂ →
      ToBC v τ
  | mutLoan : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId} {α : Lifetime} {τ_inner : BC.Value},
      v = .mutLoan ℓ α τ_inner →
      τ = .mutLoan α τ_inner →
      ToBC v τ
  | mutBorrow : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId} {α : Lifetime}
      {τ_p : BC.Value} {v_c : Value} {τ_c : BC.Value},
      v = .mutBorrow ℓ α τ_p v_c →
      ToBC v_c τ_c →
      τ = .mutBorrow α τ_p τ_c →
      ToBC v τ
  | shrLoan : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId} {α : Lifetime}
      {v_inner : Value} {τ_inner : BC.Value},
      v = .shrLoan ℓ α v_inner →
      ToBC v_inner τ_inner →
      τ = .shrLoan α τ_inner →
      ToBC v τ
  -- ToBc-SharedBorrow. The reference names the borrow's stored type plain `τ`, but that name
  -- is the judgement's result index here, so the stored type is named `τ_b`.
  | shrBorrow : ∀ {v : Value} {τ : BC.Value} {ℓ : LoanId} {P : Projs} {α : Lifetime}
      {τ_b : BC.Value},
      v = .shrBorrow ℓ P α τ_b →
      τ = .shrBorrow α τ_b →
      ToBC v τ
  | box : ∀ {v : Value} {τ : BC.Value} {v_inner : Value} {τ_inner : BC.Value},
      v = .box v_inner →
      ToBC v_inner τ_inner →
      τ = .box τ_inner →
      ToBC v τ
  | bot : ∀ {v : Value} {τ : BC.Value} {τ_inner : BC.Value},
      v = .bot τ_inner →
      τ = .bot τ_inner →
      ToBC v τ

end BorrowCheck.LLBCA
