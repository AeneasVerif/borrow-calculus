/-
  BorrowCheck.LLBCA.Typing — Typing of an LLBC^α value as a BC type

  Definition: Γ ⊢ v ≤ τ := ∃ τ_v, ToBC v τ_v ∧ BC.Subtype Γ τ_v τ
-/
import BorrowCheck.LLBCA.ToBC
import BorrowCheck.BC.Subtyping

namespace BorrowCheck.LLBCA

/-- Typing judgement: an LLBC^α value `v` has BC type `τ` under lifetime context `Γ`
    if its BC conversion is a subtype of `τ`. -/
def HasType (Γ : BC.LftCtx) (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ_v : BC.Value, ToBC v τ_v ∧ BC.Subtype Γ τ_v τ

end BorrowCheck.LLBCA
