/-
  BorrowCheck.LLBCA.Compatibility — Compatibility between LLBC^α values

  Definition: Γ ⊢ v ~ v' := ∃ τ τ', ToBC v τ ∧ ToBC v' τ' ∧ BC.Compat τ τ'
-/
import BorrowCheck.LLBCA.ToBC
import BorrowCheck.BC.Compatibility

namespace BorrowCheck.LLBCA

/-- Compatibility between two LLBC^α values:
    two values are compatible if their BC conversions are compatible. -/
def Compat (v v' : Value) : Prop :=
  ∃ τ τ' : BC.Value, ToBC v τ ∧ ToBC v' τ' ∧ BC.Compat τ τ'

/-- Compatibility between an LLBC^α value and a BC type, `v ~ τ`. -/
def CompatType (v : Value) (τ : BC.Value) : Prop :=
  ∃ τ' : BC.Value, ToBC v τ' ∧ BC.Compat τ' τ

end BorrowCheck.LLBCA
