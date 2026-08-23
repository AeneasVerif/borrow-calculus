import BorrowCheck.BC.Proofs.Transitivity.Scratch.ContraScan
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace ContraScanForget

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable {α β : Option Lifetime} {τ_p τ_c τ'_p τ'_c v0g : Value}
    (hdead : LftDead Γ α) (hfg : ForgettableT D Δ Γ false v0g)
    (hpc : Compat D τ_p τ_c) (hcg : Compat D v0g (.mutBorrow α τ_p τ_c))
    (hge : LftGe Γ α β) (hsp : SubtypeT D Δ Γ τ'_p τ_p) (hsc : SubtypeT D Δ Γ τ_c τ'_c)

/-- A contravariant `Subtype-MutableBorrow-Dead-Right` forget gate. -/
noncomputable def fgGate :
    Gen D Δ Γ .contravariant (.mutBorrow α τ_p τ_c) v0g :=
  Gen.base (.contravariant
    (SubtypeT.mutBorrowDeadRight (v₀ := v0g) (v₁ := .mutBorrow α τ_p τ_c)
      rfl hdead hfg hpc hcg))

/-- A contravariant mutBorrow comparison in front of it. -/
noncomputable def fgCmp :
    Gen D Δ Γ .contravariant (.mutBorrow β τ'_p τ'_c) (.mutBorrow α τ_p τ_c) :=
  Gen.base (.contravariant
    (SubtypeT.mutBorrow (v₀ := .mutBorrow α τ_p τ_c) (v₁ := .mutBorrow β τ'_p τ'_c)
      rfl rfl hge hsp hsc))

/-- (1) The gate is a genuine (contravariant) forget gate. -/
theorem fgGate_isForgetGate :
    (fgGate (D := D) (Δ := Δ) hdead hfg hpc hcg).asForgetGateFirst?.isSome = true := by
  unfold fgGate; rfl

/-- (2) ⚠⚠ **The borrow forget gate behind a borrow comparison CONTRACTS** —
    given well-formedness, `pairContract?` fires (the borrow-mirror), so
    `asLoanCancel?` covers it.  This is the asymmetry with `mutLoanRight`, whose
    pair does NOT contract in either `dite` branch. -/
theorem fg_pairContract_isSome
    (hwf : D.WellFormed ∧ (Value.mutBorrow β τ'_p τ'_c).WellFormed D Δ) :
    ((fgCmp (D := D) (Δ := Δ) hge hsp hsc).pairContract?
      (fgGate hdead hfg hpc hcg)).isSome = true := by
  unfold fgCmp fgGate Gen.pairContract?
  rw [dif_pos hwf]
  rfl

end ContraScanForget
end BorrowCheck.BC

#print axioms BorrowCheck.BC.ContraScanForget.fgGate_isForgetGate
#print axioms BorrowCheck.BC.ContraScanForget.fg_pairContract_isSome
