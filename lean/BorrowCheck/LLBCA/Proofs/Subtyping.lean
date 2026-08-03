import BorrowCheck.LLBCA.Subtyping
import BorrowCheck.BC.Proofs.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Almost-equal shared subtyping is preserved by context weakening. -/
theorem EqSharedSubtype.mono {Γ Δ : LftCtx} {τ τ' : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : EqSharedSubtype Γ τ τ') :
    EqSharedSubtype Δ τ τ' := by
  induction h with
  | refl h => exact .refl h
  | mutBorrow hτ hτ' _ ih => exact .mutBorrow hτ hτ' ih
  | mutLoan hτ hτ' _ ih => exact .mutLoan hτ hτ' ih
  | shrLoan hτ hτ' hα _ ih =>
      exact .shrLoan hτ hτ' (hΓΔ.lftLe hα) ih
  | shrLoanRight hτ hτ' _ ih => exact .shrLoanRight hτ hτ' ih
  | box hτ hτ' _ ih => exact .box hτ hτ' ih
  | pair hτ hτ' _ _ ih₁ ih₂ => exact .pair hτ hτ' ih₁ ih₂
  | bot hτ hτ' _ ih => exact .bot hτ hτ' ih

/-- LLBC^α shared subtyping is preserved by context weakening. -/
theorem SharedSubtypeVT.mono {Γ Δ : LftCtx} {v : Value} {τ : BC.Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : SharedSubtypeVT Γ v τ) :
    SharedSubtypeVT Δ v τ := by
  induction h generalizing Δ with
  | lit hv hτ => exact .lit hv hτ
  | pair hv hτ _ _ ih₁ ih₂ =>
      exact .pair hv hτ (ih₁ hΓΔ) (ih₂ hΓΔ)
  | mutBorrow hv hτ hα hcompat _ ih =>
      exact .mutBorrow hv hτ (hΓΔ.lftLe hα) hcompat (ih hΓΔ)
  | deadMutBorrow hv hτ hcompat _ ih =>
      exact .deadMutBorrow hv hτ hcompat (ih hΓΔ)
  | shrBorrow hv hτ hα hshared =>
      exact .shrBorrow hv hτ (hΓΔ.lftLe hα) (hshared.mono hΓΔ)
  | deadShrBorrow hv hτ hcompat =>
      exact .deadShrBorrow hv hτ hcompat
  | mutLoan hv hτ hα hshared =>
      exact .mutLoan hv hτ (hΓΔ.lftLe hα) (hshared.mono hΓΔ)
  | deadMutLoan hv hτ _ ih =>
      exact .deadMutLoan hv hτ (ih hΓΔ)
  | virtualMutLoan hv hτ hα hshared =>
      exact .virtualMutLoan hv hτ (hΓΔ.lftLe hα) (hshared.mono hΓΔ)
  | fakeMutLoan hv hτ hα _ ih =>
      exact .fakeMutLoan hv hτ (hΓΔ.lftLe hα) (ih hΓΔ)
  | mutLoanDeadLeft hv hdead hshared =>
      exact .mutLoanDeadLeft hv (hΓΔ.lftDead hdead) (hshared.mono hΓΔ)
  | deadMutLoanLeft hv _ ih =>
      exact .deadMutLoanLeft hv (ih hΓΔ)
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip hv (ih hΓΔ)
  | fakeMutLoanSkip hv _ ih =>
      exact .fakeMutLoanSkip hv (ih hΓΔ)
  | shrLoan hv hτ hα _ ih =>
      exact .shrLoan hv hτ (hΓΔ.lftLe hα) (ih hΓΔ)
  | box hv hτ _ ih => exact .box hv hτ (ih hΓΔ)
  | botBot hv hτ hcompat => exact .botBot hv hτ hcompat
  | botEnter hv _ ih => exact .botEnter hv (ih hΓΔ)
  | bot hτ hcompat => exact .bot hτ hcompat
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv (ih hΓΔ)
  | mutLoanRight hτ _ ih => exact .mutLoanRight hτ (ih hΓΔ)
  | shrLoanDeadRight hτ hdead _ ih =>
      exact .shrLoanDeadRight hτ (hΓΔ.lftDead hdead) (ih hΓΔ)
  | mutBorrowDeadRight hτ hcompat =>
      exact .mutBorrowDeadRight hτ hcompat
  | shrBorrowDeadRight hτ hcompat =>
      exact .shrBorrowDeadRight hτ hcompat

end BorrowCheck.LLBCA
