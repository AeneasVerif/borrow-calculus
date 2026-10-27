module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotRealize

@[expose] public section

/-! Regression examples for the realization of guided erasures
(`Value.Realized`, `Value.exists_realize`). -/

namespace BorrowCheck.LLBCA

variable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
  (ℓ₂ : LoanId) (α γ h : Lifetime) (β : Option Lifetime) (p c : BC.Value) (v_l : Value)

/-- The exposure TODO: the abstract field `ML true ℓ₂ γ γ (SL h u32) []`, typed at the
    content index `{h}` against `ML γ u32`, is realized by appending the erased view
    `u32`; its image is then the field type itself, at every index. -/
example : Value.Realized D Γ
    (.mutLoan true ℓ₂ γ γ (.shrLoan (some h) (.lit (.int .u32))) [])
    (.mutLoan true ℓ₂ γ γ (.shrLoan (some h) (.lit (.int .u32))) [.lit (.int .u32)]) :=
  .mutLoan rfl rfl (Or.inr ⟨.lit (.int .u32), rfl, {some h},
    .shrLoanDrop ⟨some h, Finset.mem_singleton_self _, .refl rfl⟩ .refl⟩)

example : (Value.mutLoan true ℓ₂ γ γ (.shrLoan (some h) (.lit (.int .u32))) [.lit (.int .u32)]).toBC =
    .mutLoan (some γ) (.lit (.int .u32)) := by
  simp only [Value.toBC, latestFuture, BC.LftVar.ofOpt_some]

/-- Risk R2: an activated reserved loan with a live future `β = some _`, whose future
    `SL h u32` must lose its shared loan for the exposure at `∅`. The realization
    rewrites the future, keeping the payload. -/
example : Value.Realized D Γ
    (.activatedResLoan (some α) p c β (.shrLoan (some h) (.lit (.int .u32))) v_l ηr₁)
    (.activatedResLoan (some α) p c β (.lit (.int .u32)) v_l ηr₂) :=
  .activatedResLoan rfl rfl ⟨{some h},
    .shrLoanDrop ⟨some h, Finset.mem_singleton_self _, .refl rfl⟩ .refl⟩

example : (Value.activatedResLoan (some α) p c β (.lit (.int .u32)) v_l ηr₃).toBC =
    .resLoan (some α) p c β (.lit (.int .u32)) := by
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some]

end BorrowCheck.LLBCA

end
