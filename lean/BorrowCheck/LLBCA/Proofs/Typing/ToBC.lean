import BorrowCheck.LLBCA.Proofs.WellFormed
import BorrowCheck.LLBCA.Proofs.ToBC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem latestFuture_mem (τ_f : BC.Value) (τs : List BC.Value) :
    latestFuture τ_f τs ∈ τ_f :: τs := by
  induction τs generalizing τ_f with
  | nil => simp [latestFuture]
  | cons τ τs ih =>
      simp only [latestFuture]
      exact List.mem_cons_of_mem τ_f (ih τ)

/-- A well-formed value admits its deterministic BC conversion as a shared view. -/
theorem Value.WellFormed.shared_toBC {Γ : LftCtx} {v : Value}
    (hwf : v.WellFormed Γ) :
    SharedSubtypeVT Γ v v.toBC :=
  match v with
  | .lit lv => .lit rfl rfl
  | .pair v₁ v₂ =>
      .pair rfl rfl
        (Value.WellFormed.shared_toBC hwf.1)
        (Value.WellFormed.shared_toBC hwf.2)
  | .mutLoan ℓ α₀ α τ_f τs =>
      .mutLoan rfl hwf.1 (latestFuture_mem τ_f τs)
        (BC.SharedSubtype.refl rfl)
  | .mutBorrow ℓ α₀ α τ_p v =>
      .mutBorrow rfl rfl hwf.1 BC.Compat.refl
        (Value.WellFormed.shared_toBC hwf.2.2)
  | .deadMutBorrow α τ_p τ_c v_inner =>
      .deadMutBorrow rfl rfl (BC.LftLe.refl rfl)
        BC.Compat.refl (BC.SharedSubtype.refl rfl)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan rfl hwf.2.1 (latestFuture_mem τ_f τs)
        (BC.SharedSubtype.refl rfl)
  | .fakeMutLoan α v =>
      .fakeMutLoan rfl rfl (BC.LftLe.refl rfl)
        (Value.WellFormed.shared_toBC hwf)
  | .shrLoan ℓ α v =>
      .shrLoan rfl rfl (BC.LftLe.refl rfl)
        (Value.WellFormed.shared_toBC hwf)
  | .shrBorrow ℓ P α₀ τ₀ α τ =>
      .shrBorrow rfl rfl hwf.1 hwf.2
  | .deadShrBorrow α τ v_inner =>
      .deadShrBorrow rfl rfl (BC.LftLe.refl rfl)
        (BC.SharedSubtype.refl rfl)
  | .box v =>
      .box rfl rfl (Value.WellFormed.shared_toBC hwf)
  | .bot v τ =>
      .botBot rfl rfl BC.Compat.refl
termination_by sizeOf v
decreasing_by
  repeat' (simp only [Value.pair.sizeOf_spec, Value.mutBorrow.sizeOf_spec,
    Value.fakeMutLoan.sizeOf_spec,
    Value.shrLoan.sizeOf_spec, Value.box.sizeOf_spec]; omega)

end BorrowCheck.LLBCA
