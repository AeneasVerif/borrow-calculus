import BorrowCheck.LLBCA.Proofs.Typing.ToCompat

namespace BorrowCheck.LLBCA

theorem CompatType.toBC_shape {v : Value} {τ : BC.Value}
    (h : CompatType D v τ) :
    v.toBC.shape = τ.shape := by
  obtain ⟨τ_v, hto, hcompat⟩ := h
  exact congrArg BC.Value.shape hto.toBC_eq |>.trans
    hcompat.toShape

theorem HasType.toBC_shape {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    {τ : BC.Value} (h : HasType D Δ Γ v τ) :
    v.toBC.shape = τ.shape := by
  obtain ⟨τ_v, hto, hsub⟩ := h
  exact congrArg BC.Value.shape hto.toBC_eq |>.trans
    hsub.toCompat.toShape

theorem subtypeSequence.latestFuture_shape {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ Γ τ_f τs) :
    (latestFuture τ_f τs).shape = τ_f.shape := by
  induction τs generalizing τ_f with
  | nil =>
      rfl
  | cons τ τs ih =>
      exact (ih h.2).trans h.1.toCompat.toShape.symm

end BorrowCheck.LLBCA
