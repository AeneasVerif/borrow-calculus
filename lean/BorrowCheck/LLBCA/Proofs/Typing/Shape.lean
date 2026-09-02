module

public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat

@[expose] public section

namespace BorrowCheck.LLBCA

theorem CompatType.toBC_shape {v : Value} {τ : BC.Value}
    (h : CompatType D v τ) :
    v.toBC.shape = τ.shape := by
  obtain ⟨τ_v, hto, hcompat⟩ := h
  exact congrArg BC.Value.shape hto.toBC_eq |>.trans
    hcompat.toShape

private theorem HasType.toBC_shape {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {v : Value} {τ : BC.Value} (h : HasType D Δ Γ Α v τ) :
    v.toBC.shape = τ.shape := by
  obtain ⟨τ_v, hto, hsub⟩ := h
  exact congrArg BC.Value.shape hto.toBC_eq |>.trans
    hsub.toShape

end BorrowCheck.LLBCA

end
