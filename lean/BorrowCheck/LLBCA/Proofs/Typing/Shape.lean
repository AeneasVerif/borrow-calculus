module

public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat

@[expose] public section

namespace BorrowCheck.LLBCA

theorem CompatType.toBC_shape {v : Value} {τ : BC.Value}
    (h : CompatType D v τ) :
    v.toBC.shape = τ.shape :=
  BC.Compat.toShape h

private theorem HasType.toBC_shape {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {v : Value} {τ : BC.Value} (h : HasType D Δ Γ Α v τ) :
    v.toBC.shape = τ.shape :=
  BC.Subtype.toShape h

end BorrowCheck.LLBCA

end
