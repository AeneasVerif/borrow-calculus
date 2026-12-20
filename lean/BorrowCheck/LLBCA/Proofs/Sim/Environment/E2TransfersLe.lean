module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Transfers
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FormTransfer

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- **The weakening instance of `Env.FormsTransfer`**: a step that weakens the context
    (`Ctx.Le Γ Γ'`, the hidden lifetimes not live in `Γ`) and leaves the hidden extension unchanged
    (`Env.hctx Γ' Ω' = Env.hctx Γ' Ω`, e.g. the same hidden lifetimes and anchors) transfers
    forms (`HasType.hctx_of_le`). -/
theorem Env.FormsTransfer.of_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (hhw : Env.HiddenWf Γ Ω) (hle : BC.Ctx.Le Γ Γ')
    (hup : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∈ Γ'.live)
    (hctx : Env.hctx Γ' Ω' = Env.hctx Γ' Ω) :
    Env.FormsTransfer D Δ Γ Γ' Ω Ω' := by
  intro w τ hf
  rw [hctx]
  exact HasType.hctx_of_le hhw hle hup hf

end BorrowCheck.LLBCA

end
