module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

@[expose] public section

namespace BorrowCheck.LLBCA

theorem relatedMutb.mono {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    (hΓΓ' : BC.Ctx.Le Γ Γ') {α_l₀ α_b₀ : Lifetime}
    {τ_f τ_p : BC.Value}
    (h : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb D Δ Γ' α_l₀ α_b₀ τ_f τ_p :=
  ⟨h.1, h.2.mono hΓΓ'⟩
theorem Env.AnonDroppable.mono {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (h : Env.AnonDroppable D Δ Γ Ω) :
    Env.AnonDroppable D Δ Γ' Ω := by
  intro b v hmem hb
  exact (h hmem hb).mono hΓΓ'
end BorrowCheck.LLBCA

end
