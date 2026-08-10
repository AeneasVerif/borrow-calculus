import BorrowCheck.LLBCA.Proofs.Sim.Invariant

namespace BorrowCheck.LLBCA

variable {Ξ : TyVarCtx}

theorem relatedMutb.mono {Γ Δ : BC.LftCtx}
    (hΓΔ : BC.Ctx.Le Γ Δ) {α_l₀ α_b₀ : Lifetime}
    {τ_f τ_p : BC.Value}
    (h : relatedMutb Ξ Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb Ξ Δ α_l₀ α_b₀ τ_f τ_p :=
  ⟨h.1, h.2.mono hΓΔ⟩

theorem Env.AnonDroppable.mono {Γ Δ : BC.LftCtx} {Ω : Env}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : Env.AnonDroppable Ξ Γ Ω) :
    Env.AnonDroppable Ξ Δ Ω := by
  intro b v hmem hb
  exact (h hmem hb).mono hΓΔ

end BorrowCheck.LLBCA
