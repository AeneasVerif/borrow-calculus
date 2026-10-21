module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

@[expose] public section

namespace BorrowCheck.LLBCA

theorem relatedMutb.mono {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts) {α_l₀ α_b₀ : Lifetime}
    {τ_f τ_p : BC.Value}
    (h : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p) (hA : AnchorT Γ Γ' := by anchorT_tac)
    (hd : GhostsDropDead Γ'.toLftCtx Γ.ghosts Γ'.ghosts := by dropDead_tac) :
    relatedMutb D Δ Γ' α_l₀ α_b₀ τ_f τ_p :=
  ⟨h.1, h.2.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1⟩
theorem Env.AnonDroppable.mono {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts)
    (h : Env.AnonDroppable D Δ Γ Ω) (hA : AnchorT Γ Γ' := by anchorT_tac)
    (hd : GhostsDropDead Γ'.toLftCtx Γ.ghosts Γ'.ghosts := by dropDead_tac) :
    Env.AnonDroppable D Δ Γ' Ω := by
  intro b v hmem hb
  exact (h hmem hb).transport_pm_le hΓΓ' hO1 hA
end BorrowCheck.LLBCA

end
