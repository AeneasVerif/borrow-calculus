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
/-- Anonymous droppability survives a weakening in which the hidden lifetimes of `Ω` are live
    (the target is extended by them). -/
theorem Env.AnonDroppable.mono {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (h : Env.AnonDroppable D Δ Γ Ω)
    (hX : ∀ η ∈ Ω.hidden, η ∈ Γ'.live :=
      by exact fun η hη => (BC.LftCtx.extend_nil_live _ _ η).2 (Or.inr hη)) :
    Env.AnonDroppable D Δ Γ' Ω := by
  intro b v hmem hb
  exact (h hmem hb).mono_of_hidden hΓΓ'
    (fun η hη _ => hX η (List.mem_flatMap.mpr ⟨_, hmem, hη⟩))
end BorrowCheck.LLBCA

end
