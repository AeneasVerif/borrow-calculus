module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

@[expose] public section

namespace BorrowCheck.LLBCA

theorem relatedMutb.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ') {α_l₀ α_b₀ : Lifetime}
    {τ_f τ_p : BC.Value} (hw : BC.Value.WellFormed D Δ.toBC τ_p)
    (h : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb D Δ Γ' α_l₀ α_b₀ τ_f τ_p :=
  ⟨h.1, h.2.mono_ext hD hΓΓ' hw⟩

/-- The persistent bindings of the core invariant are well formed. -/
theorem Env.CoreSimInvariant.bindings_wf {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} (h : Env.CoreSimInvariant D Δ Γ held Ω) :
    ∀ p ∈ Ω.bindings, ∃ Γ₀ Α₀ ad, p.2.WellFormed D Δ Γ₀ Α₀ ad := fun p hp =>
  ⟨Γ, ∅, false, h.wellFormedAndLive.bindingsWf p (by simp [hp])⟩

theorem Env.AnonDroppable.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (hwf : ∀ p ∈ Ω.bindings, ∃ Γ₀ Α₀ ad, p.2.WellFormed D Δ Γ₀ Α₀ ad)
    (h : Env.AnonDroppable D Δ Γ Ω) :
    Env.AnonDroppable D Δ Γ' Ω := by
  intro b v hmem hb
  exact (h hmem hb).mono hD hΓΓ' hΓ'Γ (hwf _ hmem)
end BorrowCheck.LLBCA

end
