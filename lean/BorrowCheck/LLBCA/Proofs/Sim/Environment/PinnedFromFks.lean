module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # `pinned_dead_forms` from `frozen_kill_steps` (round 11)

Every subject of `pinned_dead_forms(𝒟, Δ, Γ, Ω)` (a dead plain mutable borrow entering a pinned or
cyclic mutable borrow's content, with `α₀ ∈ hidden(Ω) \ prot(Γ, Ω)`, not inside a folded value hiding
its chain) is a subject of the first clause of `frozen_kill_steps` (v1, `Env.FrozenKillStepsV1`): a
position entering a pinned content is not visible (`Env.EntersPinnedContent.not_visiblePath_w2`), and
the conclusion for `α = none` is the same give-back typing in `Γ^Ω`. So a producer whose target has
`frozen_kill_steps` has `pinned_dead_forms` (`Env.PinnedDeadForms.of_fksV1`), and `pinned_dead_forms` is
a derived conjunct of `sim_inv` (`Env.SimInvariant.pinnedDeadForms`, round 12). -/

/-- A visible path does not enter the content of a pinned or cyclic mutable borrow. -/
theorem Env.EntersPinnedContent.not_visiblePath_w2 {Ω : Env} {π : Path}
    (h : Ω.EntersPinnedContent π) : ¬ Ω.VisiblePath π := by
  rintro ⟨x, v, hb, hv⟩
  obtain ⟨b, root, P₁, e, P₂, u, hb', hπ, hu, hpc⟩ := h
  rw [hb] at hb'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  rw [hπ] at hv
  have hvu : u.VisibleAlong (e :: P₂) := Value.visibleAlong_append_read hv hu
  rcases hpc with ⟨ℓ, α₀, β, τ_p_0, τ_p, τ_c, w, rfl⟩ | ⟨ℓ, Α_c, β, τ_p_0, τ_c_0, τ_p, τ_c, w, rfl⟩
  · simp [Value.VisibleAlong] at hvu
  · simp [Value.VisibleAlong] at hvu

/-- **`pinned_dead_forms` from the first clause of `frozen_kill_steps`.** -/
theorem Env.PinnedDeadForms.of_fksV1 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (h : Env.FrozenKillStepsV1 D Δ Γ Ω) : Env.PinnedDeadForms D Δ Γ Ω :=
  fun π_b ℓ α₀ τ_p_0 τ_p w hr hent hα hex =>
    (h π_b ℓ α₀ none τ_p_0 τ_p w ⟨hr, hent.not_visiblePath_w2, .inl hα, hex⟩).1 (.inl rfl)

/-- **`pinned_dead_forms(𝒟, Δ, Γ, Ω_H)` of a simulation state** (`doc/Proofs/llbca.typ`,
    § Self-referential values; derived, not a field of `Env.SimInvariant`): from
    `frozen_kill_steps(𝒟, Δ, Γ, Ω_H)` (`frozenKillStepsRef`) alone, by `Env.PinnedDeadForms.of_fksV1`. -/
theorem Env.SimInvariant.pinnedDeadForms {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) :
    Env.PinnedDeadForms D Δ Γ (Env.consAnonList held Ω) :=
  Env.PinnedDeadForms.of_fksV1 h.frozenKillStepsRef.toInternal.v1.1

end BorrowCheck.LLBCA

end
