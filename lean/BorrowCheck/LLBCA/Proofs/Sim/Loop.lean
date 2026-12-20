/-
  Loop-entry validity and outcome lifting for the guarded simulation.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Access
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RetargetAcyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForget


@[expose] public section

namespace BorrowCheck.LLBCA

/-- A well-formed larger context cannot revive a source-dead lifetime:
    context inclusion preserves its constraint to the empty lifetime. -/
theorem LftCtxWellFormed.live_eq_of_le {Γ Γ' : BC.LftCtx}
    (hle : Γ.Le Γ') :
    Γ'.live = Γ.live := by
  apply Finset.Subset.antisymm
  · intro α hα
    by_contra hdead
    obtain ⟨β, hβ⟩ := BC.Lifetime.exists_fresh Γ'.live
    exact hβ (BC.LftLe.live (hle.2.2 α β (.deadLe (.dead rfl hdead))) hα)
  · exact hle.1

/-- The guarded BC entry has an actual checked LLBCα subtype realization at
    the source context, with the exact image and counted acyclicity. Context
    transport is separate: the operational subtype premise uses source Γ. -/
theorem Env.exists_loop_entry_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_f : BC.LftCtx}
    {Ω : Env} {Ω_f : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hle : Γ.Le Γ_f)
    (hsub : BC.Env.Subtype D Δ.toBC Γ Ω.toBC Ω_f)
    (hall : BC.Env.ValidLifetimes Γ_f Ω_f)
    (hup_r' : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ Ω_f.bindings → β ∉ τ.lifetimes) :
    ∃ Ω₁,
      EnvSubtype D Δ Γ Ω Ω₁ ∧
      Env.SimInvariant D Δ Γ [] Ω₁ ∧
      Ω₁.toBC = Ω_f := by
  have hlive := LftCtxWellFormed.live_eq_of_le hle
  have hallSource : BC.Env.ValidLifetimes Γ Ω_f := by
    intro p τ hp
    exact BC.Ty.ValidLifetimes.monoLive
      (fun α hα => by simpa only [BC.LftLive, hlive] using hα) (hall p τ hp)
  have hD := hinv.core.wellFormedAndLive.declsWf
  obtain ⟨Ω₁, hbindings, hstep, hinv₁, hto⟩ :=
    Env.exists_retargeted_subtype hinv hsub hallSource hD hup_r'
  exact ⟨Ω₁, hstep, hinv₁, hto⟩

/-- Lifting a non-continuing body outcome preserves its exact simulation
    state and places its BC image in the lifted outcome set. -/
theorem Outcome.Sim.lift
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Out : Set BC.Outcome}
    {o o' : Outcome} (h : o.Sim D Δ Out) (hlift : o.lift = some o') :
    o'.Sim D Δ {r | ∃ q ∈ Out, q.lift = some r} := by
  cases o with
  | outOfFuel =>
      simp only [Outcome.lift, Option.some.injEq] at hlift
      subst o'
      trivial
  | abort =>
      simp only [Outcome.lift, Option.some.injEq] at hlift
      subst o'
      trivial
  | state r Γ Ω =>
      obtain ⟨hinv, Γ_bc, σ, hcons, hfrz, hiso, hval, hσ, hmem⟩ := h
      cases r with
      | unit => cases hlift
      | «return» =>
          simp only [Outcome.lift, Option.some.injEq] at hlift
          subst o'
          exact ⟨hinv, Γ_bc, σ, hcons, hfrz, hiso, hval, hσ, _, hmem, rfl⟩
      | «break» n =>
          cases n with
          | zero =>
              simp only [Outcome.lift, Option.some.injEq] at hlift
              subst o'
              exact ⟨hinv, Γ_bc, σ, hcons, hfrz, hiso, hval, hσ, _, hmem, rfl⟩
          | succ n =>
              simp only [Outcome.lift, Option.some.injEq] at hlift
              subst o'
              exact ⟨hinv, Γ_bc, σ, hcons, hfrz, hiso, hval, hσ, _, hmem, rfl⟩
      | «continue» n =>
          cases n with
          | zero => cases hlift
          | succ n =>
              simp only [Outcome.lift, Option.some.injEq] at hlift
              subst o'
              exact ⟨hinv, Γ_bc, σ, hcons, hfrz, hiso, hval, hσ, _, hmem, rfl⟩

end BorrowCheck.LLBCA

end
