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
    exact BC.LftLe.not_le_none hα (hle.2.2 _ _ (.deadLe (.mem hdead)))
  · exact hle.1

/-- The fixed-point context of BC's `Eval-Loop` as an LLBCα context: the hidden
    lifetimes are those of the entry context (LLBCα `Γ ≤ Γ_f` keeps them). -/
def LftCtx.loopCtx (Γ : LftCtx) (Γ_f : BC.LftCtx) : LftCtx where
  toLftCtx := Γ_f
  hidden := Γ.hidden

/-- The first point of `hidden_wf` at the fixed-point context of a loop, when the
    fixed point neither freezes nor constrains a hidden lifetime. -/
theorem LftCtx.loopCtx_hidden {Γ : LftCtx} {Γ_f : BC.LftCtx} (hle : BC.LftCtx.Le Γ Γ_f)
    (hhid : Γ.hidden ⊆ Γ.live)
    (hΓfH : Γ.hidden ∩ Γ_f.frozen = ∅ ∧
      ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ_f.constraints → α ∉ Γ.hidden ∧ β ∉ Γ.hidden) :
    (Γ.loopCtx Γ_f).HiddenCtxWf :=
  ⟨fun α hα => hle.1 α (hhid hα), hΓfH⟩

/-- The guarded BC entry has an actual checked LLBCα subtype realization at
    the source context, with the exact image and counted acyclicity. Context
    transport is separate: the operational subtype premise uses source Γ. -/
theorem Env.exists_loop_entry_source
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Γ_f : BC.LftCtx}
    {Ω : Env} {Ω_f : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hle : BC.LftCtx.Le Γ Γ_f)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_f)
    (hall : BC.Env.AllValidLifetimes Γ_f Ω_f)
    (havoid : ∀ p ∈ Ω_f.bindings, ∀ z ∈ Γ.hidden, z ∉ p.2.lifetimes) :
    ∃ Ω₁,
      EnvSubtype D Δ Γ Ω Ω₁ ∧
      Env.SimInvariant D Δ Γ [] Ω₁ ∧
      Ω₁.toBC = Ω_f := by
  have hlive := LftCtxWellFormed.live_eq_of_le hle
  have hallSource : BC.Env.AllValidLifetimes Γ Ω_f := by
    intro p hp
    exact BC.Value.AllValidLifetimes.monoLive
      (fun α hα => by simpa only [BC.LftLive, hlive] using hα) (hall p hp)
  have hD := hinv.core.wellFormedAndLive.declsWf
  obtain ⟨Ω₁, hbindings, hstep, hinv₁, hto⟩ :=
    Env.exists_retargeted_subtype hinv hsub hallSource havoid hD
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
      obtain ⟨hseal, hinv, σ, hσ, hmem⟩ := h
      cases r with
      | unit => cases hlift
      | «return» =>
          simp only [Outcome.lift, Option.some.injEq] at hlift
          subst o'
          exact ⟨hseal, hinv, σ, hσ, _, hmem, rfl⟩
      | «break» n =>
          cases n with
          | zero =>
              simp only [Outcome.lift, Option.some.injEq] at hlift
              subst o'
              exact ⟨hseal, hinv, σ, hσ, _, hmem, rfl⟩
          | succ n =>
              simp only [Outcome.lift, Option.some.injEq] at hlift
              subst o'
              exact ⟨hseal, hinv, σ, hσ, _, hmem, rfl⟩
      | «continue» n =>
          cases n with
          | zero => cases hlift
          | succ n =>
              simp only [Outcome.lift, Option.some.injEq] at hlift
              subst o'
              exact ⟨hseal, hinv, σ, hσ, _, hmem, rfl⟩

end BorrowCheck.LLBCA

end
