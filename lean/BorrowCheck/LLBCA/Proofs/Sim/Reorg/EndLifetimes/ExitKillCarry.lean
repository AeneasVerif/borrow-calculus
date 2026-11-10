module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLive
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.WriteProvenance

/-!
# The caller kill-step carry across the End-exit pins (design v17 R18.4 (1))

`Call.Env.KillCarry.endPinsExit` is `end_pins_exit_carry` in the shape of w1's explicit
hypothesis `Env.EndPinsExitCarry` (`MetadataChoice`): the variable payloads' frozenness instead of
their read-back, and the tracked families bounded by a set `F` of frozen lifetimes, restricted at
each depth `k` to `Ar k` (the arrival-only carry, `reports/bc3-assess-g17.md` §4 (i) 2,
depth-indexed per `reports/bc3-swap-l7l8-aliases.md` Round 64). Its live steps are the
explicit hypothesis `Env.ExitLiveStepCarry` (`reports/bc3-migrate-P3.md` Round 77).
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- **`KillCarry` across `end_pins_exit`** (design v17 R18.1, R18.4 (1)). -/
theorem Env.KillCarry.endPinsExit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {F : Finset Lifetime} {Ar : Nat → Lifetime → Prop} (hlc : Env.ExitLiveStepCarry D Δ Γ Ar)
    (hF : F ⊆ Γ.frozen) :
    ∀ Ω : Env, Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
      (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
      ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
        FrameTransport Ω.outFrames Ω₁.outFrames ∧
        (∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
        ∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ F ∧ Ar k a) →
          Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁ := by
  intro Ω hpend hpre hvars
  obtain ⟨Ω₁, hr, hs, hto, hft, -, -, hvar, hkc⟩ := end_pins_exit_carry hlc _ Ω rfl hpend hpre
  exact ⟨Ω₁, hr, hs, hto, hft,
    binding_var_frozen_iff.mpr fun hx => binding_var_frozen_iff.mp hvars (hvar hx),
    fun L Φ hL => hkc L Φ fun k a ha => ⟨hF (hL k a ha).1, (hL k a ha).2⟩⟩

end BorrowCheck.LLBCA.Call

end
