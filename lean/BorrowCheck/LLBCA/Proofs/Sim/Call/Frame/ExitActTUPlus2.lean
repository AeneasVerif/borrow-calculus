module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ExitActTUKit120

/-!
# ACT-TU⁺ across the End exit's steps (round m118A)

`reports/bc3-wI-m115.md` Checkpoint 3.2 (plan P3). The End exit pass threads ACT-TU⁺
(`Env.TrackedActUnimaged_m96C`) from its entry (round m118A: the full caller carry of a live step
is given under ACT-TU⁺ at its source, `Env.ExitLiveStepCarryE_m115I`), so each of its steps must
keep ACT-TU⁺: the pins of policy P (`Env.PinStable`), the cascade steps
(`Env.ExitCascadeStep`), the terminal WRAP (`Env.ExitWrapStep`), WRAP-V (`Env.ExitWrapVStep`) and
WRAP-DR (`Env.ExitWrapDRStepG`). `Env.ActTUExitStable_m118A` states it for one tracked family.
Round m120A (plan P3): proved (`Env.actTUExitStable_m118A`), from the write kit
`Call/Frame/ExitActTUKit120.lean`: every step writes one node of one of the kit's two classes.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only (round m118A): **the End exit's steps keep ACT-TU⁺ for the family `(L, Φ)`**: the
    pins of policy P, and every cascade, WRAP, WRAP-V and WRAP-DR step from a state with
    `sim_inv`'s core and the pin premises. -/
def Env.ActTUExitStable_m118A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (L Φ : Nat → Finset Lifetime) : Prop :=
  Env.PinStable Γ (Env.TrackedActUnimaged_m96C D L Φ) ∧
  ∀ Ω Ω' : Env, Env.SimInvariantCore D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
    (Env.ExitCascadeStep D Δ Γ Ω Ω' ∨ Env.ExitWrapStep D Δ Γ Ω Ω' ∨
      Env.ExitWrapVStep D Δ Γ Ω Ω' ∨ Env.ExitWrapDRStepG D Δ Γ Ω Ω') →
    Env.TrackedActUnimaged_m96C D L Φ Ω → Env.TrackedActUnimaged_m96C D L Φ Ω'

/-- A folded value is not passable. -/
theorem Value.actTUNoPass_adtFolded_m120A {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} :
    (Value.adt T n false h τs vs ηs ζ φ).ActTUNoPass_m120A :=
  ⟨fun e P hv => by
      cases e with
      | _ => simp [Value.VisibleAlong] at hv,
    fun e P hs => by
      cases e with
      | _ => simp [Value.LoanSpineAlong] at hs,
    rfl, fun _ _ _ _ _ _ he => by cases he⟩

/-- A `⊥` value is not passable. -/
theorem Value.actTUNoPass_bot_m120A {o : Option Value} {τ : BC.Ty} :
    (Value.bot o τ).ActTUNoPass_m120A :=
  ⟨fun e P hv => by simp [Value.VisibleAlong] at hv,
    fun e P hs => by simp [Value.LoanSpineAlong] at hs, rfl, fun _ _ _ _ _ _ he => by cases he⟩

/-- A pinned mutable borrow is not passable. -/
theorem Value.actTUNoPass_pinned_m120A {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {v : Value} :
    (Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v).ActTUNoPass_m120A :=
  ⟨fun e P hv => by simp [Value.VisibleAlong] at hv,
    fun e P hs => by simp [Value.LoanSpineAlong] at hs, rfl, fun _ _ _ _ _ _ he => by cases he⟩

/-- A virtual mutable loan is not passable. -/
theorem Value.actTUNoPass_vml_m120A {α₀ α : Lifetime} {v : Value} {τ_f : BC.Ty}
    {τs : List BC.Ty} : (Value.virtualMutLoan α₀ α v τ_f τs).ActTUNoPass_m120A :=
  ⟨fun e P hv => by simp [Value.VisibleAlong] at hv,
    fun e P hs => by simp [Value.LoanSpineAlong] at hs, rfl, fun _ _ _ _ _ _ he => by cases he⟩

/-- A dead wrap is not passable. -/
theorem Value.DeadWrapOf.actTUNoPass_m120A {d m : Value} (h : d.DeadWrapOf m) :
    d.ActTUNoPass_m120A := by
  rcases h with ⟨β, τ'_p, τ'_c, rfl⟩ | ⟨β, τ', rfl⟩
  · exact ⟨fun e P hv => by simp [Value.VisibleAlong] at hv,
      fun e P hs => by simp [Value.LoanSpineAlong] at hs, rfl,
      fun _ _ _ _ _ _ he => by cases he⟩
  · exact ⟨fun e P hv => by simp [Value.VisibleAlong] at hv,
      fun e P hs => by simp [Value.LoanSpineAlong] at hs, rfl,
      fun _ _ _ _ _ _ he => by cases he⟩

/-- **The End exit's steps keep ACT-TU⁺** (round m118A's statement; proved in round m120A, plan P3
    of `reports/bc3-wI-m115.md`, Checkpoint 3.2; what remained of the deleted residue
    `Env.exitStep_outerKillCarry_TODO` inside the exit pass, its entry being the bridging row
    `Env.P3DTransportOpen.actTuAtExit_m115I`). Every step writes one node `x` over a node `y` at a
    path `W` of a named binding, `Ω' = Ω.update i out`, and the pair is of one of the two classes
    of `Value.ActTUWriteCls_m120A`: `x` not passable (PIN: a pinned borrow; the activated WRAP,
    WRAP-V and activated WRAP-DR: a `⊥`, a virtual mutable loan or a dead wrap at `Q ++ loan :: P`
    (`Env.ActNormStep.readWrite`); LOWER, NORM-FN, ActLOWER, P-DEMOTE, the field WRAP and the
    field WRAP-DR: the folded value at `Q`), or `x` the replaced mutable borrow with the view `∅`
    (ActNORM, at `Q ++ loan :: P`). `Env.TrackedActUnimaged_m96C.update_m120A` pulls ACT-TU⁺ back
    across such a write. No premise of the steps beyond their write is used. -/
theorem Env.actTUExitStable_m118A (Γ : BC.LftCtx) (L Φ : Nat → Finset Lifetime) :
    Env.ActTUExitStable_m118A D Δ Γ L Φ := by
  refine ⟨?_, ?_⟩
  · intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hrr _ hw hTU
    cases hw with
    | base hl hwr hΩ =>
        have hroot : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
        rw [hroot, Option.some.injEq] at hl
        subst hl hΩ
        exact hTU.update_m120A hget hrr hwr (.inl Value.actTUNoPass_pinned_m120A)
  · intro Ω Ω' _ _ hstep hTU
    rcases hstep with ⟨i, hL | hN | hA | hAL | hDm⟩ | hW | hV | ⟨hDR, -⟩
    · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁,
        τs₁, vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, -, -, -, -, -, -, -, -,
        rfl⟩ := hL
      exact hTU.update_m120A hget hrK hwK (.inl Value.actTUNoPass_adtFolded_m120A)
    · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
        f', act, hget, -, hrK, hwK, -, -, -, -, -, -, -, -, rfl⟩ := hN.toF
      exact hTU.update_m120A hget hrK hwK (.inl Value.actTUNoPass_adtFolded_m120A)
    · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
        hc, -, -, hrc, hwP, -, -, -, -, rfl⟩ := hA
      obtain ⟨hrA, hwA, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
      exact hTU.update_m120A hget hrA hwA (.inr ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl⟩)
    · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
        c, f', hget, -, hrK, hwK, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hAL
      exact hTU.update_m120A hget hrK hwK (.inl Value.actTUNoPass_adtFolded_m120A)
    · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
        vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, -, -, -, -, -, -, -, rfl⟩ := hDm.toF
      exact hTU.update_m120A hget hrK hwK (.inl Value.actTUNoPass_adtFolded_m120A)
    · rcases hW with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -,
          -, hrc, hwP, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ |
        ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -, hrK,
          hwK, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩
      · obtain ⟨hrA, hwA, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
        exact hTU.update_m120A hget hrA hwA (.inl Value.actTUNoPass_bot_m120A)
      · exact hTU.update_m120A hget hrK hwK (.inl Value.actTUNoPass_adtFolded_m120A)
    · obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, -, hrK, hwK, hs, hc, -, -,
        hrc, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := hV
      obtain ⟨hrA, hwA, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
      exact hTU.update_m120A hget hrA hwA (.inl Value.actTUNoPass_vml_m120A)
    · rcases hDR with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, -, hrK, hwK, hs, hc, -, -,
          hrc, hdw, hwP, -, -, -, -, -, -, rfl⟩ |
        ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', m, d, hget, -, hrK, hwK,
          -, -, -, -, -, -, -, -, -, -, -, rfl⟩
      · obtain ⟨hrA, hwA, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
        exact hTU.update_m120A hget hrA hwA (.inl hdw.actTUNoPass_m120A)
      · exact hTU.update_m120A hget hrK hwK (.inl Value.actTUNoPass_adtFolded_m120A)

end BorrowCheck.LLBCA

end
