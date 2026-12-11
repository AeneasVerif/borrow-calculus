module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRaise
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedNotExposed

/-!
# P3-N across the fold pass's RAISE (round m250A)

Lemma (l′) of `Reorg/FoldPassRaise.lean`: P3-N (`Env.TrackedUnexposed`, any family) across a
certified outer RAISE, from clause 4 of the (N-form) certificate `Env.RaiseCert_m174C` alone — the
RAISE case of a P3-N twin of `Env.FoldPassMove.tuX_m144A` (m242C's `tuN`, plan P6). In its own
file because `Env.TrackedUnexposed.update` (`Call/Frame/TrackedNotExposed.lean`) lies downstream
of `Reorg/FoldPassRaise.lean`.

Proof-only; no rule, invariant, existing statement or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **Lemma (l′), N-form: P3-N across a certified RAISE, every family, from clause 4 alone**
    (round m250A; m242C's `Env.RaiseStepOuterN_m242C.tuN`, `Tests/M242CStatementsScratch.lean`):
    by `Env.TrackedUnexposed.update`: an exposed tracked borrow of the target is the source's
    borrow at the same position (`Write.mutBorrow_read_back_same`), with the same views, and it was
    exposed — on a folded spine (`Value.FoldedSpineAlong.write_back_same`), not deep below `⊥`
    (clause 4 through `Value.BelowBotD.write_raise_m224B`, contraposed), not in activated content
    (`Value.InArlArbContent.write_adtRaise_m177B`, contraposed). The family-relative clause 5 is
    not read. No row. -/
theorem Env.RaiseStepOuter_m174C.tuN_m250A {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hstep : Env.RelaxStepAtDepthF D Δ Γ i Ω Ω') (hcert : Env.RaiseCert_m174C D Δ Γ i Ω Ω')
    (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -,
    rfl⟩ := hstep
  obtain ⟨-, -, -, hloc⟩ := hcert x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P T₁ n₁ αs₁ αs'₁
    θ₁ τs₁ τs'₁ vs₁ ηs₁ φ₁ f' hget hrK hwK rfl hrc hwP
  obtain ⟨hrd, hwr⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
  have hS : ∀ Y, (Value.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁).FoldedSpineAlong Y →
      (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).FoldedSpineAlong Y := by
    intro Y hY
    cases Y with
    | nil => simp [Value.FoldedSpineAlong]
    | cons e Y =>
        cases e with
        | field j => simpa [Value.FoldedSpineAlong] using hY
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  refine hP3.update hget fun d y _ S ℓ α₀ α τ_p_0 τ_p w hrr htr hx => ?_
  obtain ⟨α₁, w₀, hr₀, hα⟩ := Write.mutBorrow_read_back_same hrd hwr
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    (fun _ _ _ _ _ _ he => by cases he) hrr
  refine ⟨S, ℓ, α₀, α₁, τ_p_0, τ_p, w₀, hr₀, ?_,
    ⟨Value.FoldedSpineAlong.write_back_same hrd hwr hS hx.1,
      fun hb => hx.2.1 (hb.write_raise_m224B hwr hrd hloc),
      fun ha => hx.2.2 (ha.write_adtRaise_m177B hwr hrd)⟩⟩
  rcases hα with rfl | hSW
  · exact htr
  · subst hSW
    cases Read.det hwr.readback hrr

end BorrowCheck.LLBCA

end
