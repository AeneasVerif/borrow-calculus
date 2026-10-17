module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyCapabilities

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem env_chain_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {n : Nat} {Ωs : List BC.Env} (hlen : Ωs.length = n + 1)
    (hzero : ∀ p ∈ Ωs[0].bindings, p.2.WellFormedV D Δ)
    (hstep : ∀ k (hk : k < n),
      (∀ p ∈ Ωs[k].bindings, p.2.WellFormedV D Δ) →
      ∀ p ∈ Ωs[k + 1].bindings, p.2.WellFormedV D Δ) :
    ∀ k (hk : k ≤ n), ∀ p ∈ Ωs[k].bindings, p.2.WellFormedV D Δ := by
  intro k
  induction k with
  | zero => intro hk; exact hzero
  | succ k ih => intro hk; exact hstep k (by omega) (ih (by omega))

/-- Transport the actual operand derivation and derive, rather than assume,
well-formedness of its result and every intermediate source environment. -/
theorem evalOp_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Ω Ω' : BC.Env} {op : BC.Operand} {τ : BC.Value}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hwf : ∀ υ : BC.Value, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hmove : ∀ υ : BC.Value, υ.isMoveable D Δ_d → (υ.subst σ).isMoveable D Δ)
    (hcopy : ∀ υ υ', BC.Copy Δ_d υ υ' → BC.Copy Δ (υ.subst σ) (υ'.subst σ))
    (h : BC.EvalOp D Δ_d Ξ Ω op τ Ω') :
    (∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_d) →
    BC.EvalOp D Δ Γ (substEnv σ Ω) (op.subst σ) (τ.subst σ) (substEnv σ Ω') ∧
      τ.WellFormedV D Δ_d ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_d := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

end BorrowCheck.LLBCA.Call

end
