module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype

/-!
# The outer-view conjunct of FKS v2 across a retargeting

`RetargetedBindings.outerView_of_residual`: after a Reorg-Subtype retargeting, the outer-view
conjunct of `frozen_kill_steps` (FKS v2) holds at the kept borrows by the source's, at the borrows of
a forgettable content by Forgettable-MutableBorrow, and at the residual ones by the step's own
obligation. Moved here from `Call/Frame/OuterP7dV2.lean` (design v17.1 §6 Q2) so that the Reorg-side
consumers can use it. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The outer-view conjunct of FKS v2 across a retargeting**: kept borrows keep the source's
    kill-step at their current lifetime, borrows of a forgettable content get it from
    Forgettable-MutableBorrow, the residual ones are `hres3`. -/
theorem RetargetedBindings.outerView_of_residual {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hD : D.WellFormed)
    (hbindings : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings)
    (hcl : ∀ p ∈ Ω.bindings, p.2.UnfoldedClean)
    (hdrop : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hv2 : Env.FrozenKillStepsV2 D Δ Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hres3 : ∀ (π' : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → ¬ Ω'.VisiblePath π' →
      Ω'.OutsideCurFrame π' → α₀ ∉ Ω'.hidden.toFinset →
      (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
      Env.RetargetResidual D Δ Γ Ω Ω' π' ⟨ℓ, α₀, some a, τ_p_0, τ_p, w'.toBC⟩ →
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p) :
    ∀ (π' : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') ∧ ¬ Ω'.VisiblePath π' ∧
      Ω'.OutsideCurFrame π' ∧ α₀ ∉ Ω'.hidden.toFinset ∧
      (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p := by
  rintro π' ℓ α₀ a τ_p_0 τ_p w' ⟨hr, hnv, hout, hα₀, ha⟩
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω := hbindings.hctx_eq
  have hrd : ∀ {v' : Value} {b : Binder}, Ω'.bindings[π'.pos]? = some (b, v') →
      Read v' π'.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := fun htgt => by
    cases hr with
    | base hl hrd =>
        simp only [Env.lookup, htgt, Option.map_some, Option.some.injEq] at hl
        subst hl
        exact hrd
  rcases hbindings.keptFrom_or_residual hD hcl hdrop hr hnv with hk | hk | hk | hk
  · obtain ⟨b, v, v', hsrc, htgt, P, w, hrP, hnP, hwP, -, -⟩ := hk
    change w.toBC = w'.toBC at hwP
    have hnvis : ¬ Ω.VisiblePath ⟨π'.pos, P⟩ := by
      rintro ⟨x, u, hu, hvu⟩
      change Ω.bindings[π'.pos]? = _ at hu
      rw [hsrc] at hu
      cases hu
      rcases hnP with hn | hn
      · cases hn
      · exact hn hvu
    have hout₀ : Ω.OutsideCurFrame ⟨π'.pos, P⟩ := by
      unfold Env.OutsideCurFrame at hout ⊢
      rw [← hcur]
      exact hout
    have hα₀' : α₀ ∉ Ω.hidden.toFinset := by
      rwa [← hbindings.hidden_eq]
    have hk₀ := hv2.2 ⟨π'.pos, P⟩ ℓ α₀ a τ_p_0 τ_p w
      ⟨.base (by simp [Env.lookup, hsrc]) hrP, hnvis, hout₀, hα₀', ha⟩
    unfold HasType at hk₀ ⊢
    rw [hW, ← hwP]
    exact hk₀
  · obtain ⟨b, v', htgt, -, c, R, w, Α, inside, hf, hcl', hv, hrc, hw, -⟩ := hk
    change w.toBC = w'.toBC at hw
    have hsub : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some a)) ∅ w'.toBC τ_p :=
      hw ▸ Forgettable.visibleAlong_mutBorrow hf hcl' hv hrc
    unfold HasType
    rw [hW]
    exact hsub
  · obtain ⟨v', htgt, -, hf, hcl', hv⟩ := hk
    have hsub : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some a)) ∅ w'.toBC τ_p :=
      Forgettable.visibleAlong_mutBorrow hf hcl' hv (hrd htgt)
    unfold HasType
    rw [hW]
    exact hsub
  · exact hres3 π' ℓ α₀ a τ_p_0 τ_p w' hr hnv hout hα₀ ha hk

end BorrowCheck.LLBCA

end
