module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyRvalue
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyInstantiation

@[expose] public section

namespace BorrowCheck.LLBCA.Call



/-- A nested call transports its actual rule premises, including the nested
declaration's input/output substitution. -/
theorem evalCall_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Ω : BC.Env} {p : BC.Place} {f : String}
    {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand} {Out : Set BC.Outcome}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hwf : ∀ υ : BC.Value, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hvalid : ∀ υ : BC.Value, υ.AllLiveLifetimes Ξ → (υ.subst σ).AllLiveLifetimes Γ)
    (hmove : ∀ υ : BC.Value, υ.isMoveable D Δ_d → (υ.subst σ).isMoveable D Δ)
    (hcopy : ∀ υ υ', BC.Copy Δ_d υ υ' → BC.Copy Δ (υ.subst σ) (υ'.subst σ))
    (hsub : ∀ a b : BC.Value, a.WellFormedV D Δ_d → b.WellFormedV D Δ_d →
      BC.Subtype D Δ_d Ξ ∅ a b → BC.Subtype D Δ Γ ∅ (a.subst σ) (b.subst σ))
    (hforget : ∀ (a : BC.Value) inside, a.WellFormedV D Δ_d →
      BC.Forgettable D Δ_d Ξ ∅ inside a → BC.Forgettable D Δ Γ ∅ inside (a.subst σ))
    (hcallable : ∀ a : BC.Value, a.Callable D Δ_d Ξ → (a.subst σ).Callable D Δ Γ)
    (h : BC.EvalStmt D Δ_d Ξ Ω (.call p f αs τs ops) Out)
    (hw : ∀ q ∈ Ω.bindings, q.2.WellFormedV D Δ_d) :
    ∃ Ω', Out = {.abort, .state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ Γ (substEnv σ Ω)
        (.call p f (αs.map σ.applyLft) (τs.map (BC.Value.subst σ))
          (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit Γ (substEnv σ Ω')} ∧
      ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ_d := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

end BorrowCheck.LLBCA.Call

end
