module

public import BorrowCheck.LLBC.Proofs.Sim.Program

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem initialized_body {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₁ : BC.LftCtx}
    {Ω Ω_c Ω_e : Env} {Ω_l : LLBC.Env} {n m : Nat}
    {f : String} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List BC.Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
    {Ωs : Nat → Env} {υs : Nat → Value} {o_b : Outcome}
    (hd : D.HasFunDecl f f_d) (hα : αs.length = f_d.lifetimes.length)
    (hτ : τs.length = f_d.typeVars.length)
    (hwargs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (hm : m = ops.length) (hi : m = f_d.inputs.length)
    (hsl : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hst : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hz : Ωs 0 = Ω)
    (hops : ∀ k < m, ∀ op, ops[k]? = some op →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
        op (υs k) (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1))))
    (hinputs : ∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      HasType D Δ Γ ∅ (υs k) (τ.subst σ))
    (hfresh : SubstFresh σ f_d Γ αs τs (Ωs m)) (hΓ : Γ₁ = Γ.freeze)
    (hsub : EnvSubtype D Δ Γ₁
      ((FunDecl.envCall f_d σ υs).pushCallFrame (Ωs m)) Ω_e)
    (hframe : Ω_e = Ω_c.pushCallFrame (Ωs m))
    (ih : BlockSimulation D Δ Γ₁ Ω_e n (BC.Block.subst σ f_d.body) o_b)
    (hs : ExecutionState D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ b_l Ω_e_l o_b_l,
      LLBC.CallInit D Ω_l f (αs.map Δ.layoutSubst.lft)
        (τs.map (BC.Value.subst Δ.layoutSubst)) (ops.map (BC.Operand.subst Δ.layoutSubst))
        b_l Ω_e_l ∧
      LLBC.EvalBlock D Ω_e_l n b_l o_b_l ∧ OutcomeToLLBC D Δ o_b o_b_l ∧
      o_b.ExecutionState D Δ := by
  have hwf := hs.declsWf.2 f f_d hd
  have hcode := Program.call_body_agreement (Δ := Δ) (αs := αs) hwf hτ hst
  /- Certified auxiliary output-state failure under the actual weak domain:
     a legal boxed argument move transfers an SL into the callee; entry
     subtyping removes that SL while its SB remains in the caller. The actual
     return body executes, but its weak output link fails.
     WeakCallEntry.all_entry_hypotheses, actual_body, positive_target and
     a13_failure in the current report check every premise, the arbitrary-
     related-target IH and a positive actual target CallInit/body/outcome.
     No public target-simulation failure is claimed by this witness. -/
  sorry

end BorrowCheck.LLBCA.Call

end
