/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.OpTuple — Operand simulation: the tuple case (Op-Tuple).

  With the held-value tuple rule, the first component `v₁` is held as an anonymous binding while
  the second operand is evaluated, so the second operand's result environment is
  `consAnon v₁ Ω'` and its well-formedness `WellFormedVal v₂ (consAnon v₁ Ω')` is exactly
  `Env.WellFormed (consAnon v₂ (consAnon v₁ Ω'))`. The tuple result `pair v₁ v₂` is then
  well-formed by `wf_pair_of_stack` (two stacked anon bindings ≡ one anon pair binding). This
  file is `sorry`-free.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Statements
import BorrowCheck.LLBCA.Proofs.Sim.Helpers
import BorrowCheck.LLBCA.Proofs.Sim.Operand.TupleWf

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Op-Tuple simulation: assemble the tuple from the two component operand simulations. The
    second component is evaluated with the first held as an anonymous binding (per the held-value
    tuple rule), so its well-formedness `hwf₂` is over the stacked environment
    `consAnon v₂ (consAnon v₁ Ω')`, from which the pair's well-formedness follows via
    `wf_pair_of_stack`. -/
theorem opTuple_sim {Γ : LftCtx} {Ω_l Ω_l1 Ω' : Env} {Ω_r' : BC.Env}
    {op₁ op₂ : BC.Operand} {v₁ v₂ : Value} {τ₁ τ₂ : BC.Value}
    (he₁ : EvalOp Γ Ω_l op₁ v₁ Ω_l1)
    (he₂ : EvalOp Γ (Env.consAnon v₁ Ω_l1) op₂ v₂ (Env.consAnon v₁ Ω'))
    (hwf₂ : WellFormedVal Γ v₂ (Env.consAnon v₁ Ω'))
    (hsub : EnvSubtype Γ Ω' Ω_r')
    (ht₁ : HasType Γ v₁ τ₁) (ht₂ : HasType Γ v₂ τ₂) :
    OpSim Γ Ω_l (.pair op₁ op₂) (.pair τ₁ τ₂) Ω_r' := by
  refine ⟨Ω', .pair v₁ v₂, EvalOp.pair rfl rfl he₁ he₂, ?_, hsub, ?_⟩
  · -- WellFormedVal Γ (.pair v₁ v₂) Ω' : two stacked anon bindings ≡ one anon pair binding.
    exact wf_pair_of_stack hwf₂
  · -- HasType Γ (.pair v₁ v₂) (.pair τ₁ τ₂)
    obtain ⟨σ₁, hto₁, hs₁⟩ := ht₁
    obtain ⟨σ₂, hto₂, hs₂⟩ := ht₂
    exact ⟨.pair σ₁ σ₂, ToBC.pair rfl rfl hto₁ hto₂, BC.Subtype.pair rfl rfl hs₁ hs₂⟩

end BorrowCheck.LLBCA
