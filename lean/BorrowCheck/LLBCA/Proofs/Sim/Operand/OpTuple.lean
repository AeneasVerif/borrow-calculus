/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.OpTuple — Operand simulation: the tuple case (Op-Tuple).

  The evaluation-construction (`EvalOp.pair`) and typing (`HasType` of the pair) are proved;
  the INVARIANT PRESERVATION for the pair value is a documented `sorry`.

  ⚠ FLAGGED FORMALISM SUBTLETY (tuple threading). BC's `EvalOp.pair` evaluates `op₂` in the
  intermediate environment `Ω₁` produced by `op₁`. On the LLBC^α side, if `op₁` evaluates to a
  *borrow* value `v₁` (e.g. moving/copying a borrow), then the matching *loan* for `v₁` sits in
  `Ω_l1`, but `v₁` itself is the operand *result* (not yet stored in the environment). Hence the
  environment `Ω_l1` *alone* need not satisfy the loan↔borrow bijection of `Env.WellFormed`
  (the borrow is "in the operand result", not in `Ω_l1`), even though the pair `(v₁, Ω_l1)` is
  well-formed. This means the natural threading `Env.WellFormed Ω_l → … → Env.WellFormed Ω_l1`
  does NOT hold in general, so `op₂` cannot simply be evaluated under `Env.WellFormed Ω_l1`.
  A faithful account likely needs intermediate operand results to be *held* (pushed as anonymous
  bindings) while the next operand is evaluated — i.e. `op₂` should be simulated under
  `Env.consAnon v₁ Ω_l1`, and the `EvalOp.pair` rule / invariant threading adjusted accordingly.
  This should be confirmed with the reference; it may indicate the operand-evaluation invariant
  needs to thread a *stack* of held values.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Statements
import BorrowCheck.LLBCA.Proofs.Sim.Helpers

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Op-Tuple simulation: combine the simulations of the two component operands. The two
    component results are supplied as already-materialized LLBC^α evaluations together with
    their well-formedness (`WellFormedVal`) and typing facts, as would be produced by the
    combiner's induction hypotheses once the tuple-threading gap below is resolved. -/
theorem opTuple_sim {Γ : LftCtx} {Ω_l Ω_l1 Ω_l2 : Env} {Ω_r' : BC.Env}
    {op₁ op₂ : BC.Operand} {v₁ v₂ : Value} {τ₁ τ₂ : BC.Value}
    (he₁ : EvalOp Γ Ω_l op₁ v₁ Ω_l1)
    (he₂ : EvalOp Γ Ω_l1 op₂ v₂ Ω_l2)
    (hwf₁ : WellFormedVal Γ v₁ Ω_l1)
    (hwf₂ : WellFormedVal Γ v₂ Ω_l2)
    (hsub : EnvSubtype Γ Ω_l2 Ω_r')
    (ht₁ : HasType Γ v₁ τ₁) (ht₂ : HasType Γ v₂ τ₂) :
    OpSim Γ Ω_l (.pair op₁ op₂) (.pair τ₁ τ₂) Ω_r' := by
  refine ⟨Ω_l2, .pair v₁ v₂, EvalOp.pair rfl rfl he₁ he₂, ?_, hsub, ?_⟩
  · -- WellFormedVal Γ (.pair v₁ v₂) Ω_l2 : pairing preservation (open; needs held-value stack)
    sorry
  · -- HasType Γ (.pair v₁ v₂) (.pair τ₁ τ₂)
    obtain ⟨σ₁, hto₁, hs₁⟩ := ht₁
    obtain ⟨σ₂, hto₂, hs₂⟩ := ht₂
    exact ⟨.pair σ₁ σ₂, ToBC.pair rfl rfl hto₁ hto₂, BC.Subtype.pair rfl rfl hs₁ hs₂⟩

end BorrowCheck.LLBCA
