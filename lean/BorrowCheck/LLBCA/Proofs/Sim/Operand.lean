/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand — Operand forward-simulation (combiner).

  `operand_sim` performs induction on the BC operand evaluation and dispatches to the per-case
  lemmas (`opLit_sim`, `opMove_sim`, `opCopy_sim`, `opTuple_sim`). The literal case is fully
  proved; the others rest on their per-case obligations.

  ⚠ The tuple (`pair`) case additionally depends on the tuple-threading subtlety documented in
  `Operand/OpTuple.lean`: continuing to evaluate the second operand requires an environment
  well-formedness that does not follow directly from the first operand's `WellFormedVal`
  conclusion when the first operand yields a borrow. This is threaded here via a documented
  `sorry` for the intermediate well-formedness.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Operand.OpLit
import BorrowCheck.LLBCA.Proofs.Sim.Operand.OpMove
import BorrowCheck.LLBCA.Proofs.Sim.Operand.OpCopy
import BorrowCheck.LLBCA.Proofs.Sim.Operand.OpTuple

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Operand forward simulation: every BC operand evaluation is matched by an LLBC^α one that
    preserves the invariant and env-subtyping and yields a value of the BC result type. -/
theorem operand_sim {Γ : LftCtx} {Ω_r : BC.Env} {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp Γ Ω_r op τ Ω_r') :
    ∀ {Ω_l : Env}, Env.WellFormed Γ Ω_l → EnvSubtype Γ Ω_l Ω_r → OpSim Γ Ω_l op τ Ω_r' := by
  induction hbc with
  | move hop hacc hmv hwr =>
      intro Ω_l hwf hsub; subst hop
      exact opMove_sim hwf hsub hacc hmv hwr
  | copy hop hacc hcp hΩ =>
      intro Ω_l hwf hsub; subst hop; subst hΩ
      exact opCopy_sim hwf hsub hacc hcp
  | lit hop hτ hΩ =>
      intro Ω_l hwf hsub; subst hop; subst hτ; subst hΩ
      exact opLit_sim hwf hsub
  | pair _ _ _ _ _ _ =>
      intro Ω_l hwf hsub
      /- GENUINE FORMALISM GAP (held values). After `op₁` evaluates to a value `v₁` that is a
         *borrow*, the matching *loan* for `v₁` sits in the intermediate environment `Ω_l1`, but
         `v₁` itself is only the operand *result* (not yet stored in `Ω_l1`). Hence
         `Env.WellFormed Γ Ω_l1` is FALSE in general (the loan has no matching borrow *inside*
         `Ω_l1`), so the second operand `op₂` cannot be simulated under a bare
         `Env.WellFormed Γ Ω_l1`. Resolving this requires holding intermediate operand results
         as anonymous bindings — evaluate `op₂` under `Env.consAnon v₁ Ω_l1` — i.e. the operand
         simulation must thread a *stack* of held values. Note also (per `EnvSubtype`) that an
         anonymous binding currently requires its value be droppable (`≤ ⊥`), which a held
         borrow is not; so the held-value stack needs its own relation, separate from
         `EnvSubtype`. Left as a documented open obligation (do NOT derive a bare
         `Env.WellFormed Γ Ω_l1` — it does not hold). See `Operand/OpTuple.lean`. -/
      -- TODO: yes I think we will need to use intermediate anonymous bindings. Peraps we
      -- can define an alternative `Env.WellFormed` predicate that also takes as input a list of
      -- values corresponding to intermediate computations.
      sorry

end BorrowCheck.LLBCA
