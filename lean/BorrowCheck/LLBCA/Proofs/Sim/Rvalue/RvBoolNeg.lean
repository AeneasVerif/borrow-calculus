/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvBoolNeg — Rvalue simulation: boolean negation (Rv-BoolNeg).

  FULLY PROVED (modulo `operand_sim`).

  The apparent "canonical forms" gap (a value of literal type need not be a literal *value*, since
  a loan under a dead lifetime subtypes a literal type) is resolved by the state invariant: the
  operand result is well-formed (`WellFormedVal`), hence all-live under a well-formed lifetime
  context, which rules out dead-lifetime loans — so `canonical_forms_lit` applies and the operand
  value is a concrete boolean literal. Its negation is loan-free, so `wf_consAnon_loanFree` (after
  `wf_tail_loanFree` strips the operand's held literal) gives the resulting well-formedness.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Operand

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Rv-BoolNeg simulation. -/
theorem rvBoolNeg_sim {Γ : LftCtx} {Ω_l : Env} {Ω_r Ω_r' : BC.Env} {o : BC.Operand}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (ho : BC.EvalOp Γ Ω_r o (.lit .bool) Ω_r') :
    RvSim Γ Ω_l (.unOp .neg o) (.lit .bool) Ω_r' := by
  obtain ⟨Ω_l', v_op, he, hwfv, hsub', ht⟩ := operand_sim ho hwf hsub
  obtain ⟨lv, hvop, hty⟩ := canonical_forms_lit hwfv.lftWf hwfv.allLive_val ht
  subst hvop
  obtain ⟨b, rfl⟩ : ∃ b, lv = .bool b := by
    cases lv with
    | bool b => exact ⟨b, rfl⟩
    | u32 _ => simp [BC.Literal.Val.ty] at hty
    | i32 _ => simp [BC.Literal.Val.ty] at hty
  have hwfΩ : Env.WellFormed Γ Ω_l' := hwfv.tail_loanFree (by simp [Value.loans])
  refine ⟨Ω_l', .lit (.bool (!b)), EvalRv.boolNeg rfl he rfl, ?_, hsub',
    ⟨_, ToBC.lit rfl rfl, BC.Subtype.refl rfl⟩⟩
  exact wf_consAnon_loanFree hwfΩ rfl (WellTyped.lit rfl) trivial

end BorrowCheck.LLBCA
