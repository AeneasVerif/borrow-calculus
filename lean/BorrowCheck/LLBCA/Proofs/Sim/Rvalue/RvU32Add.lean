/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvU32Add — Rvalue simulation: u32 addition (Rv-U32Add).

  FULLY PROVED (modulo `operand_sim`).

  As in `RvBoolNeg`, canonical forms holds under the state invariant, so each operand evaluates to
  a concrete `u32` literal value. Crucially the intermediate operand result is a *loan-free*
  literal, so `wf_tail_loanFree` recovers `Env.WellFormed` of the intermediate environment — which
  is exactly what is needed to simulate the second operand (the tuple-threading obstruction of
  `Operand/OpTuple.lean` does NOT arise here, precisely because the held intermediate is loan-free,
  not a borrow).
-/
import BorrowCheck.LLBCA.Proofs.Sim.Operand

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Rv-U32Add simulation. -/
theorem rvU32Add_sim {Γ : LftCtx} {Ω_l : Env} {Ω_r Ω_r₁ Ω_r' : BC.Env} {o₁ o₂ : BC.Operand}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (ho₁ : BC.EvalOp Γ Ω_r o₁ (.lit .u32) Ω_r₁)
    (ho₂ : BC.EvalOp Γ Ω_r₁ o₂ (.lit .u32) Ω_r') :
    RvSim Γ Ω_l (.binOp .add o₁ o₂) (.lit .u32) Ω_r' := by
  obtain ⟨Ω_l1, v1, he1, hwfv1, hsub1, ht1⟩ := operand_sim ho₁ hwf hsub
  obtain ⟨lv1, hv1, hty1⟩ := canonical_forms_lit hwfv1.lftWf hwfv1.allLive_val ht1
  subst hv1
  obtain ⟨n, rfl⟩ : ∃ n, lv1 = .u32 n := by
    cases lv1 with
    | u32 n => exact ⟨n, rfl⟩
    | bool _ => simp [BC.Literal.Val.ty] at hty1
    | i32 _ => simp [BC.Literal.Val.ty] at hty1
  have hwfΩ1 : Env.WellFormed Γ Ω_l1 := hwfv1.tail_loanFree (by simp [Value.loans])
  obtain ⟨Ω_l2, v2, he2, hwfv2, hsub2, ht2⟩ := operand_sim ho₂ hwfΩ1 hsub1
  obtain ⟨lv2, hv2, hty2⟩ := canonical_forms_lit hwfv2.lftWf hwfv2.allLive_val ht2
  subst hv2
  obtain ⟨m, rfl⟩ : ∃ m, lv2 = .u32 m := by
    cases lv2 with
    | u32 m => exact ⟨m, rfl⟩
    | bool _ => simp [BC.Literal.Val.ty] at hty2
    | i32 _ => simp [BC.Literal.Val.ty] at hty2
  have hwfΩ2 : Env.WellFormed Γ Ω_l2 := hwfv2.tail_loanFree (by simp [Value.loans])
  refine ⟨Ω_l2, .lit (.u32 (n + m)), EvalRv.u32Add rfl he1 he2 rfl, ?_, hsub2,
    ⟨_, ToBC.lit rfl rfl, BC.Subtype.refl rfl⟩⟩
  exact wf_consAnon_loanFree hwfΩ2 rfl (WellTyped.lit rfl) trivial

end BorrowCheck.LLBCA
