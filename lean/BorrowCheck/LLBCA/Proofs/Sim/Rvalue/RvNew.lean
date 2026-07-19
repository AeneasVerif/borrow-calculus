/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvNew — Rvalue simulation: box allocation (Rv-New).

  FULLY PROVED (modulo `operand_sim`). The boxed operand result is well-formed by `wf_consAnon_box`
  (boxing a well-formed held value preserves the invariant — a box is a pointer indirection that
  adds no loan/borrow relationships), and the box typing follows from the operand's typing.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Operand

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Rv-New simulation. -/
theorem rvNew_sim {Γ : LftCtx} {Ω_l : Env} {Ω_r Ω_r' : BC.Env} {o : BC.Operand} {τ_inner : BC.Value}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (ho : BC.EvalOp Γ Ω_r o τ_inner Ω_r') :
    RvSim Γ Ω_l (.new o) (.box τ_inner) Ω_r' := by
  obtain ⟨Ω_l', v_inner, he, hwfv, hsub', ht⟩ := operand_sim ho hwf hsub
  refine ⟨Ω_l', .box v_inner, EvalRv.new rfl he rfl, wf_consAnon_box hwfv, hsub', ?_⟩
  obtain ⟨σ, hto, hs⟩ := ht
  exact ⟨.box σ, ToBC.box rfl hto rfl, BC.Subtype.box rfl rfl hs⟩

end BorrowCheck.LLBCA
