/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvOp — Rvalue simulation: an operand is an rvalue.

  Fully proved (modulo `operand_sim`): wraps the operand simulation.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Operand

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Rv-op simulation: lift an operand simulation to an rvalue simulation. -/
theorem rvOp_sim {Γ : LftCtx} {Ω_l : Env} {o : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hos : OpSim Γ Ω_l o τ Ω_r') :
    RvSim Γ Ω_l (.op o) τ Ω_r' := by
  obtain ⟨Ω_l', v, he, hwfv, hsub, ht⟩ := hos
  exact ⟨Ω_l', v, EvalRv.op rfl he, hwfv, hsub, ht⟩

end BorrowCheck.LLBCA
