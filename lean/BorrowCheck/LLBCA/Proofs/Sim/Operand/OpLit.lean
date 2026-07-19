/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.OpLit — Operand simulation: the literal case (Op-Literal).

  Fully proved: a literal operand evaluates in LLBC^α to the literal value, introduces no loans,
  leaves the environment unchanged, and the literal value has the BC literal type.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Statements
import BorrowCheck.LLBCA.Proofs.Sim.Helpers

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Op-Literal simulation. -/
theorem opLit_sim {Γ : LftCtx} {Ω_l : Env} {Ω_r : BC.Env} {lv : Literal}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r) :
    OpSim Γ Ω_l (.lit lv) lv.toType Ω_r := by
  refine ⟨Ω_l, .lit lv, EvalOp.lit rfl rfl rfl, ?_, hsub,
    ⟨lv.toType, ToBC.lit rfl rfl, BC.Subtype.refl rfl⟩⟩
  exact wf_consAnon_loanFree hwf rfl (WellTyped.lit rfl) trivial

end BorrowCheck.LLBCA
