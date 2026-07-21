/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue — Rvalue forward-simulation (combiner).

  `rvalue_sim` performs induction on the BC rvalue evaluation and dispatches to the per-case
  lemmas. The `op` case is fully proved (via `operand_sim` + `rvOp_sim`); the remaining cases
  rest on their per-case obligations.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvOp
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvMutBorrow
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvSharedBorrowFresh
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvSharedBorrowLoaned
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvBoolNeg
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvU32Add
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvNew

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Rvalue forward simulation: every BC rvalue evaluation is matched by an LLBC^α one that
    preserves the invariant and env-subtyping and yields a value of the BC result type. -/
theorem rvalue_sim {Γ : LftCtx} {Ω_r : BC.Env} {rv : BC.Rvalue} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalRv Γ Ω_r rv τ Ω_r') :
    ∀ {Ω_l : Env}, Env.WellFormed Γ Ω_l → EnvSubtype Γ Ω_l Ω_r → RvSim Γ Ω_l rv τ Ω_r' := by
  induction hbc with
  | op hrv ho =>
      intro Ω_l hwf hsub; subst hrv
      exact rvOp_sim (operand_sim ho hwf hsub)
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      intro Ω_l hwf hsub; subst hrv; subst hτ
      have hα := hwf.lftWf.live_of_ge hβ hαβ
      exact rvMutBorrow_sim hwf hsub hacc hcompat hwfτ hα hαβ hβ hwr
  | shrBorrowFresh hrv hacc hβ hαβ hsub0 hss hal_l hal_c hwr hτ =>
      intro Ω_l hwf hsub; subst hrv; subst hτ
      exact rvShrBorrowFresh_sim hwf hsub hacc hβ hαβ hsub0 hss hal_l hal_c hwr
  | shrBorrowBorrow hrv hacc hproj hβ hαβ hss hal_c hτ hΩ =>
      intro Ω_l hwf hsub; subst hrv; subst hτ; subst hΩ
      exact rvShrBorrowBorrow_sim hwf hsub hacc hproj hβ hαβ hss hal_c
  | shrBorrowLoan hrv hacc hproj hβ hαβ hss hal_c hτ hΩ =>
      intro Ω_l hwf hsub; subst hrv; subst hτ; subst hΩ
      exact rvShrBorrowLoan_sim hwf hsub hacc hproj hβ hαβ hss hal_c
  | boolNeg hrv ho hτ =>
      intro Ω_l hwf hsub; subst hrv; subst hτ
      exact rvBoolNeg_sim hwf hsub ho
  | u32Add hrv ho₁ ho₂ hτ =>
      intro Ω_l hwf hsub; subst hrv; subst hτ
      exact rvU32Add_sim hwf hsub ho₁ ho₂
  | new hrv ho hτ =>
      intro Ω_l hwf hsub; subst hrv; subst hτ
      exact rvNew_sim hwf hsub ho

end BorrowCheck.LLBCA
