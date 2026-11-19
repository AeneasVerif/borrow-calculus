module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CrossVisible100
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ActCrossKeep133

/-!
# The activated node's stored type (round m118A)

Round m118A moved here, below the P3D residue, the definition of ACT-TU⁺ and the activated node's
stored type `Value.actStored`; round m128C added ACT-HF / ACT-FR and the step clause
`Env.ActHidBelow_m128C`. Round m133A (design KEEP, `reports/bc3-wA-m131.md` Checkpoint 5)
deleted ACT-TU⁺, ACT-HF, ACT-FR; round m137A deleted the step clause `Env.ActHidBelow_m128C`
and its builders (no reader). What remains: `Value.actStored`. This file imports
`ActCrossKeep133.lean` (the KEEP clause and the gap predicates), so that `P3DResidue.lean` sees
them. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The stored type an activated reserved node re-checks its content against (`mutBorrow β τ_f
    τ_p` for a borrow, `mutLoan β τ_f` for a loan); `none` for any other node. Round m118A: moved
    here from `ExitActNorm.lean`. -/
def Value.actStored : Value → Option BC.Ty
  | .activatedResBorrow _ τ_p β τ_f _ => some (.mutBorrow β τ_f τ_p)
  | .activatedResLoan _ _ _ β τ_f _ => some (.mutLoan β τ_f)
  | _ => none

end BorrowCheck.LLBCA

end
