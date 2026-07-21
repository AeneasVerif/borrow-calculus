/-
  BorrowCheck.LLBCA.Proofs.Sim.Assign — Statement (assignment) forward-simulation (Eval-Assign).

  STATUS: documented `sorry`. Open obligations.

  Proof strategy: from BC's `EvalStmt.assign` (evaluate the rvalue, access the assignable and
  droppable destination, write the rvalue there), build the LLBC^α assignment.

  Open obligations:
  1. RVALUE SIMULATION: `rvalue_sim` gives an LLBC^α value `v_rv` and environment `Ω_l1` with the
     invariant and env-subtyping preserved and `HasType Γ v_rv τ_rv`.
  2. DESTINATION ACCESS SIMULATION (`.mut`): access the destination place `p` in `Ω_l1`,
     obtaining the current value `v_dest` with `Place Ω_l1 p .mut v_dest π_dest` and a type
     relation to the BC destination type `τ_dest`.
  3. ASSIGNABILITY / DROPPABILITY TRANSFER: from BC's `τ_dest.isAssignable` and
     `Subtype Γ τ_dest (.bot τ_dest)`, obtain `v_dest.isAssignable` and
     `Subtype Γ (ToBC v_dest) (.bot …)` (the destination can be overwritten / dropped).
     The BC compatibility premise transfers directly to the exact LLBC^α values.
  4. WRITE SIMULATION + MOVE-TO-ANON + INVARIANT PRESERVATION: `EnvWrite Ω_l1 π_dest v_rv Ω_l2`
     matching the BC write, then LLBC^α *moves the overwritten value to a fresh anonymous binding*:
     `Ω_l' = Ω_l2.pushAnon τ_dest v_dest`. Show `Env.WellFormed Γ Ω_l'` — the write installs the
     well-typed rvalue, and the displaced (droppable) `v_dest` sits in a loan-free-relevant anon
     slot; the invariant is preserved.
  5. ENV-SUBTYPING PRESERVATION: `EnvSubtype Γ Ω_l' Ω_r'`. Note this fits the env-subtyping design
     directly: BC has no anonymous bindings, and an LLBC^α anon binding `_ ↦ v_dest` is admitted
     by `EnvSubtype` exactly when `Γ ⊢ v_dest ≤ ⊥`, which follows from the droppability premise
     (`τ_dest ≤ ⊥(τ_dest)` and `v_dest ≤ τ_dest`). So the moved-out value lands in the anon slot
     that the LLBC^α ⇔ BC env-subtyping already tolerates.

  Note: this case also depends on the operand/rvalue threading subtlety documented in
  `Operand/OpTuple.lean` (the rvalue result `v_rv` is held while the destination is accessed).
-/
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue
import BorrowCheck.BC.EvalStatement

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Assignment simulation (Eval-Assign). -/
theorem assign_sim {Γ : LftCtx} {Ω_l : Env} {Ω_r Ω_r' : BC.Env} {Γ' : LftCtx}
    {s : BC.Statement}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hbc : BC.EvalStmt Γ Ω_r s Γ' Ω_r') :
    StmtSim Γ Ω_l s Γ' Ω_r' := by
  sorry

end BorrowCheck.LLBCA
