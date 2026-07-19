/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.OpCopy — Operand simulation: the copy case (Op-Copy).

  STATUS: documented `sorry`. Open obligations.

  Proof strategy:
  Given BC's `EnvAccess Ω_r p .read τ π` and `Copy τ τ'`, build the LLBC^α copy.

  Open obligations:
  1. ACCESS SIMULATION (`.read`): from `EnvAccess Ω_r p .read τ π` + invariant + env-subtyping,
     obtain `v` with `Place Ω_l p .read v π'` and `HasType Γ v τ`. NOTE: the analogous `.mut`
     access simulation is now PROVED (`AccessSim.access_sim_mut`), and its structural core
     (`placeEval_sim_mut`, the `HasType` shape inversions, `bindingsSubtype_resolve`) is reusable
     here. The extra work for `.read` is the shared cases: `enterSharedLoan`, and the
     shared-borrow **environment jump** (`derefShrBorrow`), which — unlike `.mut` — leaves the
     purely-structural fragment and must bridge BC's inline shared-borrow type recursion to
     LLBC^α's jump to the shared loan (via the invariant's `sbToSl` field, relating the loan's
     projected value to the borrow's type by shared subtyping).
  2. COPY SIMULATION: from BC `Copy τ τ'` and `HasType Γ v τ`, obtain an LLBC^α value `v'` with
     `Copy v v'` and `HasType Γ v' τ'`.
  3. INVARIANT / ENV-SUBTYPING PRESERVATION: the environment is unchanged (`Ω_l' = Ω_l`), so
     `EnvSubtype Γ Ω_l Ω_r` carries over; `WellFormedVal Γ v' Ω_l` requires that prepending the
     copied value `v'` preserves the invariant. A copied value is a shared borrow / shared
     structure, so this reduces to a shared-borrow variant of `wf_consAnon`.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Statements
import BorrowCheck.LLBCA.Proofs.Sim.Helpers
import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path)

/-- Op-Copy simulation. -/
theorem opCopy_sim {Γ : LftCtx} {Ω_l : Env} {Ω_r : BC.Env} {p : BC.Place} {τ τ' : BC.Value}
    {π : Path}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hacc : BC.EnvAccess Ω_r p .read τ π)
    (hcp : BC.Copy τ τ') :
    OpSim Γ Ω_l (.copy p) τ' Ω_r := by
  sorry

end BorrowCheck.LLBCA
