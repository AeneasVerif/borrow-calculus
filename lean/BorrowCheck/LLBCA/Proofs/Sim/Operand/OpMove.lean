/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.OpMove — Operand simulation: the move case (Op-Move).

  STATUS: documented `sorry`. Open obligations (see below).

  Proof strategy:
  Given BC's `EnvAccess Ω_r p .mut τ π`, `τ.isMoveable`, `EnvWrite Ω_r π (.bot τ) Ω_r'`, and the
  invariant `Env.WellFormed Γ Ω_l` + `EnvSubtype Γ Ω_l Ω_r`, we must build the LLBC^α move.

  Open obligations (the access simulation is now PROVED — see `AccessSim.access_sim_mut`):
  1. ✅ ACCESS SIMULATION (`.mut`): `access_sim_mut` gives `v` and `Place Ω_l p .mut v ⟨i_l, Pi⟩`
     with `HasType Γ v τ` (BC path `⟨i_r, Pi⟩`; the LLBC^α position `i_l` may differ due to
     anonymous bindings, but the projection suffix `Pi` matches). Supporting lemmas
     (`placeEval_sim_mut`, `bindingsSubtype_resolve`, the `HasType` shape inversions) are proven.
  2. MOVEABILITY TRANSFER: `τ.isMoveable = true` and `HasType Γ v τ` ⇒ `v.isMoveable = true`
     (a value that subtypes a moveable type is moveable; provable via the shape inversions).
  3. WRITE EXISTENCE: `Place Ω_l p .mut v ⟨i_l, Pi⟩` ⇒ there is `Ω_l'` with
     `EnvWrite Ω_l ⟨i_l, Pi⟩ (.bot τ_v) Ω_l'` where `ToBC v τ_v` (a value exists at that path).
  4. INVARIANT PRESERVATION: `WellFormedVal Γ v Ω_l'` — moving `v` out (replacing it with `⊥`)
     preserves the invariant on the value+env pair. **(Still the main open piece.)**
  5. ENV-SUBTYPING PRESERVATION: `EnvSubtype Γ Ω_l' Ω_r'` — the parallel `⊥`-writes on both
     sides preserve env-subtyping.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Statements
import BorrowCheck.LLBCA.Proofs.Sim.Helpers
import BorrowCheck.BC.EvalRvalue

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path)

/-- Op-Move simulation. -/
theorem opMove_sim {Γ : LftCtx} {Ω_l : Env} {Ω_r Ω_r' : BC.Env} {p : BC.Place} {τ : BC.Value} {π : Path}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hacc : BC.EnvAccess Ω_r p .mut τ π)
    (hmv : τ.isMoveable = true)
    (hwr : BC.EnvWrite Ω_r π (.bot τ) Ω_r') :
    OpSim Γ Ω_l (.move p) τ Ω_r' := by
  sorry

end BorrowCheck.LLBCA
