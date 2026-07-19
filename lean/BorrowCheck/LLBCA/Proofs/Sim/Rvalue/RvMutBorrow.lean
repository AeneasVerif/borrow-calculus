/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvMutBorrow — Rvalue simulation: mutable borrow (Rv-MutableBorrow).

  STATUS: documented `sorry`. Open obligations.

  Proof strategy: from BC's `EnvAccess Ω_r p .mut τ_c π`, `Compat τ_p τ_c`, `LftLive Γ α`,
  `LftGe Γ α β`, `EnvWrite Ω_r π (.mutLoan α τ_p) Ω_r'`, build the LLBC^α mutable borrow.

  Open obligations:
  1. ACCESS SIMULATION (`.mut`): obtain the current value `v_c` with `Place Ω_l p .mut v_c π` and
     `HasType Γ v_c τ_c` (see `Operand/OpMove.lean`).
  2. FRESH LOAN: choose `ℓ` fresh for `Ω_l` (`Ω_l.FreshLoan ℓ`) — always possible since a value
     mentions finitely many loan ids.
  3. WRITE SIMULATION: build `EnvWrite Ω_l π (.mutLoan ℓ α τ_p) Ω_l'` matching the BC write.
  4. INVARIANT PRESERVATION: `WellFormedVal Γ (.mutBorrow ℓ β τ_p v_c) Ω_l'` — the new borrow (in
     the anonymous slot) and the freshly written loan (in `Ω_l'`) form a matched `relatedMutb`
     pair; all other invariants are preserved. This is where `relatedMutb` and the ML↔MB
     bijection fields of `Env.WellFormed` are (re)established.
  5. ENV-SUBTYPING PRESERVATION: `EnvSubtype Γ Ω_l' Ω_r'` from the parallel loan writes.
  6. TYPING: `HasType Γ (.mutBorrow ℓ β τ_p v_c) (.mutBorrow β τ_p τ_c)` via `ToBC` + `Subtype`.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Operand

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path LftLive LftGe)

/-- Rv-MutableBorrow simulation. -/
theorem rvMutBorrow_sim {Γ : LftCtx} {Ω_l : Env} {Ω_r Ω_r' : BC.Env} {p : BC.Place}
    {τ_p τ_c : BC.Value} {π : Path} {α β : Lifetime}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hacc : BC.EnvAccess Ω_r p .mut τ_c π)
    (hcompat : BC.Compat τ_p τ_c)
    (hα : LftLive Γ α) (hαβ : LftGe Γ α β)
    (hwr : BC.EnvWrite Ω_r π (.mutLoan α τ_p) Ω_r') :
    RvSim Γ Ω_l (.mutBorrow p) (.mutBorrow β τ_p τ_c) Ω_r' := by
  sorry

end BorrowCheck.LLBCA
