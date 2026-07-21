/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvSharedBorrowFresh — Rvalue simulation:
  fresh shared borrow (Rv-SharedBorrow-Fresh).

  STATUS: documented `sorry`. Open obligations.

  Both languages use `.noShrDeref`; context well-formedness derives `LftLive Γ α` from the
  rule's `LftLive Γ β` and `LftGe Γ α β`.

  Open obligations:
  1. ACCESS SIMULATION (`.shared`): obtain the shared value `v_a` with `Place Ω_l p .shared v_a π`
     and `HasType Γ v_a τ_a` (the shared capability may enter shared loans; the accessed value
     shared-subtypes `τ_a`).
  2. FRESH LOAN: choose `ℓ` fresh for `Ω_l`.
  3. WRITE SIMULATION: `EnvWrite Ω_l π (.shrLoan ℓ α v_a) Ω_l'` (a fresh shared loan wraps the
     accessed value).
  4. INVARIANT PRESERVATION: `WellFormedVal Γ (.shrBorrow ℓ [] β τ_c) Ω_l'` — the new shared
     borrow (empty projection) matches the freshly written shared loan (`sbToSl` field), and
     `SharedSubtypeVT Γ v_a τ_c` holds by the premise (via `ToBC`).
  5. ENV-SUBTYPING PRESERVATION and TYPING (`HasType Γ (.shrBorrow ℓ [] β τ_c) (.shrBorrow β τ_c)`).
-/
import BorrowCheck.LLBCA.Proofs.Sim.Operand
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess
import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvMutBorrow

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path LftLive LftGe)

/-- Rv-SharedBorrow-Fresh simulation. -/
theorem rvShrBorrowFresh_sim {Γ : LftCtx} {Ω_l : Env} {Ω_r Ω_r' : BC.Env} {p : BC.Place}
    {τ_a τ_l τ_c : BC.Value} {π : Path} {α β : Lifetime}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hacc : BC.EnvAccess Ω_r p .noShrDeref τ_a π)
    (hβ : LftLive Γ β) (hαβ : LftGe Γ α β)
    (hsub0 : BC.Subtype Γ τ_a τ_l)
    (hss : BC.SharedSubtype Γ τ_l τ_c)
    (hal_l : BC.Value.AllLive Γ τ_l)
    (hal_c : BC.Value.AllLive Γ τ_c)
    (hwr : BC.EnvWrite Ω_r π (.shrLoan α τ_l) Ω_r') :
    RvSim Γ Ω_l (.shrBorrow p) (.shrBorrow β τ_c) Ω_r' := by
  /- The exact simulation must construct the explicit loan value `v_l` required by the new
     LLBC^α value-subtyping premise. This is intentionally deferred to the exact-`Env.toBC`
     simulation phase; the old `EnvSubtype` relation does not retain enough information. -/
  sorry

end BorrowCheck.LLBCA
