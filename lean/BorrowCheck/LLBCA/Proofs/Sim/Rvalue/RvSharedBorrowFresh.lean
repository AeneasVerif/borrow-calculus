/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvSharedBorrowFresh — Rvalue simulation:
  fresh shared borrow (Rv-SharedBorrow-Fresh).

  STATUS: documented `sorry`. Open obligations.

  Proof strategy: from BC's `EnvAccess Ω_r p .shared τ_a π`, `LftLive Γ α`, `LftGe Γ α β`,
  `SharedSubtype Γ τ_a τ_c`, `EnvWrite Ω_r π (.shrLoan α τ_a) Ω_r'`, build the LLBC^α fresh
  shared borrow.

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

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path LftLive LftGe)

/-- Rv-SharedBorrow-Fresh simulation. -/
theorem rvShrBorrowFresh_sim {Γ : LftCtx} {Ω_l : Env} {Ω_r Ω_r' : BC.Env} {p : BC.Place}
    {τ_a τ_c : BC.Value} {π : Path} {α β : Lifetime}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hacc : BC.EnvAccess Ω_r p .shared τ_a π)
    (hα : LftLive Γ α) (hαβ : LftGe Γ α β)
    (hss : BC.SharedSubtype Γ τ_a τ_c)
    (hwr : BC.EnvWrite Ω_r π (.shrLoan α τ_a) Ω_r') :
    RvSim Γ Ω_l (.shrBorrow p) (.shrBorrow β τ_c) Ω_r' := by
  sorry

end BorrowCheck.LLBCA
