/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvSharedBorrowLoaned — Rvalue simulation:
  shared reborrow (Rv-SharedBorrow-Loaned).

  STATUS: documented `sorry`. Open obligations.

  Proof strategy: from BC's `EnvAccess Ω_r p (.rshared (some α)) τ_a π`, `LftGe Γ α β`,
  `SharedSubtype Γ τ_a τ_c` (environment unchanged), build the LLBC^α shared reborrow.

  Open obligations:
  1. ACCESS SIMULATION (`.rshared`): the BC reborrow capability `.rshared (some α)` must be
     matched by an LLBC^α reborrow capability `.rshared (some (ℓ, α, P))`, where `ℓ` and the
     projection `P` are *recovered from the shared loan reached during place evaluation* (the
     `selectSharedBorrow` / `selectSharedLoan` rules record exactly this tuple). Obtain `v_a`
     with `Place Ω_l p (.rshared (some (ℓ, α, P))) v_a π` and `HasType Γ v_a τ_a`. This is the
     most involved access-simulation case: the LLBC^α capability payload `(ℓ, α, P)` is an
     *output* of place evaluation, not an input as on the BC side (which records only `α`).
  2. TYPING: `HasType Γ (.shrBorrow ℓ P β τ_c) (.shrBorrow β τ_c)`.
  3. INVARIANT / ENV-SUBTYPING PRESERVATION: the environment is unchanged, but the new shared
     borrow `.shrBorrow ℓ P β τ_c` must satisfy the `sbToSl` field against the existing shared
     loan `ℓ` (found during place evaluation), using its projection `P` and `SharedSubtypeVT`.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Operand

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path LftGe)

/-- Rv-SharedBorrow-Loaned simulation. -/
theorem rvShrBorrowLoaned_sim {Γ : LftCtx} {Ω_l : Env} {Ω_r : BC.Env} {p : BC.Place}
    {τ_a τ_c : BC.Value} {π : Path} {α β : Lifetime}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hacc : BC.EnvAccess Ω_r p (.rshared (some α)) τ_a π)
    (hαβ : LftGe Γ α β)
    (hss : BC.SharedSubtype Γ τ_a τ_c) :
    RvSim Γ Ω_l (.shrBorrow p) (.shrBorrow β τ_c) Ω_r := by
  sorry

end BorrowCheck.LLBCA
