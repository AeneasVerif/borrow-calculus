/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvSharedBorrowLoaned — Rvalue simulation:
  shared reborrows from an existing shared borrow or shared loan.

  STATUS: documented `sorry`. Open obligations.

  The proofs remain open: they require access simulation that identifies the concrete shared
  borrow/loan and then establishes `sbToSl` for the returned shared borrow.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Operand

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElems LftLive LftGe)

/-- Rv-SharedBorrow-Borrow simulation. -/
theorem rvShrBorrowBorrow_sim {Γ : LftCtx} {Ω_l : Env} {Ω_r : BC.Env} {p : BC.Place}
    {τ_l τ_a τ_c : BC.Value} {π_b : Path} {Pi : PathElems} {P : BC.Projs} {α β : Lifetime}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hacc : BC.EnvAccess Ω_r p .immut (.shrBorrow α τ_l) π_b)
    (hproj : BC.Access τ_l P .immut τ_a Pi)
    (hβ : LftLive Γ β)
    (hαβ : LftGe Γ α β)
    (hss : BC.SharedSubtype Γ τ_a τ_c)
    (hal_c : BC.Value.AllLive Γ τ_c) :
    RvSim Γ Ω_l (.shrBorrow (p ++ P)) (.shrBorrow β τ_c) Ω_r := by
  sorry

/-- Rv-SharedBorrow-Loan simulation. -/
theorem rvShrBorrowLoan_sim {Γ : LftCtx} {Ω_l : Env} {Ω_r : BC.Env} {p : BC.Place}
    {τ_l τ_a τ_c : BC.Value} {π : Path} {Pi : PathElems} {P : BC.Projs} {α β : Lifetime}
    (hwf : Env.WellFormed Γ Ω_l) (hsub : EnvSubtype Γ Ω_l Ω_r)
    (hacc : BC.EnvAccess Ω_r p .immut (.shrLoan α τ_l) π)
    (hproj : BC.Access τ_l P .immut τ_a Pi)
    (hβ : LftLive Γ β)
    (hαβ : LftGe Γ α β)
    (hss : BC.SharedSubtype Γ τ_a τ_c)
    (hal_c : BC.Value.AllLive Γ τ_c) :
    RvSim Γ Ω_l (.shrBorrow (p ++ P)) (.shrBorrow β τ_c) Ω_r := by
  sorry

end BorrowCheck.LLBCA
