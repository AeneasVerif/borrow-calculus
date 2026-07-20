/-
  BorrowCheck.LLBCA.Proofs.Sim.Rvalue.RvSharedBorrowFresh — Rvalue simulation:
  fresh shared borrow (Rv-SharedBorrow-Fresh).

  STATUS: documented `sorry`. Open obligations.

  BC now uses `.noShrDeref`, `LftLive Γ β`, and `LftGe Γ α β`; context well-formedness derives
  `LftLive Γ α`. The LLBCA evaluation rule intentionally remains on its legacy `.shared`
  capability until LLBC^α value subtyping is introduced.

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
    (hwr : BC.EnvWrite Ω_r π (.shrLoan α τ_l) Ω_r') :
    RvSim Γ Ω_l (.shrBorrow p) (.shrBorrow β τ_c) Ω_r' := by
  have hα : LftLive Γ α := hwf.lftWf.live_of_ge hβ hαβ
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨v_a, π', hpl, hty, hal⟩ := access_sim_shared hwf hsub hacc
  obtain ⟨i_l, Pi_l⟩ := π'
  obtain ⟨τ_v, hto, hsubty⟩ := hty
  obtain ⟨ℓ, hfresh⟩ := exists_freshLoan Ω_l
  obtain ⟨Ω_l', hwl⟩ := writeExists_of_place_shared hpl (.shrLoan ℓ α v_a)
  refine ⟨Ω_l', .shrBorrow ℓ [] β τ_c, ?_, ?_, ?_, ?_⟩
  · -- EvalRv.shrBorrowFresh
    exact EvalRv.shrBorrowFresh rfl hpl hα hαβ hto (BC.Subtype.trans hsubty hsub0) hss hfresh hwl rfl
  · -- WellFormedVal: the fresh matched shared borrow ↔ loan pair, via a shared-loan write
    -- relocation. Blocked by the `Subtype ; SharedSubtype` composition gap: the new borrow's
    -- `sbToSl` obligation reduces to `SharedSubtypeVT v_a τ_c`, i.e. `SharedSubtype (ToBC v_a) τ_c`,
    -- but we only have `Subtype (ToBC v_a) τ_l` and `SharedSubtype τ_l τ_c` (they do not compose).
    -- Formalism fix pending.
    sorry
  · -- EnvSubtype under the shared write. Also hits the `Subtype-SharedLoan-Right` gap (a value
    -- typed at a shared-loan type without being a shared loan). Formalism fix pending.
    sorry
  · -- HasType (.shrBorrow ℓ [] β τ_c) (.shrBorrow β τ_c)
    exact ⟨.shrBorrow β τ_c, ToBC.shrBorrow rfl rfl, BC.Subtype.refl rfl⟩

end BorrowCheck.LLBCA
