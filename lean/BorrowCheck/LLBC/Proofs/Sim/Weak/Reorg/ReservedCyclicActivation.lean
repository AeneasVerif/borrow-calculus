module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.RuntimeSequence
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedCyclicActivate

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.activateCyclic_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π_l : Path} {P : PathElems} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
    {Α_c : BC.LftSet} {current cut : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hborrow : Read current P (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
    (hcut : Write current P
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b) cut)
    (hwrite : EnvWrite Ω π_l
      (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut)
      else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

end BorrowCheck.LLBCA

end
