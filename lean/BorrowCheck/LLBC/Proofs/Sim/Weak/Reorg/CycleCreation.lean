module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.GiveBack
@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.WeakWellFormed.create_cyclic_pair
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π_b : Path} {P_l : PathElems} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α β : Option Lifetime} {tp₀ tp tf : BC.Value} {ts : List BC.Value}
    {vc vc' : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α tp₀ tp vc))
    (hl : EnvRead Ω (π_b ++ (PathElem.deref :: P_l)) (.mutLoan vis ℓ α₀ α_l tf ts))
    (hinner : Write vc P_l (.cyclicMutLoan vis ℓ Α_c β tf ts) vc')
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none tp₀ tp (vc.sharedCore D) vc'.toBC vc') Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

end BorrowCheck.LLBCA

end
