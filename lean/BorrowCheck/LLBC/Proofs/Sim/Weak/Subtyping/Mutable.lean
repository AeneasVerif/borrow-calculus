module

public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Refinement
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Statements
public import BorrowCheck.LLBC.Proofs.Sim.Operand.RawRelocation
@[expose] public section

namespace BorrowCheck.LLBCA

theorem EnvWrite.weak_subtype_mutable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {π : Path} {v v' : Value}
    {Γs : BC.LftCtx}
    (hs : LLBC.SimInv D Δ Γ Ω) (hp : Place Γ Ω p .mut v π)
    (hsub : Subtype D Δ Γs ∅ Ω.loanSet v v') (hΔs : TyVarCtx.WellFormed D Δ Γs)
    (hw : EnvWrite Ω π v' Ω') :
    LLBC.SimInv D Δ Γ Ω' := by
  obtain ⟨hsafe, hclosed⟩ := hp.cycleSafe hs.2 ⟨by simp, fun α => by simp⟩
  have hweak : Ω.WeakWellFormed D Δ Γs := hs.1.recontextualize hΔs
  have hweak' := hsub.write_weak (Finset.Subset.refl _) hweak hp.read_at_output hw
  exact ⟨hweak'.recontextualize hs.1.tyVarsWf,
    hs.2.envWrite hw (hsub.closedCycles hclosed) hsafe⟩

theorem Subtype.mutable_write_transfer
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env}
    {p : BC.Place} {π : Path} {v v' : Value} {Γs : BC.LftCtx}
    (hsub : Subtype D Δ Γs ∅ Ω.loanSet v v') (hΔs : TyVarCtx.WellFormed D Δ Γs)
    (hp : Place Γ Ω p .mut v π) (hw : EnvWrite Ω π v' Ω')
    (hs : LLBC.SimInv D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧
      LLBC.SimInv D Δ Γ Ω' := by
  have hr := hp.read_at_output
  have hv := hs.1.read hr
  have hv' := hv.subtype hs.1.declsWf hsub
  have hcompat : BC.Compat D v.toBC v'.toBC :=
    (hsub.weak_compat hs.1.declsWf hv).2
  have hstate := RefinementSimulation.State.of_simInv hs
  obtain ⟨Ω'_l, hreorg, hrel, hmem⟩ :=
    RefinementSimulation.write_transfer hstate hEnv hr hw (by
      intro w hval
      obtain ⟨w', hval', hchange, hm'⟩ := SubtypingSimulation.subtype_value hsub hs.1.declsWf
        hs.1.tyVarsWf.typesClosed (hstate.memory.read hr) hval hv
      exact ⟨w', hval', hchange, hm', hv'.cyclicBaseShape, hcompat⟩)
  exact ⟨Ω'_l, hreorg, hrel, hw.weak_subtype_mutable hs hp hsub hΔs⟩

end BorrowCheck.LLBCA

end
