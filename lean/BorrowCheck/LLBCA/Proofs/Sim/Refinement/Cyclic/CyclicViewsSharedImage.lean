module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsOrdinary

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Checked cyclic representation lowers local BC images in SHARED subtyping.
    Unlike ordinary image transport, this accepts arbitrary pointwise future
    lowering. Source field typing and recursive shared decreases support newly
    exposed constructors; target WF alone would give only compatibility. -/
theorem CyclicRepr.toBC_shared
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α Α' : BC.LftSet} {allow allow' : Bool} {v w : Value}
    (hD : D.WellFormed) (h : CyclicRepr D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Α allow) (hw : w.WellFormed D Δ Γ Α' allow') :
    SharedSubtypeGhostPol D Δ Γ (.pm Γ) w.toBC v.toBC :=
  h.toBC_sharedSubtype hD hv hw

end BorrowCheck.LLBCA

end
