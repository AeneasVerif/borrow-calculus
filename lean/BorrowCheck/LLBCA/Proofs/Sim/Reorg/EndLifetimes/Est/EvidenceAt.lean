module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.Evidence
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Initialize

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! # The carried endable evidence of the phase (proof layer, EndLifetimes only)

`Env.EvidenceAt`: every named binding of the current frame has endable evidence
(`Value.EndableEvidence`, in `kill(Γ, Α)`). Set at the regular entry from BC's
`endable(kill(Γ, Α), toBC(Ω))`; carried along the runtime phase (Round 52 design). It is not a
simulation or reorganization invariant. -/

/-- The endable evidence of the named roots of the current frame. -/
def Env.EvidenceAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γv : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) : Prop :=
  ∀ {x : String} {v : Value}, (.named x, v) ∈ Ω.curFrame.bindings →
    v.EndableEvidence D Δ Γ Γv Alpha

/-- **`Env.EvidenceAt` at the regular entry**, from BC's `endable(kill(Γ, Α), toBC(Ω))`. -/
theorem Env.SimInvariant.evidenceAt_entry {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) Ω.toBC) :
    Env.EvidenceAt D Δ Γ Γv Alpha Ω := by
  have hE : Endable D Δ (Γ.killSet Alpha) Ω := Env.SimInvariant.endable_of_toBC (Ω := Ω)
    (by simpa [Env.consAnonList] using hinv.core.wellFormedAndLive) hgroup
    (by simpa [Env.consAnonList] using hinv.varFrozen) hall
  intro x v hp
  exact .endable rfl (hE hp)

end BorrowCheck.LLBCA

end
