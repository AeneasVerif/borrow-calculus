module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement
public import BorrowCheck.LLBCA.Proofs.Sim.CyclicFutureObservations

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Compatibility names for the now-approved whole-future representation. -/
abbrev CyclicFutureCandidate := CyclicRepr
abbrev CyclicFutureCandidateList := CyclicReprList
abbrev CyclicFutureCandidateOpt := CyclicReprOpt

structure CheckedCyclicFutureCandidate (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop where
  checked : ∃ i v w, Ω.lookup i = some v ∧ CyclicRepr D Δ Γ v w ∧
    CheckBinding D Δ Γ Ω i w ∧ CyclicPairs D Δ Γ w ∧ EnvWrite Ω ⟨i, []⟩ w Ω'

theorem CheckedCyclicFutureCandidate.toDirectRefine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : CheckedCyclicFutureCandidate D Δ Γ Ω Ω') : DirectRefine D Δ Γ Ω Ω' := by
  obtain ⟨i, v, w, hl, hr, hc, hp, hw⟩ := h.checked
  exact .cyclic hl hr hc hp hw

end BorrowCheck.LLBCA

end
