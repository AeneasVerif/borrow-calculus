module

public import BorrowCheck.LLBCA.Refinement
public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Compatibility name for the former candidate, now the approved semantics.
    This is a definitional alias, not a second representation relation. -/
abbrev CyclicCurrentCandidate := CyclicRepr
abbrev CyclicCurrentCandidateList := CyclicReprList
abbrev CyclicCurrentCandidateOpt := CyclicReprOpt

/-- Guard package retained for existing concrete witnesses. It now directly
    supplies an actual checked cyclic generator. -/
def CheckedCyclicCurrentCandidate (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (v w : Value), Ω.lookup i = some v ∧
    CyclicCurrentCandidate D Δ Γ v w ∧ CheckBinding D Δ Γ Ω i w ∧
    CyclicPairs D Δ Γ w ∧ EnvWrite Ω ⟨i, []⟩ w Ω'

theorem CheckedCyclicCurrentCandidate.toDirectRefine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : CheckedCyclicCurrentCandidate D Δ Γ Ω Ω') : DirectRefine D Δ Γ Ω Ω' := by
  obtain ⟨i, v, w, hl, hr, hc, hp, hw⟩ := h
  exact .cyclic hl hr hc hp hw

/-- Empty current lifetimes remain empty; this relation cannot resurrect one. -/
theorem CyclicCurrentCandidate.shrBorrow_lifetimes
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {ℓ ℓ' : LoanId} {P P' : Projs} {α₀ α'₀ : Lifetime}
    {τ₀ τ'₀ τ τ' : BC.Value} {α α' : Option Lifetime}
    (h : CyclicCurrentCandidate D Δ Γ
      (.shrBorrow ℓ P α₀ τ₀ α τ) (.shrBorrow ℓ' P' α'₀ τ'₀ α' τ')) :
    α'₀ = α₀ ∧ α' = α ∧ τ'₀ = τ₀ :=
  ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.1⟩

/-- The mandatory whole-binding check already demands support of each target
    SB current by its initial view, including inside retained payloads. -/
theorem CheckBinding.shared_current_support
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v : Value} {P : PathElems}
    {ℓ : LoanId} {P_b : Projs} {α₀ : Lifetime} {α : Option Lifetime} {τ₀ τ : BC.Value}
    (hcheck : CheckBinding D Δ Γ Ω i v)
    (hread : Read v P (.shrBorrow ℓ P_b α₀ τ₀ α τ)) :
    BC.SharedSubtype D Δ.toBC Γ τ₀ τ := by
  obtain ⟨b, old, hget, hwf, hrest⟩ := hcheck
  exact (hwf.read_at hread).2.1

end BorrowCheck.LLBCA

end
