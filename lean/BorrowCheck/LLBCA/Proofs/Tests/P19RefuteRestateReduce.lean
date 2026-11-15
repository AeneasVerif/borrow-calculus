module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule

/-! Scratch validation of #19 (never imported, never committed): the CMB case of
`read_endableEvidence` / `unkeptChild_endableEvidence` reduces, with the already proved
`Value.EndableEvidence.of_hasType`, to an endable source of the partner cyclic loan's base
future type, the content being typed at it by `Env.WellFormed.cmbToCml`. -/

namespace BorrowCheck.LLBCA

open private Value.EndableEvidence Value.EndableEvidence.of_hasType BCValueEndableSource
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule

private theorem P19RefuteRestate.cmb_evidence_of_cmlSource {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (henv : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hcml : ∀ {π_l : Path} {vis : Bool} {α : Option Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value}, EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      BCValueEndableSource D Δ Γ Alpha τ_f) :
    v_c.EndableEvidence D Δ Γ Alpha := by
  obtain ⟨π_l, vis, α, τ_f, τs, hl, hty⟩ := hinv.wellFormed.cmbToCml henv
  exact .of_hasType hty (.refl rfl) (hcml hl)

end BorrowCheck.LLBCA

#print axioms BorrowCheck.LLBCA.P19RefuteRestate.cmb_evidence_of_cmlSource
