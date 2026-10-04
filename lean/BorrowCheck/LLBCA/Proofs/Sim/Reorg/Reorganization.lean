module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **Reorganization simulates**, with an injective output namespace
interpreting the actual result exactly as the checked result. -/
theorem reorganization_sim {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hbc : BC.Reorg D Δ.toBC Γ Ω.toBC Γ' Ω_r')
    (hD : D.WellFormed) :
    ∃ Ω',
      Reorg D Δ Γ S Ω Γ' S' Ω' ∧
      Env.SimInvariant D Δ Γ' S [] Ω' ∧
      (∃ ν : SymbolId → SymbolId, Function.Injective ν ∧
        Ω'.toBCWithSymbols ν = Ω_r') := by
  /- OWNER DECISION (S migration): as threaded, `S'` is an auto-bound implicit, so this
     statement is universally quantified over the output facts and is false whenever `S'`
     is not reachable from `S` (reorganization only grows `S`, via `Reorg-FreshSymbolic`).
     It also states the output invariant at the input facts `S`. The provable form, proved as
     `reorganization_steps_sim`, is `∃ S' Ω', Reorg D Δ Γ S Ω Γ' S' Ω' ∧
     Env.SimInvariant D Δ Γ' S' [] Ω' ∧ …` (the shape of `ReorgSimWithSymbols`).
     Changing this top-level statement needs owner approval. -/
  sorry

end BorrowCheck.LLBCA

end
