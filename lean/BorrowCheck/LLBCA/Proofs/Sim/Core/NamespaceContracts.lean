module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts
public import BorrowCheck.LLBCA.Proofs.Symbols

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Statement Block)

/-! Namespace-indexed interfaces for simulation. These definitions do not assert
realization of their targets. -/

/-- The full output invariant and one injective namespace for the whole returned
    environment. The result and lifetime context are exactly those of BC. -/
abbrev Outcome.SimWithSymbols := Outcome.Sim

/-- Reorganization result target, not a theorem realizing an arbitrary BC step.
    It requires a real LLBCα reorganization, the entire frozen final invariant,
    and exact conversion to the requested BC environment under one injective map. -/
def ReorgSimWithSymbols (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (S : SymbolFacts) (Ω : Env) (Γ' : LftCtx) (Ω_r' : BC.Env) : Prop :=
  ∃ (S' : SymbolFacts) (Ω' : Env),
    Reorg D Δ Γ S Ω Γ' S' Ω' ∧ Env.SimInvariant D Δ Γ' S' [] Ω' ∧
    ∃ σ' : SymbolId → SymbolId, Function.Injective σ' ∧
      Ω'.toBCWithSymbols σ' = Ω_r'

end BorrowCheck.LLBCA

end
