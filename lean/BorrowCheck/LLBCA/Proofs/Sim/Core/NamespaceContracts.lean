module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts
public import BorrowCheck.LLBCA.Proofs.Symbols

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Statement Block)

/-! Additive targets for simulation with an evolving injective symbol namespace.
These definitions do not assert realization of the targets. The identity-only
contracts remain unchanged; code, type-variable contexts, and runtime values are
not renamed. -/

/-- The full output invariant and one injective namespace for the whole returned
    environment. The result and lifetime context are exactly those of BC. -/
def Outcome.SimWithSymbols (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Out : Set BC.Outcome) : Outcome → Prop
  | .outOfFuel => True
  | .abort => BC.Outcome.abort ∈ Out
  | .state r Γ' Ω' =>
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      ∃ σ' : SymbolId → SymbolId, Function.Injective σ' ∧
        BC.Outcome.state r Γ' (Ω'.toBCWithSymbols σ') ∈ Out

/-- Statement-simulation target at source namespace `σ` and fuel `n`.
    The actual run uses the same statement, not a renamed statement. -/
def StmtSimWithSymbols (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat)
    (σ : SymbolId → SymbolId) (Ω : Env) (s : Statement) : Prop :=
  Function.Injective σ →
  Env.SimInvariant D Δ Γ [] Ω →
  ∀ Out : Set BC.Outcome,
    BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbols σ) s Out →
    ∃ out : Outcome, EvalStmt D Δ Γ Ω n s out ∧ Outcome.SimWithSymbols D Δ Out out

/-- Block-simulation target at source namespace `σ` and fuel `n`.
    A returned state may use a different injective result namespace. -/
def BlockSimWithSymbols (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat)
    (σ : SymbolId → SymbolId) (Ω : Env) (b : Block) : Prop :=
  Function.Injective σ →
  Env.SimInvariant D Δ Γ [] Ω →
  ∀ Out : Set BC.Outcome,
    BC.EvalBlock D Δ.toBC Γ (Ω.toBCWithSymbols σ) b Out →
    ∃ out : Outcome, EvalBlock D Δ Γ Ω n b out ∧ Outcome.SimWithSymbols D Δ Out out

/-- Reorganization result target, not a theorem realizing an arbitrary BC step.
    It requires a real LLBCα reorganization, the entire frozen final invariant,
    and exact conversion to the requested BC environment under one injective map. -/
def ReorgSimWithSymbols (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω_r' : BC.Env) : Prop :=
  ∃ Ω' : Env, Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
    ∃ σ' : SymbolId → SymbolId, Function.Injective σ' ∧
      Ω'.toBCWithSymbols σ' = Ω_r'

end BorrowCheck.LLBCA

end
