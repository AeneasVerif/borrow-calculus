/-
  BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts — Public contracts for the LLBC^α-to-BC
  forward simulation.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowDep
public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.Proofs.Sim.Core.SymbolicInterfaces

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Operand Rvalue Statement Block)

/-- Core operand simulation with exact value and environment conversion. -/
def CoreOpSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (op : Operand) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp D Δ Γ Ω op v Ω' ∧ Env.CoreSimInvariant D Δ Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ v.toBC = τ

/-- Core operand simulation under a prefix of held intermediate values. -/
def CoreOpSimHeld (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env)
    (op : Operand) (τ : BC.Value) (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
    Env.CoreSimInvariant D Δ Γ (v :: held) Ω' ∧
    Ω'.toBC = Ω_r' ∧ v.toBC = τ

/-- Core rvalue simulation with exact value and environment conversion. -/
def CoreRvSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (rv : Rvalue) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalRv D Δ Γ Ω rv v Ω' ∧ Env.CoreSimInvariant D Δ Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ v.toBC = τ


/-- Operand simulation including cycle containment and counted
    borrow-dependency acyclicity in the result's simulation invariant. -/
def OpSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (op : Operand) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp D Δ Γ Ω op v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ v.toBC = τ

/-- Operand simulation under held intermediate values, including WF-CYCLE and
    the counted borrow-dependency invariant. -/
def OpSimHeld (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env)
    (op : Operand) (τ : BC.Value) (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
    Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
    Ω'.toBC = Ω_r' ∧ v.toBC = τ

/-- Rvalue simulation including cycle containment and counted
    borrow-dependency acyclicity in the result's simulation invariant. -/
def RvSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (rv : Rvalue) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ v.toBC = τ

/-! ### Statement and block simulation

The obligation an LLBC^α *outcome* discharges against the BC outcome set, and
the two forward-simulation statements built on it. See `doc/Proofs/llbca.typ`
(§ Statement evaluation) for the rules, and § Simulation of BC for the
statements (`Outcome.Sim` is the reference's `out_sim`).

Running out of fuel discharges nothing: the LLBC^α run simply stopped, and the
fuel-monotonicity theorem (`Sim/Core/Fuel.lean`) is what lets a caller re-run it with
more. Aborting discharges nothing either: BC does not track aborts, so an
LLBC^α abort is always accepted. Giving control back must land on a BC outcome
with the *same* result and lifetime context, at the environment interpreted by
one injective result namespace, and must re-establish the invariant.

Counted borrow-dependency acyclicity is part of the simulation invariant at
both endpoints, including intermediate states in mutual statement/block
recursion. -/

/-- What an LLBC^α outcome must satisfy to simulate a BC outcome set. -/
def Outcome.Sim (D : BC.DeclCtx) (Δ : TyVarCtx) (Out : Set BC.Outcome) :
    Outcome → Prop
  | .outOfFuel => True
  | .abort => True
  | .state r Γ' Ω' =>
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      ∃ σ' : SymbolId → SymbolId, Function.Injective σ' ∧
        BC.Outcome.state r Γ' (Ω'.toBCWithSymbols σ') ∈ Out

/-- Statement simulation at one injective input namespace and fuel `n`. -/
def StmtSimWithSymbols (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat)
    (ν : SymbolId → SymbolId) (Ω : Env) (s : Statement) : Prop :=
  Function.Injective ν →
  Env.SimInvariant D Δ Γ [] Ω →
  ∀ Out : Set BC.Outcome,
    BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbols ν) (statementWithSymbols ν s) Out →
    ∃ out : Outcome, EvalStmt D Δ Γ Ω n s out ∧ Outcome.Sim D Δ Out out

/-- Block simulation at one injective input namespace and fuel `n`. -/
def BlockSimWithSymbols (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat)
    (ν : SymbolId → SymbolId) (Ω : Env) (b : Block) : Prop :=
  Function.Injective ν →
  Env.SimInvariant D Δ Γ [] Ω →
  ∀ Out : Set BC.Outcome,
    BC.EvalBlock D Δ.toBC Γ (Ω.toBCWithSymbols ν) (blockWithSymbols ν b) Out →
    ∃ out : Outcome, EvalBlock D Δ Γ Ω n b out ∧ Outcome.Sim D Δ Out out

/-- **Statement simulation** at fuel `n`, for every injective input namespace. -/
def StmtSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat)
    (Ω : Env) (s : Statement) : Prop :=
  ∀ ν : SymbolId → SymbolId, StmtSimWithSymbols D Δ Γ n ν Ω s

/-- **Block simulation** at fuel `n`, for every injective input namespace. -/
def BlockSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat)
    (Ω : Env) (b : Block) : Prop :=
  ∀ ν : SymbolId → SymbolId, BlockSimWithSymbols D Δ Γ n ν Ω b

/-- Statement simulation at one injective input namespace and fuel `n`, up to a reorganization
    prefix that keeps the lifetime context: LLBCα's Eval-Match has no reorganization prefix of
    its own, and a reveal (Eval-Match-Adt with existential lifetimes) first renames the hidden
    lifetimes to BC's fresh names and prepares the fields (`reveal_sim`). The prefix is the
    identity unless the statement is a `match`; `block_sim` absorbs it into the reorganization
    that precedes the statement in its block (Eval-Block-Seq). -/
def StmtSimPrefixWithSymbols (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat)
    (ν : SymbolId → SymbolId) (Ω : Env) (s : Statement) : Prop :=
  Function.Injective ν →
  Env.SimInvariant D Δ Γ [] Ω →
  ∀ Out : Set BC.Outcome,
    BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbols ν) (statementWithSymbols ν s) Out →
    ∃ (Ω₀ : Env) (out : Outcome), Reorg D Δ Γ Ω Γ Ω₀ ∧
      ((∀ p bs, s ≠ .match p bs) → Ω₀ = Ω) ∧
      EvalStmt D Δ Γ Ω₀ n s out ∧ Outcome.Sim D Δ Out out

/-- `StmtSimPrefixWithSymbols` for every injective input namespace. -/
def StmtSimPrefix (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat)
    (Ω : Env) (s : Statement) : Prop :=
  ∀ ν : SymbolId → SymbolId, StmtSimPrefixWithSymbols D Δ Γ n ν Ω s

end BorrowCheck.LLBCA

end
