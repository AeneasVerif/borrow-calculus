/-
  BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts — Public contracts for the exact LLBC^α-to-BC
  forward simulation.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowDep
public import BorrowCheck.LLBCA.EvalStatement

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


/-- Operand simulation including WF-CYCLE (`Env.CyclesInside`) and the counted
    borrow-dependency invariant.

    `Env.BorrowDepAcyclic` is carried in the conclusion rather than in
    `Env.SimInvariant` because the environment produced by an operand step is
    existentially bound here, and consumers that chain two operand evaluations
    (`rvU32Add_sim`, and `operand_sim_held`'s `Op-Tuple` case) need the
    invariant for the *intermediate* environment. -/
def OpSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (op : Operand) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp D Δ Γ Ω op v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
    Env.BorrowDepAcyclic (Env.consAnonList [v] Ω') ∧
    Ω'.toBC = Ω_r' ∧ v.toBC = τ

/-- Operand simulation under held intermediate values, including WF-CYCLE and
    the counted borrow-dependency invariant. -/
def OpSimHeld (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env)
    (op : Operand) (τ : BC.Value) (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
    Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
    Env.BorrowDepAcyclic (Env.consAnonList (v :: held) Ω') ∧
    Ω'.toBC = Ω_r' ∧ v.toBC = τ

/-- Rvalue simulation including WF-CYCLE (`Env.CyclesInside`). -/
def RvSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (rv : Rvalue) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ v.toBC = τ

/-! ### Statement and block simulation

The obligation an LLBC^α *outcome* discharges against the BC outcome set, and
the two forward-simulation statements built on it. See `doc/Proofs/llbca.typ`
(§ Statement evaluation) for the rules.

Running out of fuel discharges nothing: the LLBC^α run simply stopped, and the
fuel-monotonicity theorem (`Sim/Core/Fuel.lean`) is what lets a caller re-run it with
more. Aborting must be one of the ways BC allows the statement to abort. Giving
control back must land on a BC outcome with the *same* result and lifetime
context, at the converted environment, and must re-establish the invariant.

The counted borrow-dependency invariant is re-established too, exactly as
`OpSim` does: it is a hypothesis of `StmtSim` and `BlockSim`, so the mutual
recursion — a block evaluating its first statement and then its tail — could
not proceed without it. -/

/-- What an LLBC^α outcome must satisfy to simulate a BC outcome set. -/
def Outcome.Sim (D : BC.DeclCtx) (Δ : TyVarCtx) (Out : Set BC.Outcome) :
    Outcome → Prop
  | .outOfFuel => True
  | .abort => BC.Outcome.abort ∈ Out
  | .state r Γ' Ω' =>
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      Ω'.BorrowDepAcyclic ∧
      BC.Outcome.state r Γ' Ω'.toBC ∈ Out

/-- **Statement simulation** at fuel `n`. -/
def StmtSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat)
    (Ω : Env) (s : Statement) : Prop :=
  Env.SimInvariant D Δ Γ [] Ω →
  Ω.BorrowDepAcyclic →
  ∀ Out : Set BC.Outcome,
    BC.EvalStmt D Δ.toBC Γ Ω.toBC s Out →
    ∃ out : Outcome, EvalStmt D Δ Γ Ω n s out ∧ Outcome.Sim D Δ Out out

/-- **Block simulation** at fuel `n`. -/
def BlockSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat)
    (Ω : Env) (b : Block) : Prop :=
  Env.SimInvariant D Δ Γ [] Ω →
  Ω.BorrowDepAcyclic →
  ∀ Out : Set BC.Outcome,
    BC.EvalBlock D Δ.toBC Γ Ω.toBC b Out →
    ∃ out : Outcome, EvalBlock D Δ Γ Ω n b out ∧ Outcome.Sim D Δ Out out

end BorrowCheck.LLBCA

end
