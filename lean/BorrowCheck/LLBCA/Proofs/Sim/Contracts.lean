/-
  BorrowCheck.LLBCA.Proofs.Sim.Contracts — Public contracts for the exact LLBC^α-to-BC
  forward simulation.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Invariant
import BorrowCheck.LLBCA.EvalStatement

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Operand Rvalue Statement)

/-- Core operand simulation with exact value and environment conversion. -/
def CoreOpSim (Γ : LftCtx) (Ω : Env) (op : Operand) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp Γ Ω op v Ω' ∧ Env.CoreSimInvariant Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Core operand simulation under a prefix of held intermediate values. -/
def CoreOpSimHeld (Γ : LftCtx) (held : List Value) (Ω : Env)
    (op : Operand) (τ : BC.Value) (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
    Env.CoreSimInvariant Γ (v :: held) Ω' ∧ Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Core rvalue simulation with exact value and environment conversion. -/
def CoreRvSim (Γ : LftCtx) (Ω : Env) (rv : Rvalue) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalRv Γ Ω rv v Ω' ∧ Env.CoreSimInvariant Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Core statement simulation with exact final environment conversion. -/
def CoreStmtSim (Γ : LftCtx) (Ω : Env) (s : Statement)
    (Γ' : LftCtx) (Ω_r' : BC.Env) : Prop :=
  ∃ Ω' : Env,
    EvalStmt Γ Ω s Γ' Ω' ∧ Env.CoreSimInvariant Γ' [] Ω' ∧ Ω'.toBC = Ω_r'

/-- Operand simulation including borrow-graph acyclicity. -/
def OpSim (Γ : LftCtx) (Ω : Env) (op : Operand) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp Γ Ω op v Ω' ∧ Env.SimInvariant Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Operand simulation under held intermediate values, including acyclicity. -/
def OpSimHeld (Γ : LftCtx) (held : List Value) (Ω : Env)
    (op : Operand) (τ : BC.Value) (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
    Env.SimInvariant Γ (v :: held) Ω' ∧ Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Rvalue simulation including borrow-graph acyclicity. -/
def RvSim (Γ : LftCtx) (Ω : Env) (rv : Rvalue) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalRv Γ Ω rv v Ω' ∧ Env.SimInvariant Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Statement simulation including borrow-graph acyclicity. -/
def StmtSim (Γ : LftCtx) (Ω : Env) (s : Statement)
    (Γ' : LftCtx) (Ω_r' : BC.Env) : Prop :=
  ∃ Ω' : Env,
    EvalStmt Γ Ω s Γ' Ω' ∧ Env.SimInvariant Γ' [] Ω' ∧ Ω'.toBC = Ω_r'

end BorrowCheck.LLBCA
