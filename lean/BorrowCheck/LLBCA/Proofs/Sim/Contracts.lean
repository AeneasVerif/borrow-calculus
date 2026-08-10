/-
  BorrowCheck.LLBCA.Proofs.Sim.Contracts — Public contracts for the exact LLBC^α-to-BC
  forward simulation.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Invariant
import BorrowCheck.LLBCA.EvalStatement

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Operand Rvalue Statement)

/-- Core operand simulation with exact value and environment conversion. -/
def CoreOpSim (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (op : Operand) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp Δ Γ Ω op v Ω' ∧ Env.CoreSimInvariant Δ Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Core operand simulation under a prefix of held intermediate values. -/
def CoreOpSimHeld (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env)
    (op : Operand) (τ : BC.Value) (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
    Env.CoreSimInvariant Δ Γ (v :: held) Ω' ∧
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Core rvalue simulation with exact value and environment conversion. -/
def CoreRvSim (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (rv : Rvalue) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalRv Δ Γ Ω rv v Ω' ∧ Env.CoreSimInvariant Δ Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Core statement simulation with exact final environment conversion. -/
def CoreStmtSim (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (s : Statement)
    (Ω_r' : BC.Env) : Prop :=
  ∃ Ω' : Env,
    EvalStmt Δ Γ Ω s Ω' ∧
    Env.CoreSimInvariant Δ Γ [] Ω' ∧ Ω'.toBC = Ω_r'

/-- Operand simulation including borrow-graph acyclicity. -/
def OpSim (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (op : Operand) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp Δ Γ Ω op v Ω' ∧ Env.SimInvariant Δ Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Operand simulation under held intermediate values, including acyclicity. -/
def OpSimHeld (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env)
    (op : Operand) (τ : BC.Value) (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
    Env.SimInvariant Δ Γ (v :: held) Ω' ∧
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Rvalue simulation including borrow-graph acyclicity. -/
def RvSim (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (rv : Rvalue) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalRv Δ Γ Ω rv v Ω' ∧ Env.SimInvariant Δ Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Statement simulation including borrow-graph acyclicity. -/
def StmtSim (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (s : Statement)
    (Ω_r' : BC.Env) : Prop :=
  ∃ Ω' : Env,
    EvalStmt Δ Γ Ω s Ω' ∧
    Env.SimInvariant Δ Γ [] Ω' ∧ Ω'.toBC = Ω_r'

end BorrowCheck.LLBCA
