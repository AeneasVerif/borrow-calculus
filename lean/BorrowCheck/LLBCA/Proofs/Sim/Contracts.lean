/-
  BorrowCheck.LLBCA.Proofs.Sim.Contracts — Public contracts for the exact LLBC^α-to-BC
  forward simulation.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowDep
public import BorrowCheck.LLBCA.EvalStatement

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Operand Rvalue Statement)

/-- Core operand simulation with exact value and environment conversion. -/
def CoreOpSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (op : Operand) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp D Δ Γ Ω op v Ω' ∧ Env.CoreSimInvariant D Δ Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Core operand simulation under a prefix of held intermediate values. -/
def CoreOpSimHeld (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env)
    (op : Operand) (τ : BC.Value) (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
    Env.CoreSimInvariant D Δ Γ (v :: held) Ω' ∧
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Core rvalue simulation with exact value and environment conversion. -/
def CoreRvSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (rv : Rvalue) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalRv D Δ Γ Ω rv v Ω' ∧ Env.CoreSimInvariant D Δ Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Core statement simulation with exact final environment conversion. -/
def CoreStmtSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (s : Statement)
    (Ω_r' : BC.Env) : Prop :=
  ∃ Ω' : Env,
    EvalStmt D Δ Γ Ω s Ω' ∧
    Env.CoreSimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω_r'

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
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Operand simulation under held intermediate values, including WF-CYCLE and
    the counted borrow-dependency invariant. -/
def OpSimHeld (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (held : List Value) (Ω : Env)
    (op : Operand) (τ : BC.Value) (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
    Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
    Env.BorrowDepAcyclic (Env.consAnonList (v :: held) Ω') ∧
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Rvalue simulation including WF-CYCLE (`Env.CyclesInside`). -/
def RvSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (rv : Rvalue) (τ : BC.Value)
    (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
    Ω'.toBC = Ω_r' ∧ ToBC v τ

/-- Statement simulation including WF-CYCLE (`Env.CyclesInside`). -/
def StmtSim (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (s : Statement)
    (Ω_r' : BC.Env) : Prop :=
  ∃ Ω' : Env,
    EvalStmt D Δ Γ Ω s Ω' ∧
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω_r'

end BorrowCheck.LLBCA

end
