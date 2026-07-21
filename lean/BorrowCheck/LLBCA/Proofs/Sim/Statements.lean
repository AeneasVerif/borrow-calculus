/-
  BorrowCheck.LLBCA.Proofs.Sim.Statements — Shared statement shapes for the forward simulation.

  The LLBC^α ⇔ BC simulation is a *forward* simulation driven by the BC evaluation: given a BC
  evaluation step and an invariant + env-subtyping relating the LLBC^α state to the BC state,
  there is a matching LLBC^α step preserving the invariant, the env-subtyping, and producing a
  value that subtypes the BC result type.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Invariant
import BorrowCheck.LLBCA.Proofs.Sim.EnvSubtype
import BorrowCheck.LLBCA.EvalStatement

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Operand Rvalue Statement)

/-- Operand forward-simulation conclusion: from an LLBC^α state `Ω_l` related to the BC state,
    evaluating operand `op` yields a value `v` and state `Ω_l'` such that `(v, Ω_l')` is
    well-formed, `Ω_l'` still subtypes the BC result state `Ω_r'`, and `v ≤ τ`. -/
def OpSim (Γ : LftCtx) (Ω_l : Env) (op : Operand) (τ : BC.Value) (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω_l' : Env) (v : Value),
    EvalOp Γ Ω_l op v Ω_l' ∧ WellFormedVal Γ v Ω_l' ∧ EnvSubtype Γ Ω_l' Ω_r' ∧ HasType Γ v τ

/-- Rvalue forward-simulation conclusion (same shape as `OpSim`, for rvalues). -/
def RvSim (Γ : LftCtx) (Ω_l : Env) (rv : Rvalue) (τ : BC.Value) (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω_l' : Env) (v : Value),
    EvalRv Γ Ω_l rv v Ω_l' ∧ WellFormedVal Γ v Ω_l' ∧ EnvSubtype Γ Ω_l' Ω_r' ∧ HasType Γ v τ

/-- Statement (assignment) forward-simulation conclusion: from related states, evaluating `s`
    yields an LLBC^α state `Ω_l'` that is well-formed and still subtypes the BC result. -/
def StmtSim (Γ : LftCtx) (Ω_l : Env) (s : Statement) (Γ' : LftCtx) (Ω_r' : BC.Env) : Prop :=
  ∃ Ω_l' : Env, EvalStmt Γ Ω_l s Γ' Ω_l' ∧ Env.WellFormed Γ' Ω_l' ∧ EnvSubtype Γ' Ω_l' Ω_r'

/-! ### Exact-conversion simulation contracts

These are migrated case-by-case; the legacy contracts above are removed once every proof caller
uses exact conversion. -/

def ExactOpSim (Γ : LftCtx) (Ω : Env) (op : Operand) (τ : BC.Value) (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp Γ Ω op v Ω' ∧ Env.SimInvariant Γ [v] Ω' ∧ Ω'.toBC = Ω_r' ∧ ToBC v τ

def ExactOpSimHeld (Γ : LftCtx) (held : List Value) (Ω : Env)
    (op : Operand) (τ : BC.Value) (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalOp Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
    Env.SimInvariant Γ (v :: held) Ω' ∧ Ω'.toBC = Ω_r' ∧ ToBC v τ

def ExactRvSim (Γ : LftCtx) (Ω : Env) (rv : Rvalue) (τ : BC.Value) (Ω_r' : BC.Env) : Prop :=
  ∃ (Ω' : Env) (v : Value),
    EvalRv Γ Ω rv v Ω' ∧ Env.SimInvariant Γ [v] Ω' ∧ Ω'.toBC = Ω_r' ∧ ToBC v τ

def ExactStmtSim (Γ : LftCtx) (Ω : Env) (s : Statement)
    (Γ' : LftCtx) (Ω_r' : BC.Env) : Prop :=
  ∃ Ω' : Env,
    EvalStmt Γ Ω s Γ' Ω' ∧ Env.SimInvariant Γ' [] Ω' ∧ Ω'.toBC = Ω_r'

end BorrowCheck.LLBCA
