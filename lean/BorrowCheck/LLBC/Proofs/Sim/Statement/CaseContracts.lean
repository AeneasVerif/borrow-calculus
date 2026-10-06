module

public import BorrowCheck.LLBC.Proofs.Sim.Statement.ExecutionState
public import BorrowCheck.LLBC.Proofs.Sim.Statement.Blocks
public import BorrowCheck.LLBC.Proofs.Sim.Code.Erasure
@[expose] public section

namespace BorrowCheck.LLBCA

def Outcome.ExecutionState (D : BC.DeclCtx) (Δ : TyVarCtx) : Outcome → Prop
  | .state _ Γ Ω => LLBCA.ExecutionState D Δ Γ Ω
  | .abort | .outOfFuel => True

def StatementSimulation (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (n : Nat) (s : BC.Statement) (o : Outcome) : Prop :=
  ExecutionState D Δ Γ Ω → ∀ Ω_l, EnvToLLBC D Δ Ω Ω_l →
    ∃ o_l, LLBC.EvalStmt D Ω_l n (s.subst Δ.layoutSubst) o_l ∧
      OutcomeToLLBC D Δ o o_l ∧ o.ExecutionState D Δ

def BlockSimulation (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (n : Nat) (b : BC.Block) (o : Outcome) : Prop :=
  ExecutionState D Δ Γ Ω → ∀ Ω_l, EnvToLLBC D Δ Ω Ω_l →
    ∃ o_l, LLBC.EvalBlock D Ω_l n (BC.Block.subst Δ.layoutSubst b) o_l ∧
      OutcomeToLLBC D Δ o o_l ∧ o.ExecutionState D Δ

def StatementCodeSimulation (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (n : Nat) (s : BC.Statement) (o : Outcome) : Prop :=
  ∀ s_l, (s.subst Δ.layoutSubst).subst Program.eraseLifetimes =
    s_l.subst Program.eraseLifetimes →
    ExecutionState D Δ Γ Ω → ∀ Ω_l, EnvToLLBC D Δ Ω Ω_l →
      ∃ o_l, LLBC.EvalStmt D Ω_l n s_l o_l ∧
        OutcomeToLLBC D Δ o o_l ∧ o.ExecutionState D Δ

def BlockCodeSimulation (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (n : Nat) (b : BC.Block) (o : Outcome) : Prop :=
  ∀ b_l, BC.Block.subst Program.eraseLifetimes (BC.Block.subst Δ.layoutSubst b) =
    BC.Block.subst Program.eraseLifetimes b_l →
    ExecutionState D Δ Γ Ω → ∀ Ω_l, EnvToLLBC D Δ Ω Ω_l →
      ∃ o_l, LLBC.EvalBlock D Ω_l n b_l o_l ∧
        OutcomeToLLBC D Δ o o_l ∧ o.ExecutionState D Δ

theorem StatementCodeSimulation.fixed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {n : Nat} {s : BC.Statement} {o : Outcome} (h : StatementCodeSimulation D Δ Γ Ω n s o) :
    StatementSimulation D Δ Γ Ω n s o :=
  h (s.subst Δ.layoutSubst) rfl

theorem BlockCodeSimulation.fixed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {n : Nat} {b : BC.Block} {o : Outcome} (h : BlockCodeSimulation D Δ Γ Ω n b o) :
    BlockSimulation D Δ Γ Ω n b o :=
  h (BC.Block.subst Δ.layoutSubst b) rfl

theorem OutcomeToLLBC.state_inv {D : BC.DeclCtx} {Δ : TyVarCtx}
    {r : BC.Result} {Γ : BC.LftCtx} {Ω : Env} {o_l : LLBC.Outcome}
    (h : OutcomeToLLBC D Δ (.state r Γ Ω) o_l) :
    ∃ Ω_l, o_l = .state r Ω_l ∧ EnvToLLBC D Δ Ω Ω_l := by
  cases h with
  | abort he => cases he
  | outOfFuel he => cases he
  | state he hl hEnv => cases he; exact ⟨_, hl, hEnv⟩

theorem OutcomeToLLBC.lift_with_state {D : BC.DeclCtx} {Δ : TyVarCtx}
    {o o' : Outcome} {o_l : LLBC.Outcome} (h : OutcomeToLLBC D Δ o o_l)
    (hs : o.ExecutionState D Δ) (hl : o.lift = some o') :
    ∃ o'_l, o_l.lift = some o'_l ∧ OutcomeToLLBC D Δ o' o'_l ∧
      o'.ExecutionState D Δ := by
  cases h with
  | abort hr ht =>
      subst hr; subst ht
      simp only [Outcome.lift, Option.some.injEq] at hl
      subst o'
      exact ⟨.abort, rfl, .abort rfl rfl, trivial⟩
  | outOfFuel hr ht =>
      subst hr; subst ht
      simp only [Outcome.lift, Option.some.injEq] at hl
      subst o'
      exact ⟨.outOfFuel, rfl, .outOfFuel rfl rfl, trivial⟩
  | @state r Γ Ω Ω_l hr ht hEnv =>
      subst hr; subst ht
      cases r with
      | unit => cases hl
      | «return» =>
          simp only [Outcome.lift, Option.some.injEq] at hl
          subst o'
          exact ⟨.state .return Ω_l, rfl, .state rfl rfl hEnv, hs⟩
      | «break» m =>
          cases m with
          | zero =>
              simp only [Outcome.lift, Option.some.injEq] at hl
              subst o'
              exact ⟨.state .unit Ω_l, rfl, .state rfl rfl hEnv, hs⟩
          | succ m =>
              simp only [Outcome.lift, Option.some.injEq] at hl
              subst o'
              exact ⟨.state (.break m) Ω_l, rfl, .state rfl rfl hEnv, hs⟩
      | «continue» m =>
          cases m with
          | zero => cases hl
          | succ m =>
              simp only [Outcome.lift, Option.some.injEq] at hl
              subst o'
              exact ⟨.state (.continue m) Ω_l, rfl, .state rfl rfl hEnv, hs⟩

theorem OutcomeToLLBC.stop {D : BC.DeclCtx} {Δ : TyVarCtx}
    {o : Outcome} {o_l : LLBC.Outcome} (h : OutcomeToLLBC D Δ o o_l)
    (hs : o.isAbort ∨ o.isOutOfFuel) : o_l = .abort ∨ o_l = .outOfFuel := by
  cases h with
  | abort hr hl => exact Or.inl hl
  | outOfFuel hr hl => exact Or.inr hl
  | state hr hl hEnv =>
      subst hr
      rcases hs with ha | hf
      · cases ha
      · cases hf

end BorrowCheck.LLBCA

end
