module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceResult

@[expose] public section

namespace BorrowCheck.LLBCA.Call

def SourceStatementAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (n : Nat) : Prop :=
  ∀ {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst} {saved E : Env}
    {Ω_s : BC.Env} {s : BC.Statement} {Out : Set BC.Outcome},
    SourceTransport D Δ Γ₀ Γ f_d σ saved →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.live →
    Γ₀.constraints ⊆ Γ.constraints →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E →
    E.BorrowDepAcyclic →
    E.toBC = substEnv σ Ω_s →
    (∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    FrameTransport saved E.outFrames →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω_s s Out →
    ∃ out, EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) E n (s.subst σ) out ∧
      SourceResult D Δ Γ₀ Γ f_d σ E Out out

/-- Strong induction proposition at one actual runtime fuel. All syntax and
typing premises refer to the original source body, before substitution. -/
def SourceBlockAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (n : Nat) : Prop :=
  ∀ {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst} {saved E : Env}
    {Ω_s : BC.Env} {b : BC.Block} {Out : Set BC.Outcome},
    SourceTransport D Δ Γ₀ Γ f_d σ saved →
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.live →
    Γ₀.constraints ⊆ Γ.constraints →
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω_s.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E →
    E.BorrowDepAcyclic →
    E.toBC = substEnv σ Ω_s →
    (∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    FrameTransport saved E.outFrames →
    BC.EvalBlock D f_d.tyVarCtx Ξ Ω_s b Out →
    ∃ out, EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) E n (BC.Block.subst σ b) out ∧
      SourceResult D Δ Γ₀ Γ f_d σ E Out out

/-- Interface for the actual CALL proof in the strong induction. It may use
source-block realization only at strictly smaller fuel, including for a
different declaration/substitution/saved caller. It assumes no body witness
at the current fuel and no old weak CALL simulation. -/
def CallInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place} {f : String}
      {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
      {Out : Set BC.Outcome},
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.live →
    Γ₀.constraints ⊆ Γ.constraints →
    Env.SimInvariant D Δ Γ [] Ω →
    Ω.BorrowDepAcyclic →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    BC.EvalStmt D Δ.toBC Γ Ω.toBC (.call p f αs τs ops) Out →
    ∃ out, EvalStmt D Δ Γ Ω n (.call p f αs τs ops) out ∧
      Outcome.Sim D Δ Out out ∧ OutcomeFrame Γ₀ Ω out

/-- The actual nested-call use has the stronger frozen provenance inclusion,
not just liveness: liftContext puts all CALL-base live names in its frozen
set. This is a proof-interface guard, discharged before invoking the handler. -/
def CallFrozenInductionStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) : Prop :=
  ∀ {n : Nat},
    (∀ m, m < n → SourceBlockAt D Δ Γ₀ m) →
    ∀ {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place} {f : String}
      {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
      {Out : Set BC.Outcome},
    TyVarCtx.WellFormed D Δ Γ₀ →
    Γ₀.frozen ⊆ Γ.frozen →
    Γ₀.constraints ⊆ Γ.constraints →
    Env.SimInvariant D Δ Γ [] Ω →
    Ω.BorrowDepAcyclic →
    (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
    BC.EvalStmt D Δ.toBC Γ Ω.toBC (.call p f αs τs ops) Out →
    ∃ out, EvalStmt D Δ Γ Ω n (.call p f αs τs ops) out ∧
      Outcome.Sim D Δ Out out ∧ OutcomeFrame Γ₀ Ω out

theorem CallInductionStep.frozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (h : CallInductionStep D Δ Γ₀) : CallFrozenInductionStep D Δ Γ₀ := by
  intro n ih Γ Ω p f αs τs ops Out ht hf hc hi ha hv hbc
  exact h ih ht (fun α hα => Γ.frozenLive (hf hα)) hc hi ha hv hbc

end BorrowCheck.LLBCA.Call
