module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.ExecutionStep
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceExecution

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Symbol-free declaration-body realization with the actual CALL handler discharged.
The specialized source interface retains arbitrary injective runtime namespaces.
Its transport certificate is constructed from the CALL clauses by
callee_sourceTransport; no framed body witness is a premise. -/
theorem callee_body_simulation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf)
    (n : Nat) : SourceBlockAt D Δ Γ₀ n :=
  source_block_with_frozen_calls hD (call_frozen_induction_step hD hbchk) n

/-- General CALL realization. The actual CALL induction handler and the
proved source strong induction discharge each other's interfaces without
any use of the old statement/block simulation theorem. -/
theorem call_simulation_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {n : Nat}
    {s : BC.Statement} {p : BC.Place} {f : String}
    {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
    {Out : Set BC.Outcome}
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf)
    (hs : s = .call p f αs τs ops)
    (hτsym : ∀ τ ∈ τs, τ.symbols = ∅)
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hf : Γ₀.frozen ⊆ Γ.frozen) (hc : Γ₀.constraints ⊆ Γ.constraints)
    (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hv : ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hbc : BC.EvalStmt D Δ.toBC Γ Ω.toBC s Out) :
    ∃ out, EvalStmt D Δ Γ Ω n s out ∧
      Outcome.Sim D Δ Out out ∧ OutcomeFrame Γ₀ Ω out :=
  call_realization_step hD hbchk
    (fun m _ => callee_body_simulation hD hbchk m)
    hs hτsym hty hf hc hi hv hbc

theorem call_simulation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {n : Nat}
    {s : BC.Statement} {p : BC.Place} {f : String}
    {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
    (hs : s = .call p f αs τs ops)
    (hτsym : ∀ τ ∈ τs, τ.symbols = ∅)
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) :
    StmtSim D Δ Γ n Ω s := by
  intro ν hinj hi Out hbc
  subst s
  have hv : ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ := by
    intro q hq P name w hr
    exact var_payload_frozen_of_wf (hi.core.wellFormedAndLive.bindingsWf q hq) hr
  obtain ⟨out, he, ho, -⟩ :=
    call_frozen_induction_step hD hbchk (n := n) (protectedSymbols := ∅)
      (fun m _ => callee_body_simulation hD hbchk m)
      hinj hτsym hi.core.wellFormedAndLive.tyVarsWf
      (fun _ h => h) (fun _ h => h) hi hv hbc
  exact ⟨out, he, ho⟩

/-- **BC→LLBCα simulation of `Eval-CallPtr`.** -/
theorem callPtr_simulation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {n : Nat}
    {s : BC.Statement} {p : BC.Place} {op : BC.Operand} {αs : List (Option Lifetime)}
    {ops : List BC.Operand} (hs : s = .callPtr p op αs ops)
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) :
    StmtSim D Δ Γ n Ω s := by
  intro ν hinj hi Out hbc
  subst s
  have hv : ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ := by
    intro q hq P name w hr
    exact var_payload_frozen_of_wf (hi.core.wellFormedAndLive.bindingsWf q hq) hr
  have hopid : operandWithSymbols ν = id := funext (operandWithSymbols_eq_self ν)
  simp only [statementWithSymbols, hopid, List.map_id] at hbc
  obtain ⟨out, he, ho, -, -⟩ :=
    callPtr_frozen_induction_step (call_frozen_induction_step hD hbchk) (n := n)
      (protectedSymbols := ∅)
      (fun m _ => callee_body_simulation hD hbchk m)
      hinj hi.core.wellFormedAndLive.tyVarsWf
      (fun _ h => h) (fun _ h => h) hi hv hbc
  exact ⟨out, he, ho⟩

end BorrowCheck.LLBCA.Call
