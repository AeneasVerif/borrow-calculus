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
    (hbchk : D.BorrowChecks)
    (n : Nat) : SourceBlockAt D Δ Γ₀ n :=
  source_block_with_frozen_calls hD (call_frozen_induction_step_prot hD hbchk) n

theorem call_simulation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {n : Nat}
    {s : BC.Statement} {p : BC.Place} {f : String}
    {αs : List Lifetime} {τs : List BC.Ty} {ops : List BC.Operand}
    (hs : s = .call p f αs τs ops)
    (hτsym : ∀ τ ∈ τs, τ.symbolicIds = ∅)
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hold : Env.LoansLanded D Γ Ω ∧ Env.PromiseLandedInv D Γ Ω) :
    StmtSim D Δ Γ n Ω s := by
  intro ν hinj hi Out hbc
  subst s
  have hv : ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ :=
    hi.varFrozen
  obtain ⟨out, he, ho, -⟩ :=
    call_frozen_induction_step hD hbchk (n := n) (Φ := fun _ => Γ.frozen) (protectedSymbols := ∅)
      (fun m _ => callee_body_simulation hD hbchk m)
      hinj hτsym hi.core.wellFormedAndLive.tyVarsWf
      (fun _ h => h) (fun _ h => h) hi hold hv hbc (fun _ => subset_rfl)
      (Env.TrackedUnexposed.of_untracked fun _ _ h => h)
      (Env.TrackedFree_m312A.of_untracked fun _ _ h => h)
  exact ⟨out, he, ho⟩

/-- **BC→LLBCα simulation of `Eval-CallPtr`.** -/
theorem callPtr_simulation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {n : Nat}
    {s : BC.Statement} {p : BC.Place} {op : BC.Operand} {αs : List Lifetime}
    {ops : List BC.Operand} (hs : s = .callPtr p op αs ops)
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hold : Env.LoansLanded D Γ Ω ∧ Env.PromiseLandedInv D Γ Ω) :
    StmtSim D Δ Γ n Ω s := by
  intro ν hinj hi Out hbc
  subst s
  have hv : ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ :=
    hi.varFrozen
  have hopid : operandWithSymbolicIds ν = id := funext (operandWithSymbolicIds_eq_self ν)
  simp only [statementWithSymbolicIds, hopid, List.map_id] at hbc
  obtain ⟨out, he, ho, -, -⟩ :=
    callPtr_frozen_induction_step (call_frozen_induction_step_prot hD hbchk) (n := n)
      (Φ := fun _ => Γ.frozen) (protectedSymbols := ∅)
      (fun m _ => callee_body_simulation hD hbchk m)
      hinj hi.core.wellFormedAndLive.tyVarsWf
      (fun _ h => h) (fun _ h => h) hi hold hv hbc (fun _ => subset_rfl)
      (Env.TrackedUnexposed.of_untracked fun _ _ h => h)
      (Env.TrackedFree_m312A.of_untracked fun _ _ h => h)
  exact ⟨out, he, ho⟩

end BorrowCheck.LLBCA.Call
