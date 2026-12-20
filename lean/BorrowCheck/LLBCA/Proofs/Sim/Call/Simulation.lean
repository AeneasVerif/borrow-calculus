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

private theorem outer_validBC_of_frozen_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ_bc Γ_l : BC.LftCtx} {Ω : Env}
    (hfrz : Γ_l.frozen = Γ_bc.frozen) (hi : Env.SimInvariant D Δ Γ_l [] Ω) :
    ∀ x v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live := by
  intro x v hm a ha
  have hof := hi.core.outerFrozen x v (by simpa only [Env.consAnonList_nil] using hm) (Finset.mem_union_left _ ha)
  rw [Env.hctx_frozen] at hof
  rcases Finset.mem_union.mp hof with h1 | h2
  · exact Γ_bc.frozenLive (hfrz ▸ h1)
  · exfalso
    have hnh : a ∉ Ω.hidden :=
      hi.hiddenWf.not_mem_named (by simpa only [Env.consAnonList_nil] using
        Env.mem_bindings_of_mem_outFrames hm) a ha
    exact hnh (List.mem_toFinset.mp (Env.reach_subset_hidden Ω _ h2))

theorem call_simulation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_bc Γ_l : BC.LftCtx} {Ω : Env} {n : Nat}
    {s : BC.Statement} {p : BC.Place} {f : String}
    {αs : List Lifetime} {τs : List BC.Ty} {ops : List BC.Operand}
    (hs : s = .call p f αs τs ops)
    (hτsym : ∀ τ ∈ τs, τ.symbolicIds = ∅)
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hold : Env.LoansLanded D Γ_l Ω ∧ Env.PromiseLandedInv D Γ_l Ω ∧ Env.CallReady D Γ_l Ω ∧
      Env.RbCallReady Ω) :
    StmtSim D Δ Γ_bc Γ_l n Ω s := by
  intro ν hinj hcons hfrz hiso hval hi Out hbc
  subst s
  have hv : ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ_l :=
    hi.varFrozen
  obtain ⟨out, he, ho, -, -⟩ :=
    call_frozen_induction_step hD hbchk (n := n) (Φ := fun _ => Γ_l.frozen) (protectedSymbols := ∅)
      (fun m _ => callee_body_simulation hD hbchk m)
      hinj hτsym hi.core.wellFormedAndLive.tyVarsWf
      (fun _ h => h) (fun _ h => h) (fun _ hc => .assum hc) hcons hiso hval
      (outer_validBC_of_frozen_eq hfrz hi)
      hi hold hv hbc (fun _ => subset_rfl)
      (Env.TrackedUnexposed.of_untracked fun _ _ h => h)
  exact ⟨out, he, ho.toSim hfrz⟩

/-- **BC→LLBCα simulation of `Eval-CallPtr`.** -/
theorem callPtr_simulation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_bc Γ_l : BC.LftCtx} {Ω : Env} {n : Nat}
    {s : BC.Statement} {p : BC.Place} {op : BC.Operand} {αs : List Lifetime}
    {ops : List BC.Operand} (hs : s = .callPtr p op αs ops)
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hold : Env.LoansLanded D Γ_l Ω ∧ Env.PromiseLandedInv D Γ_l Ω ∧ Env.CallReady D Γ_l Ω ∧
      Env.RbCallReady Ω) :
    StmtSim D Δ Γ_bc Γ_l n Ω s := by
  intro ν hinj hcons hfrz hiso hval hi Out hbc
  subst s
  have hv : ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ_l :=
    hi.varFrozen
  have hopid : operandWithSymbolicIds ν = id := funext (operandWithSymbolicIds_eq_self ν)
  simp only [statementWithSymbolicIds, hopid, List.map_id] at hbc
  obtain ⟨out, he, ho, -⟩ :=
    callPtr_frozen_induction_step (call_frozen_induction_step_prot hD hbchk) (n := n)
      (Φ := fun _ => Γ_l.frozen) (protectedSymbols := ∅)
      (fun m _ => callee_body_simulation hD hbchk m)
      hinj hi.core.wellFormedAndLive.tyVarsWf
      (fun _ h => h) (fun _ h => h) (fun _ hc => .assum hc) hcons hiso hval
      (outer_validBC_of_frozen_eq hfrz hi)
      hi hold hv hbc (fun _ => subset_rfl)
      (Env.TrackedUnexposed.of_untracked fun _ _ h => h)
  exact ⟨out, he, ho.toSim hfrz⟩

end BorrowCheck.LLBCA.Call
