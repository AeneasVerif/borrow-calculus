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
  source_block_with_frozen_calls hD (call_frozen_induction_step hD hbchk) n

/-- The type-variable context is well formed in `toBC(Γ)` (same frozen lifetimes). -/
theorem _root_.BorrowCheck.LLBCA.TyVarCtx.WellFormed.toBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (h : TyVarCtx.WellFormed D Δ Γ.toLftCtx) : TyVarCtx.WellFormed D Δ Γ.toBC := by
  refine ⟨h.concrete, h.symbols, h.typesWf, ?_, h.copy, h.move, ?_⟩
  · intro name τ hτ
    have hfz := h.frozen hτ
    -- TODO(exadt-w3): `AllFrozen` only reads the frozen lifetimes, and `toBC(Γ)` has the
    -- frozen lifetimes of `Γ`; transport `hfz` by induction on the value.
    exact sorry
  intro name hname
  obtain ⟨τ, hτ, hfg⟩ := h.forget hname
  refine ⟨τ, hτ, ?_⟩
  -- TODO(exadt-w3): `frozenOnly(toBC(Γ)) = frozenOnly(Γ)`: both have the frozen lifetimes
  -- as live and frozen sets; their constraints agree since an outlives path of `Γ` between
  -- frozen (hence non-hidden) lifetimes never visits a hidden lifetime (`hiddenConstraints`:
  -- a constraint leaving a hidden lifetime ends in a hidden lifetime).
  exact sorry

/-- The `var` payloads of a simulated environment are frozen in `toBC(Γ)`, the base of
    the call framing. -/
theorem var_payload_frozen_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hi : Env.SimInvariant D Δ Γ [] Ω) :
    ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ.toBC := by
  intro q hq P name w hr
  -- TODO(exadt-w3): `var_payload_frozen_of_wf` gives `FrozenValue Γ` (frozen or hidden
  -- lifetimes, `Γ.hiddenAsFrozen`); the call framing needs the payload frozen in
  -- `toBC(Γ)`. By `hidden_wf`, named bindings mention no hidden lifetime, so the
  -- hidden alternative is excluded for the `var` payloads of named bindings; anonymous
  -- bindings need the same fact from the values they hold.
  exact sorry

theorem call_simulation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {n : Nat}
    {s : BC.Statement} {p : BC.Place} {f : String}
    {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand}
    (hs : s = .call p f αs τs ops)
    (hτsym : ∀ τ ∈ τs, τ.symbols = ∅)
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks) :
    StmtSim D Δ Γ n Ω s := by
  intro ν hinj hi Out hbc
  subst s
  have hv := var_payload_frozen_toBC hi
  obtain ⟨out, he, ho, -⟩ :=
    call_frozen_induction_step (Γ₀ := Γ.toBC) hD hbchk (n := n) (protectedSymbols := ∅)
      (fun m _ => callee_body_simulation hD hbchk m)
      hinj hτsym hi.core.wellFormedAndLive.tyVarsWf.toBC
      (fun _ h => h) (fun _ h => (Finset.mem_filter.mp h).1) hi hv hbc
  exact ⟨out, he, ho⟩

/-- **BC→LLBCα simulation of `Eval-CallPtr`.** -/
theorem callPtr_simulation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {n : Nat}
    {s : BC.Statement} {p : BC.Place} {op : BC.Operand} {αs : List Lifetime}
    {ops : List BC.Operand} (hs : s = .callPtr p op αs ops)
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks) :
    StmtSim D Δ Γ n Ω s := by
  intro ν hinj hi Out hbc
  subst s
  have hv := var_payload_frozen_toBC hi
  have hopid : operandWithSymbols ν = id := funext (operandWithSymbols_eq_self ν)
  simp only [statementWithSymbols, hopid, List.map_id] at hbc
  obtain ⟨out, he, ho, -, -⟩ :=
    callPtr_frozen_induction_step (Γ₀ := Γ.toBC) (call_frozen_induction_step hD hbchk)
      (n := n) (protectedSymbols := ∅)
      (fun m _ => callee_body_simulation hD hbchk m)
      hinj hi.core.wellFormedAndLive.tyVarsWf.toBC
      (fun _ h => h) (fun _ h => (Finset.mem_filter.mp h).1) hi hv hbc
  exact ⟨out, he, ho⟩

end BorrowCheck.LLBCA.Call
