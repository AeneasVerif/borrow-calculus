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
    exact BC.Value.AllFrozen.mono (Γ := Γ.toLftCtx) (Γ' := Γ.toBC) (fun _ h => h) (h.frozen hτ)
  intro name hname
  obtain ⟨τ, hτ, hfg⟩ := h.forget hname
  refine ⟨τ, hτ, ?_⟩
  -- `frozenOnly(toBC(Γ)) = frozenOnly(Γ)`: both have the frozen lifetimes as live and frozen
  -- sets, and an ordering between frozen (hence live, non-hidden) lifetimes holds in `toBC(Γ)`
  -- exactly when it holds in `Γ`
  have hnh : ∀ a, a ∈ Γ.frozen → a ∉ Γ.hidden := fun a ha hh => by
    have hm : a ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hh, ha⟩
    rw [Γ.hiddenFrozen] at hm
    exact Finset.notMem_empty a hm
  have heq : Γ.toBC.frozenOnly = Γ.toLftCtx.frozenOnly := by
    classical
    apply BC.LftCtx.ext
    · rfl
    · rfl
    · apply Finset.filter_congr
      intro c hc
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      exact ⟨fun hle => LftLe.of_toBC_not_hidden (hnh a ha) hle,
        fun hle => LftLe.toBC_of_not_hidden hle (Γ.frozenLive ha) (hnh a ha)
          (fun z hz => by cases hz; exact hnh b hb)⟩
  rw [heq]
  exact hfg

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
  intro ν hinj hi hsat Out hbc
  subst s
  have hv := var_payload_frozen_toBC hi
  obtain ⟨out, he, ho, -⟩ :=
    call_frozen_induction_step (Γ₀ := Γ.toBC) hD hbchk (n := n) (protectedSymbols := ∅)
      (fun m _ => callee_body_simulation hD hbchk m)
      hinj hτsym hi.core.wellFormedAndLive.tyVarsWf.toBC
      (fun _ h => h) (fun _ h => (Finset.mem_filter.mp h).1) hi
      (hsat (fun _ h => by cases h)) hv hbc
  exact ⟨out, he, ho⟩

/-- **BC→LLBCα simulation of `Eval-CallPtr`.** -/
theorem callPtr_simulation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {n : Nat}
    {s : BC.Statement} {p : BC.Place} {op : BC.Operand} {αs : List Lifetime}
    {ops : List BC.Operand} (hs : s = .callPtr p op αs ops)
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks) :
    StmtSim D Δ Γ n Ω s := by
  intro ν hinj hi hsat Out hbc
  subst s
  have hv := var_payload_frozen_toBC hi
  have hopid : operandWithSymbols ν = id := funext (operandWithSymbols_eq_self ν)
  simp only [statementWithSymbols, hopid, List.map_id] at hbc
  obtain ⟨out, he, ho, -, -⟩ :=
    callPtr_frozen_induction_step (Γ₀ := Γ.toBC) (call_frozen_induction_step hD hbchk)
      (n := n) (protectedSymbols := ∅)
      (fun m _ => callee_body_simulation hD hbchk m)
      hinj hi.core.wellFormedAndLive.tyVarsWf.toBC
      (fun _ h => h) (fun _ h => (Finset.mem_filter.mp h).1) hi
      (hsat (fun _ h => by cases h)) hv hbc
  exact ⟨out, he, ho⟩

end BorrowCheck.LLBCA.Call
