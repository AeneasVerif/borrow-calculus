/-
  Shared obligations of the symbolic SWITCH simulations (main statement case and
  source/call case). See doc/Proofs/llbca.typ, Eval-Switch-Symbolic, and
  doc/BC/14-statements.typ, Eval-Switch-Symbolic.

  Both languages evaluate the selected branch `c` on `expand(s, c, Ω)`. The
  simulation composes guard agreement (`Env.WellFormed.guardsAgree_of_tag`):
  every conditional guarded by the switched symbol selects the observed value,
  with `Env.SimInvariant.expandFn` (ExpandInvariant.lean) and
  `Env.toBCWithSymbols_expand` (Proofs/Expand.lean).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Switch.ExpandInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceSwitch

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- A physical literal tagged by `s` fixes the branch selected by every
    conditional guarded by `s` (`symbolicConditionalAgreement`). -/
theorem Env.WellFormed.guardsAgree_of_tag {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {allowDead : Bool} (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {ρ : Path} {s : SymbolId} {vis transparent c : Bool}
    (hr : EnvRead Ω ρ (.lit (some (s, vis)) ⟨transparent, .bool c⟩)) :
    Ω.GuardsAgree s c := by
  intro π b w τ_i_0 τ hite
  have h := hwf.symbolicConditionalAgreement hr hite
  simp only [BC.Literal.Val.bool.injEq] at h
  exact h.symm

/-- The state in which the selected branch of a symbolic SWITCH runs: the full
    invariant and the exact BC image of the simplified state. -/
theorem symbolic_switch_branch_state {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {ν : SymbolId → SymbolId} {p : BC.Place}
    {s : SymbolId} {vis transparent c : Bool} {π_v : Path}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hplace : Place Γ Ω p .immut (.lit (some (s, vis)) ⟨transparent, .bool c⟩) π_v) :
    Env.SimInvariant D Δ Γ [] (Ω.expandFn s c) ∧
      (Ω.expandFn s c).toBCWithSymbols ν = (Ω.toBCWithSymbols ν).expandFn (ν s) c ∧
      Ω.GuardsAgree s c ∧
      ∀ Γ₀ : LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.FrozenValue Γ₀) →
        ∀ q ∈ (Ω.expandFn s c).bindings, ∀ {P name w},
          Read q.2 P (.var name w) → w.FrozenValue Γ₀ := by
  have hwf : Env.WellFormed D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive.toWellFormed
  obtain ⟨ρ, hρ⟩ := hplace.envRead
  have hguards : Ω.GuardsAgree s c := hwf.guardsAgree_of_tag hρ
  refine ⟨hinv.expandFn hguards, Env.toBCWithSymbols_expand hinj hguards, hguards, ?_⟩
  intro Γ₀ hv q hq P name w hr
  rw [Env.expand_bindings] at hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  obtain ⟨P', w₀, hr₀, rfl⟩ := Read.var_of_expand hr
  have h := hv q₀ hq₀ hr₀
  exact Value.FrozenValue.of_frozenIn ((Value.hiddenLists_expandFn _ _ w₀).trans h.2.2.1)
    (Value.FrozenIn.expandFn _ _ w₀ h.2.2.2)

end BorrowCheck.LLBCA

end
