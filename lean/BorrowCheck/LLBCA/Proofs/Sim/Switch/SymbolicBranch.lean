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
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersUnexposedExpand248

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- A physical literal tagged by `s` fixes the branch selected by every
    conditional guarded by `s` (`symbolicConditionalAgreement`). -/
theorem Env.WellFormed.guardsAgree_of_tag {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {allowDead : Bool} (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {ρ : Path} {s : SymbolicId} {vis transparent c : Bool}
    (hr : EnvRead Ω ρ (.lit (some (s, vis)) ⟨transparent, .bool c⟩)) :
    Ω.GuardsAgree s c := by
  intro π b w τ_i_0 τ hite
  have h := hwf.symbolicConditionalAgreement hr hite
  simp only [BC.Literal.Val.bool.injEq] at h
  exact h.symm

/-- The state in which the selected branch of a symbolic SWITCH runs: the full
    invariant and the exact BC image of the simplified state. -/
theorem symbolic_switch_branch_state {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {ν : SymbolicId → SymbolicId} {p : BC.Place}
    {s : SymbolicId} {vis transparent c : Bool} {π_v : Path}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hplace : Place Γ Ω p .immut (.lit (some (s, vis)) ⟨transparent, .bool c⟩) π_v) :
    Env.SimInvariant D Δ Γ [] (Ω.expandFn s c) ∧
      (Ω.expandFn s c).toBCWithSymbolicIds ν = (Ω.toBCWithSymbolicIds ν).expandFn (ν s) c ∧
      Ω.GuardsAgree s c ∧
      ∀ Γ₀ : LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ (Ω.expandFn s c).bindings, ∀ {P name w},
          Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  have hwf : Env.WellFormed D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive.toWellFormed
  obtain ⟨ρ, hρ⟩ := hplace.envRead
  have hguards : Ω.GuardsAgree s c := hwf.guardsAgree_of_tag hρ
  /- round m248B: `outer_unexposed` across the expansion -/
  have hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] (Ω.expandFn s c)) := by
    simpa only [Env.consAnonList_nil] using
      Env.MembersUnexposed_m210C.expandFn_m248B s c hwf.declsWf hguards
        (by simpa only [Env.consAnonList_nil] using hinv.outerUnexposed)
  refine ⟨hinv.expandFn hguards hou, Env.toBCWithSymbolicIds_expand hinj hguards, hguards, ?_⟩
  intro Γ₀ hv
  exact Env.varPayloads_expand hv

end BorrowCheck.LLBCA

end
