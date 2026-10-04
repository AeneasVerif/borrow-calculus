/-
  Shared obligations of the symbolic SWITCH simulations (main statement case and
  source/call case). See doc/Proofs/llbca.typ, Eval-Switch-Symbolic, and
  doc/BC/13-statements.typ, Eval-Switch-Symbolic.

  Both languages evaluate the selected branch `c` on
  `simp_ifs(s, c, expand(s, c, Ω))`. The simulation composes:
  * tag agreement (`Env.WellFormed.tagsAgree_of_tag`): every visible literal
    annotated with the switched symbol holds the observed value, so the BC
    image of the expansion is the expanded BC image
    (`Env.toBCWithSymbols_expand`, Proofs/Expand.lean);
  * `Env.SimInvariant.expand` (ExpandWellFormed.lean): expansion preserves the
    full invariant (its typing obligations are blocked, see there);
  * `Env.SimInvariant.simpIfs` (SimpIfsInvariant.lean) and
    `Env.toBCWithSymbols_simpIfs` (Proofs/SimpIfs.lean) for the simplification
    of the conditionals guarded by the symbol.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Switch.ExpandWellFormed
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
  intro π b w τ hite
  have h := hwf.symbolicConditionalAgreement hr hite
  simp only [BC.Literal.Val.bool.injEq] at h
  exact h.symm

/-- A physical literal tagged by `s` fixes the value of every literal tagged by
    `s` (`symbolicAgreement`). -/
theorem Env.WellFormed.tagsAgree_of_tag {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {allowDead : Bool} (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {ρ : Path} {s : SymbolId} {vis transparent c : Bool}
    (hr : EnvRead Ω ρ (.lit (some (s, vis)) ⟨transparent, .bool c⟩)) :
    Ω.TagsAgree s c :=
  fun hl => hwf.symbolicAgreement hl hr

/-- The state in which the selected branch of a symbolic SWITCH runs: the full
    invariant and the exact BC image of the expanded and simplified state. -/
theorem symbolic_switch_branch_state {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {ν : SymbolId → SymbolId} {p : BC.Place}
    {s : SymbolId} {vis transparent c : Bool} {π_v : Path}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hplace : Place Γ Ω p .immut (.lit (some (s, vis)) ⟨transparent, .bool c⟩) π_v) :
    Env.SimInvariant D Δ Γ [] ((Ω.expand s c).simpIfs s c) ∧
      ((Ω.expand s c).simpIfs s c).toBCWithSymbols ν =
        ((Ω.toBCWithSymbols ν).expand (ν s) c).simpIfs (ν s) c ∧
      Ω.TagsAgree s c ∧ (Ω.expand s c).GuardsAgree s c ∧
      ∀ Γ₀ : LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ ((Ω.expand s c).simpIfs s c).bindings, ∀ {P name w},
          Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  have hwf : Env.WellFormed D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive.toWellFormed
  obtain ⟨ρ, hρ⟩ := hplace.envRead
  have htags : Ω.TagsAgree s c := hwf.tagsAgree_of_tag hρ
  have hguards : (Ω.expand s c).GuardsAgree s c :=
    Env.GuardsAgree.expand (hwf.guardsAgree_of_tag hρ) s c
  refine ⟨(hinv.expand htags).simpIfs hguards, ?_, htags, hguards, ?_⟩
  · rw [Env.toBCWithSymbols_simpIfs hinj hguards, Env.toBCWithSymbols_expand hinj htags]
  · intro Γ₀ hv
    exact Env.varPayloads_simpIfs (Env.varPayloads_expand hv)

end BorrowCheck.LLBCA

end
