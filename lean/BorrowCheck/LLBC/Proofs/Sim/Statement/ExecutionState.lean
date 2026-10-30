module

public import BorrowCheck.LLBC.Proofs.Sim.Operand.Preservation
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Refinement
public import BorrowCheck.LLBC.Proofs.Sim.Operand.Operands
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Reorganization
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Subtyping.Basic
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Subtyping.LoanUniqueness
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Refinement
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.MetadataEnding
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.RuntimeMetadata
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.Cleanup
public import BorrowCheck.LLBC.Proofs.Sim.Weak.HiddenAdt
public import BorrowCheck.LLBC.Proofs.Sim.Weak.HiddenDistinctState
@[expose] public section

namespace BorrowCheck.LLBCA

/- `types_closed` also reads `Δ.TypesClosed` off an execution state in the context. -/
macro_rules
  | `(tactic| types_closed) =>
    `(tactic| exact (BorrowCheck.LLBCA.Env.WeakWellFormed.tyVarsWf
          (And.left (And.left (by assumption)))).typesClosed)

/-- Execution boundaries use the reviewed initial weak-and-closed invariant, and record that
    the hidden lifetimes of the ADT values of the environment are hidden in the context,
    `hidden_adt(Ω) ⊆ Γ.hidden`, and that the hidden lists of the ADT values are pairwise
    distinct (both Lean-only; the distinctness is that of `hidden_wf`). -/
abbrev ExecutionState (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) : Prop :=
  LLBC.SimInv D Δ Γ Ω ∧ Ω.hiddenAdt ⊆ Γ.hidden ∧ Ω.HiddenListsDistinct

theorem ExecutionState.of_simInv {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (h : LLBC.SimInv D Δ Γ Ω) (hh : Ω.hiddenAdt ⊆ Γ.hidden)
    (hd : Ω.HiddenListsDistinct) :
    ExecutionState D Δ Γ Ω := ⟨h, hh, hd⟩

theorem ExecutionState.refinement {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (h : ExecutionState D Δ Γ Ω) :
    RefinementSimulation.State D Δ Ω :=
  RefinementSimulation.State.of_simInv h.1

theorem ExecutionState.layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (h : ExecutionState D Δ Γ Ω) :
    OperandPreservation.EnvLayout D Δ Ω :=
  OperandPreservation.EnvLayout.of_simInv h.1

theorem ExecutionState.declsWf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (h : ExecutionState D Δ Γ Ω) : D.WellFormed :=
  h.1.1.declsWf

theorem RawRefine.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : RawRefine D Δ Γ Ω Ω')
    (hs : ExecutionState D Δ Γ Ω) : ExecutionState D Δ Γ Ω' :=
  ⟨h.simInv_preservation hs.1, h.hiddenAdt_subset.trans hs.2.1, hs.2.2.of_le h.hiddenAdtM_le⟩

theorem EvalOp.literal_refinement_state {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {op : BC.Operand} {lv : Literal}
    {q : Option (SymbolId × Bool)}
    (h : EvalOp D Δ Γ Ω op (.lit q lv) Ω') (hs : ExecutionState D Δ Γ Ω) :
    RefinementSimulation.State D Δ Ω' := by
  have hD := hs.1.1.declsWf
  cases h with
  | move hop hp hm hc hw hv' =>
      rename_i u p π τ'
      have ht' := hc.wf_fwd hs.1.1.declsWf (hs.1.1.read hp.read_at_output).toBCWF
      have hbot : BC.Compat D u.toBC (Value.bot none τ').toBC := by
        simp only [Value.toBC]
        exact hc.trans (BC.Compat.bot rfl (.refl rfl)).symm
      exact hs.refinement.write hp.read_at_output hw (.botNone ht')
        (by simp [Value.CyclicBaseShape]) hbot
  | copy hop hp hc hshc he =>
      subst Ω'
      exact hs.refinement
  | lit hop hv he | literalValue hop hv he =>
      subst Ω'
      exact hs.refinement
  | tuple hop hv => cases hv
  | cons hop hv => cases hv

theorem EvalOp.literal_execution_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env} {op : BC.Operand} {lv : Literal}
    {q : Option (SymbolId × Bool)}
    (h : EvalOp D Δ Γ Ω op (.lit q lv) Ω') (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.EvalOp D Ω_l (op.subst Δ.layoutSubst) (.lit lv.lit) Ω'_l ∧
      EnvToLLBC D Δ Ω' Ω'_l ∧ ExecutionState D Δ Γ Ω' := by
  have hhid := h.hiddenAdt_tail hs.2.1
  have hdist := hs.2.2.of_le h.hiddenAdtM_tail
  cases h with
  | move hop hp hm hc hw hv' =>
      rename_i u p π τ'
      subst hop
      have hsafe : ∀ {π_l w}, Ω.pathToLLBC π = some π_l → LLBC.EnvRead Ω_l π_l w →
          ToLLBC D Δ u w → LLBC.Moveable Ω_l w := by
        intro π_l w hπ hr hv
        have hv := hv.unghost
        rw [← hv', ToLLBC.cases_iff] at hv
        subst w
        exact .lit rfl
      obtain ⟨w, Ω'_l, he, hv, hEnv', hevol⟩ :=
        OperandSimulation.move_transfer_core hs.declsWf hEnv hp
          (OperandPreservation.EnvLayout.read hs.layout hp.read_at_output) hsafe hc hw
      have hv := hv.unghost
      rw [← hv', ToLLBC.cases_iff] at hv
      subst w
      have hmv := EnvWrite.weak_move hs.1 hp hc hw
      have hmv' : LLBC.SimInv D Δ Γ (Env.consAnon (Value.lit q lv) Ω') := by
        rw [hv']
        exact ⟨hmv.1.consAnon_unghost, hmv.2.consAnon_unghost⟩
      exact ⟨Ω'_l, he, hEnv', WeakOperands.tail_lit hmv', hhid, hdist⟩
  | copy hop hp hc hshc hΩ =>
      subst hop; subst hΩ
      obtain ⟨w, he, hv, hEnv'⟩ :=
        EvalOp.copy_toLLBC hs.1 hEnv (EvalOp.copy rfl hp hc hshc rfl)
      rw [ToLLBC.cases_iff] at hv
      subst w
      exact ⟨Ω_l, he, hEnv', hs⟩
  | lit hop hv hΩ | literalValue hop hv hΩ =>
      subst hop; subst hΩ
      cases hv
      exact ⟨Ω_l, .lit (by simp [BC.Operand.subst]) rfl rfl, hEnv, hs⟩
  | tuple hop hv => cases hv
  | cons hop hv => cases hv

theorem Reorg.executionState_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : Reorg D Δ Γ Ω Γ' Ω') (hs : ExecutionState D Δ Γ Ω) :
    ExecutionState D Δ Γ' Ω' := by
  have preserve : ∀ {s t : LftCtx × Env},
      Relation.ReflTransGen
        (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
      LLBC.SimInv D Δ s.1 s.2 → LLBC.SimInv D Δ t.1 t.2 := by
    intro s t he
    induction he with
    | refl => exact fun hstate => hstate
    | tail hprefix hlast ih =>
        exact fun hsource => ReorganizationSimulation.direct_weak_preservation hlast (ih hsource)
  exact ⟨preserve h hs.1, h.hiddenAdt_preservation hs.2.1, h.hiddenListsDistinct hs.2.2 hs.2.1⟩

theorem Reorg.execution_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (h : Reorg D Δ Γ Ω Γ' Ω') (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧
      ExecutionState D Δ Γ' Ω' := by
  obtain ⟨Ω'_l, hr, he, hm⟩ :=
    ReorganizationSimulation.reorg_steps_transfer h hs.refinement.memory hEnv hs.1
  exact ⟨Ω'_l, hr, he, h.executionState_preservation hs⟩

theorem EnvSubtype.loop_executionState_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : EnvSubtype D Δ (.ext Γ) Ω Ω') (hle : Γ.Le Γ')
    (hlive : Env.AllValidLifetimes Γ' Ω') (hs : ExecutionState D Δ Γ Ω) :
    ExecutionState D Δ Γ' Ω' := by
  have hboundary : Ω'.WeakWellFormed D Δ Γ' ∧ Env.AllValidLifetimes Γ' Ω' :=
    ⟨(h.weak_preservation hs.1.1).mono hle.1, hlive⟩
  refine ⟨⟨hboundary.1, h.closedCycles hs.1.2⟩, ?_, hs.2.2.of_le h.hiddenAdtM_le⟩
  rw [← hle.2]
  exact h.hiddenAdt_subset.trans hs.2.1

theorem EnvSubtype.loop_execution_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (h : EnvSubtype D Δ (.ext Γ) Ω Ω') (hle : Γ.Le Γ')
    (hlive : Env.AllValidLifetimes Γ' Ω') (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧
      ExecutionState D Δ Γ' Ω' := by
  obtain ⟨Ω'_l, hr, he, hm⟩ :=
    SubtypingSimulation.envSubtype_transfer hs.refinement.memory h hEnv hs.1.1.bindingsWf
  exact ⟨Ω'_l, hr, he, h.loop_executionState_preservation hle hlive hs⟩

theorem RawRefine.execution_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (h : RawRefine D Δ Γ Ω Ω') (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧
      ExecutionState D Δ Γ Ω' := by
  obtain ⟨Ω'_l, hr, he, hm⟩ := RefinementSimulation.refine_transfer h hs.1 hEnv
  exact ⟨Ω'_l, hr, he, h.weak_preservation hs⟩

end BorrowCheck.LLBCA

end
