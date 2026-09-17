module

public import BorrowCheck.LLBC.Proofs.Sim.OperandPreservation
public import BorrowCheck.LLBC.Proofs.Sim.Refinement
public import BorrowCheck.LLBC.Proofs.Sim.Operands
public import BorrowCheck.LLBC.Proofs.Sim.Reorganization

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Execution boundaries use exactly the reviewed initial weak-and-closed invariant. -/
abbrev ExecutionState (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) : Prop := LLBC.SimInv D Δ Γ Ω

theorem ExecutionState.of_simInv {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (h : LLBC.SimInv D Δ Γ Ω) :
    ExecutionState D Δ Γ Ω := h

theorem ExecutionState.refinement {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (h : ExecutionState D Δ Γ Ω) :
    RefinementSimulation.State D Δ Ω :=
  RefinementSimulation.State.of_simInv h

theorem ExecutionState.layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (h : ExecutionState D Δ Γ Ω) :
    OperandPreservation.EnvLayout D Δ Ω :=
  OperandPreservation.EnvLayout.of_simInv h

theorem ExecutionState.declsWf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (h : ExecutionState D Δ Γ Ω) : D.WellFormed :=
  h.1.declsWf

theorem RawRefine.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : RawRefine D Δ Γ Ω Ω')
    (hs : ExecutionState D Δ Γ Ω) : ExecutionState D Δ Γ Ω' := by
  /- Certified weak-output failure: physical RawRefine may remove an SL at none
     while retaining its SB, destroying the weak SB-to-SL link.
     WeakSharedLoan.refine_failure in the current report supplies the exact
     weak+closed input, actual refinement and positive related target result.
     This refutes only the auxiliary output state, not refinement simulation. -/
  sorry

theorem EvalOp.literal_refinement_state {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {op : BC.Operand} {lv : Literal}
    (h : EvalOp D Δ Γ Ω op (.lit lv) Ω') (hs : ExecutionState D Δ Γ Ω) :
    RefinementSimulation.State D Δ Ω' := by
  cases h with
  | move hop hp hm hto hc hw =>
      rename_i p π τ τ'
      rw [← hto.toBC_eq] at hc
      simp only [Value.toBC] at hc
      have ht : lv.toType.WellFormed D Δ.toBC := by
        cases lv with
        | bool b => simp [BC.Literal.Val.toType]
        | u32 n => simp [BC.Literal.Val.toType]
        | i32 n => simp [BC.Literal.Val.toType]
      have ht' := (BC.Compat.wellFormed_iff hs.declsWf hc).mp ht
      have hbot : BC.Compat D (Value.lit lv).toBC (Value.bot none τ').toBC := by
        simp only [Value.toBC]
        exact hc.trans (BC.Compat.bot rfl (.refl rfl)).symm
      exact hs.refinement.write hp.read_at_output hw (.botNone ht')
        (by simp [Value.CyclicBaseShape]) hbot
  | copy hop hp hc he =>
      subst Ω'
      exact hs.refinement
  | lit hop hv he =>
      subst Ω'
      exact hs.refinement
  | tuple hop hv => cases hv
  | cons hop hv => cases hv

theorem EvalOp.literal_execution_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env} {op : BC.Operand} {lv : Literal}
    (h : EvalOp D Δ Γ Ω op (.lit lv) Ω') (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.EvalOp D Ω_l (op.subst Δ.layoutSubst) (.lit lv) Ω'_l ∧
      EnvToLLBC D Δ Ω' Ω'_l ∧ ExecutionState D Δ Γ Ω' := by
  cases h with
  | move hop hp hm ht hc hw =>
      rename_i p π τ τ'
      subst hop
      rw [← ht.toBC_eq] at hc
      have hsafe : ∀ {π_l w}, Ω.pathToLLBC π = some π_l → LLBC.EnvRead Ω_l π_l w →
          ToLLBC D Δ (.lit lv) w → LLBC.Moveable Ω_l w := by
        intro π_l w hπ hr hv
        rw [ToLLBC.cases_iff] at hv
        subst w
        exact .lit rfl
      obtain ⟨w, Ω'_l, he, hv, hEnv', hevol⟩ :=
        OperandSimulation.move_transfer_core hs.declsWf hEnv hp
          (OperandPreservation.EnvLayout.read hs.layout hp.read_at_output) hsafe hc hw
      rw [ToLLBC.cases_iff] at hv
      subst w
      exact ⟨Ω'_l, he, hEnv', WeakOperands.tail_lit (EnvWrite.weak_move hs hp hc hw)⟩
  | copy hop hp hc hΩ =>
      subst hop; subst hΩ
      obtain ⟨w, he, hv, hEnv'⟩ :=
        EvalOp.copy_toLLBC hs hEnv (EvalOp.copy rfl hp hc rfl)
      rw [ToLLBC.cases_iff] at hv
      subst w
      exact ⟨Ω_l, he, hEnv', hs⟩
  | lit hop hv hΩ =>
      subst hop; subst hΩ
      cases hv
      exact ⟨Ω_l, .lit (by simp [BC.Operand.subst]) rfl rfl, hEnv, hs⟩
  | tuple hop hv => cases hv
  | cons hop hv => cases hv

theorem Reorg.executionState_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Reorg D Δ Γ Ω Γ' Ω') (hs : ExecutionState D Δ Γ Ω) :
    ExecutionState D Δ Γ' Ω' := by
  /- Certified weak-output failure: Reorg-Subtype can remove an SL at none
     while keeping a live-initial SB. Output lifetimes remain valid, but the
     weak SB-to-SL link fails. WeakSharedLoan.reorg_failure in the current
     report includes positive target execution and related output. -/
  sorry

theorem Reorg.execution_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (h : Reorg D Δ Γ Ω Γ' Ω') (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧
      ExecutionState D Δ Γ' Ω' := by
  obtain ⟨Ω'_l, hr, he, hm⟩ :=
    ReorganizationSimulation.reorg_steps_transfer h hs.refinement.memory hEnv
  exact ⟨Ω'_l, hr, he, h.executionState_preservation hs⟩

theorem EnvSubtype.loop_executionState_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : EnvSubtype D Δ Γ Ω Ω') (hle : Γ.Le Γ')
    (hlive : Env.AllValidLifetimes Γ' Ω') (hs : ExecutionState D Δ Γ Ω) :
    ExecutionState D Δ Γ' Ω' := by
  /- The current report's WeakSharedLoan.source_subtype has reflexive context
     inclusion and valid output lifetimes, but output_not_weak refutes its
     SB-to-SL output link. This is only an auxiliary state failure. -/
  sorry

theorem EnvSubtype.loop_execution_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (h : EnvSubtype D Δ Γ Ω Ω') (hle : Γ.Le Γ')
    (hlive : Env.AllValidLifetimes Γ' Ω') (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧
      ExecutionState D Δ Γ' Ω' := by
  obtain ⟨Ω'_l, hr, he, hm⟩ :=
    SubtypingSimulation.envSubtype_transfer hs.refinement.memory h hEnv
  exact ⟨Ω'_l, hr, he, h.loop_executionState_preservation hle hlive hs⟩

theorem RawRefine.execution_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (h : RawRefine D Δ Γ Ω Ω') (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧
      ExecutionState D Δ Γ Ω' := by
  obtain ⟨Ω'_l, hr, he, hm⟩ := RefinementSimulation.refine_transfer h hs.refinement hEnv
  exact ⟨Ω'_l, hr, he, h.weak_preservation hs⟩

end BorrowCheck.LLBCA

end
