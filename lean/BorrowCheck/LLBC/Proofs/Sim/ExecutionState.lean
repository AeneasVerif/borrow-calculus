module

public import BorrowCheck.LLBC.Proofs.Sim.OperandPreservation
public import BorrowCheck.LLBC.Proofs.Sim.Refinement
public import BorrowCheck.LLBC.Proofs.Sim.Operands
public import BorrowCheck.LLBC.Proofs.Sim.Reorganization

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Derived proof interfaces, initialized from the fixed initial SimInv. -/
structure ExecutionState (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) : Prop where
  operands : OperandPreservation.Context D Δ Γ Ω
  refinement : RefinementSimulation.State D Δ Ω

theorem ExecutionState.of_simInv {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (h : LLBC.SimInv D Δ Γ Ω) :
    ExecutionState D Δ Γ Ω :=
  ⟨OperandPreservation.Context.of_simInv h, RefinementSimulation.State.of_simInv h⟩

theorem RawRefine.runtime_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : RawRefine D Δ Γ Ω Ω')
    (hs : ExecutionState D Δ Γ Ω) : OperandSafety.Facts D Δ Γ Ω' := by
  /- Confirmed false: Refine-Cyclic may replace a CML base by a compatible
     forgettable type without changing its non-moveable CMB payload.
     See reports/report-988a830e-6a60-4a5c-87c9-112b65765172-full-simulation-wf-calls.md,
     RawPartner.obstruction. The proved memory/layout transfer does not supply
     this subsequent runtime-safety obligation. -/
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
      have ht' := (BC.Compat.wellFormed_iff hs.operands.declsWf hc).mp ht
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
  obtain ⟨w, Ω'_l, he, hv, hEnv', hevol⟩ :=
    OperandSimulation.evalOp_transfer h hs.operands hEnv
  rw [ToLLBC.cases_iff] at hv
  subst w
  exact ⟨Ω'_l, he, hEnv',
    ⟨(OperandPreservation.evalOp_preserves h hs.operands).tail_lit,
      h.literal_refinement_state hs⟩⟩

theorem Reorg.context_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Reorg D Δ Γ Ω Γ' Ω') (hs : ExecutionState D Δ Γ Ω) :
    OperandPreservation.Context D Δ Γ' Ω' ∧
      ∀ {π v}, EnvRead Ω' π v → v.CyclicBaseShape := by
  /- Certified false at this weak domain: actual Subtype-Bot can retain a CML
     whose latest type is forgettable but whose base is not, breaking MutableEnv.
     See ReviewA8A9.a3_failure in the prove-provable-sorries report. -/
  sorry

theorem Reorg.execution_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (h : Reorg D Δ Γ Ω Γ' Ω') (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧
      ExecutionState D Δ Γ' Ω' := by
  obtain ⟨Ω'_l, hr, he, hm⟩ :=
    ReorganizationSimulation.reorg_steps_transfer h hs.refinement.memory hEnv
  obtain ⟨hc, hp⟩ := h.context_preservation hs
  exact ⟨Ω'_l, hr, he, ⟨hc, ⟨hm, hp⟩⟩⟩

theorem EnvSubtype.loop_context_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : EnvSubtype D Δ Γ Ω Ω') (hle : Γ.Le Γ')
    (hlive : Env.AllValidLifetimes Γ' Ω') (hs : ExecutionState D Δ Γ Ω) :
    OperandPreservation.Context D Δ Γ' Ω' ∧
      ∀ {π v}, EnvRead Ω' π v → v.CyclicBaseShape := by
  /- Certified false even with reflexive context inclusion and all lifetimes
     valid: Subtype-Bot can break MutableEnv at this weak domain.
     See ReviewA8A9.a4_failure in the prove-provable-sorries report. -/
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
  obtain ⟨hc, hp⟩ := h.loop_context_preservation hle hlive hs
  exact ⟨Ω'_l, hr, he, ⟨hc, ⟨hm, hp⟩⟩⟩

theorem RawRefine.layout_mutable_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : RawRefine D Δ Γ Ω Ω')
    (hs : ExecutionState D Δ Γ Ω) :
    OperandPreservation.EnvLayout D Δ Ω' ∧ OperandSafety.MutableEnv D Δ Γ Ω' := by
  obtain ⟨Ω_l, hEnv⟩ := EnvToLLBC.exists D Δ Ω
  obtain ⟨Ω'_l, hr, hEnv', hm⟩ :=
    RefinementSimulation.refine_transfer h hs.refinement hEnv
  constructor
  · intro π v hv
    exact (hm.memory.atRead hv).layout
  · /- Certified false for retained bottoms: raw refinement can change a CML
       base from u32 to a compatible live-loan type, destroying MoveShape.
       See A5Probe in the prove-provable-sorries report. EnvLayout remains proved. -/
    sorry

theorem RawRefine.execution_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (h : RawRefine D Δ Γ Ω Ω') (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧
      ExecutionState D Δ Γ Ω' := by
  obtain ⟨Ω'_l, hr, he, hm⟩ := RefinementSimulation.refine_transfer h hs.refinement hEnv
  obtain ⟨hl, hmut⟩ := h.layout_mutable_preservation hs
  exact ⟨Ω'_l, hr, he,
    ⟨⟨hs.operands.declsWf, hl, h.runtime_preservation hs, hmut⟩, hm⟩⟩

end BorrowCheck.LLBCA

end
