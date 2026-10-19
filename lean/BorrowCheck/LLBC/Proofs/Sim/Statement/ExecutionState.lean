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
@[expose] public section

namespace BorrowCheck.LLBCA

/-- Execution boundaries use exactly the reviewed initial weak-and-closed invariant. -/
abbrev ExecutionState (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx)
    (Ω : Env) : Prop := LLBC.SimInv D Δ Γ Ω

theorem ExecutionState.of_simInv {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ω : Env} (h : LLBC.SimInv D Δ Γ Ω) :
    ExecutionState D Δ Γ Ω := h

theorem ExecutionState.refinement {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ω : Env} (h : ExecutionState D Δ Γ Ω) :
    RefinementSimulation.State D Δ Ω :=
  RefinementSimulation.State.of_simInv h

theorem ExecutionState.layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ω : Env} (h : ExecutionState D Δ Γ Ω) :
    OperandPreservation.EnvLayout D Δ Ω :=
  OperandPreservation.EnvLayout.of_simInv h

theorem ExecutionState.declsWf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ω : Env} (h : ExecutionState D Δ Γ Ω) : D.WellFormed :=
  h.1.declsWf

theorem RawRefine.weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ω Ω' : Env} (h : RawRefine D Δ Γ Ω Ω')
    (hs : ExecutionState D Δ Γ Ω) : ExecutionState D Δ Γ Ω' :=
  h.simInv_preservation hs

theorem EvalOp.literal_refinement_state {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ω Ω' : Env} {op : BC.Operand} {lv : Literal}
    {q : Option (SymbolId × Bool)}
    (h : EvalOp D Δ Γ Ω op (.lit q lv) Ω') (hs : ExecutionState D Δ Γ Ω) :
    RefinementSimulation.State D Δ Ω' := by
  cases h with
  | move hop hp hm hc hw =>
      rename_i p π τ'
      have ht : (Value.lit q lv).toBC.WellFormed D Δ.toBC :=
        (hs.1.read hp.read_at_output).toBCWF
      have ht' := hc.wf_fwd hs.declsWf ht
      have hbot : BC.Compat D (Value.lit q lv).toBC (Value.bot none τ').toBC := by
        simp only [Value.toBC]
        exact hc.trans (BC.Compat.bot rfl (.refl rfl)).symm
      exact hs.refinement.write hp.read_at_output hw (.botNone ht')
        (by simp [Value.CyclicBaseShape]) hbot
  | copy hop hp hc he =>
      subst Ω'
      exact hs.refinement
  | lit hop hv he | literalValue hop hv he =>
      subst Ω'
      exact hs.refinement
  | tuple hop hv => cases hv
  | cons hop hv => cases hv

theorem EvalOp.literal_execution_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env} {op : BC.Operand} {lv : Literal}
    {q : Option (SymbolId × Bool)}
    (h : EvalOp D Δ Γ Ω op (.lit q lv) Ω') (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.EvalOp D Ω_l (op.subst Δ.layoutSubst) (.lit lv.lit) Ω'_l ∧
      EnvToLLBC D Δ Ω' Ω'_l ∧ ExecutionState D Δ Γ Ω' := by
  cases h with
  | move hop hp hm hc hw =>
      rename_i p π τ'
      subst hop
      have hsafe : ∀ {π_l w}, Ω.pathToLLBC π = some π_l → LLBC.EnvRead Ω_l π_l w →
          ToLLBC D Δ (.lit q lv) w → LLBC.Moveable Ω_l w := by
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
  | lit hop hv hΩ | literalValue hop hv hΩ =>
      subst hop; subst hΩ
      cases hv
      exact ⟨Ω_l, .lit (by simp [BC.Operand.subst]) rfl rfl, hEnv, hs⟩
  | tuple hop hv => cases hv
  | cons hop hv => cases hv

theorem Reorg.executionState_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LLBCA.LftCtx} {Ω Ω' : Env}
    (h : Reorg D Δ Γ Ω Γ' Ω') (hs : ExecutionState D Δ Γ Ω) :
    ExecutionState D Δ Γ' Ω' := by
  have preserve : ∀ {s t : LLBCA.LftCtx × Env},
      Relation.ReflTransGen
        (fun s t : LLBCA.LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
      ExecutionState D Δ s.1 s.2 → ExecutionState D Δ t.1 t.2 := by
    intro s t he
    induction he with
    | refl => exact fun hstate => hstate
    | tail hprefix hlast ih =>
        intro hsource
        rename_i b c
        rcases b with ⟨Γ₁, Ω₁⟩
        rcases c with ⟨Γ₂, Ω₂⟩
        dsimp at hlast ih ⊢
        have hstate := ih hsource
        cases hlast with
        | freshSymbolic hf hp hhidden hw hΓ =>
            subst hΓ
            have hweak := ReorganizationSimulation.symbolic_write_weak_preservation
              hstate.1 hp.read_at_output hw
            have hsafe := hp.cycleSafe hstate.2
              ⟨(by intro h; cases h), (by intro α h; cases h)⟩
            exact ⟨hweak, hstate.2.envWrite hw .lit hsafe.1⟩
        | addIfThenElseTrue hf hp hc hl ht hw hΓ
        | addIfThenElseFalse hf hp hc hl ht hw hΓ =>
            subst hΓ
            have hsafe := hp.cycleSafe hstate.2
              ⟨(by intro h; cases h), (by intro α h; cases h)⟩
            exact ⟨ReorganizationSimulation.conditional_write_weak_preservation
              hstate.1 hp.read_at_output hw ht hc,
              hstate.2.envWrite hw hsafe.2.ifThenElse hsafe.1⟩
        | subtype hΓ hsub hvalid =>
            subst hΓ
            exact ⟨hsub.weak_preservation hstate.1, hsub.closedCycles hstate.2⟩
        | equiv hle hge hΩ =>
            subst hΩ
            exact ⟨hstate.1.mono hle.1, hstate.2⟩
        | freshLifetime hfresh hΓ hΩ =>
            subst hΓ; subst hΩ
            exact ⟨hstate.1.recontextualize (hstate.1.tyVarsWf.addLive hfresh), hstate.2⟩
        | freshGhost hfresh hΓ hΩ =>
            subst hΓ; subst hΩ
            exact ⟨hstate.1.recontextualize (hstate.1.tyVarsWf.addLive hfresh), hstate.2⟩
        | addConstraint hα hβ hΓ hΩ =>
            rename_i α β
            subst hΓ; subst hΩ
            have hctx := BC.Ctx.Le.addConstraint ⟨α, β⟩ hα hβ
            have hle : Γ₁.toLftCtx.Le (Γ₁.addConstraint ⟨α, β⟩ hα hβ).toLftCtx :=
              ⟨fun _ h => h, fun _ h => h, fun _ _ h => hctx.lftLe h⟩
            exact ⟨hstate.1.mono hle, hstate.2⟩
        | collapseLifetimes hmap heq hnot hfixed hΓ hΩ =>
            rename_i σ α β
            subst hΓ; subst hΩ
            have hfixes : ∀ γ ∈ Γ₁.frozen, σ γ = γ := by
              intro γ hγ
              exact hfixed γ (fun he => hnot (he ▸ hγ))
            exact ⟨hstate.1.renameLifetimes σ
              (LftSubstCompat.of_collapse hmap heq hfixed) hfixes hstate.2,
              Env.ClosedCycles.renameLifetimes σ hstate.2⟩
        | substLifetimes hinj hfixes hΓ hΩ =>
            rename_i σ
            subst hΓ; subst hΩ
            exact ⟨hstate.1.renameLifetimes σ
              (LftSubstCompat.of_injective hinj) hfixes hstate.2,
              Env.ClosedCycles.renameLifetimes σ hstate.2⟩
        | endLifetimes hgroup hendable hΓ hcleanup hno hclosed hmetadata =>
            rename_i Alpha Ωe
            subst hΓ
            have hstart := hstate.1.killSet hgroup
            refine ⟨hmetadata.weak_preservation ?_ hno hclosed, hmetadata.closedCycles hclosed⟩
            exact hcleanup.weak_preservation hstart
        | enlargeCyclicSets he hΓ =>
            subst hΓ
            exact Env.ClosedCycles.enlargeCyclicSets he hstate
  exact preserve h hs

theorem Reorg.execution_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LLBCA.LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (h : Reorg D Δ Γ Ω Γ' Ω') (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧
      ExecutionState D Δ Γ' Ω' := by
  obtain ⟨Ω'_l, hr, he, hm⟩ :=
    ReorganizationSimulation.reorg_steps_transfer h hs.refinement.memory hEnv hs
  exact ⟨Ω'_l, hr, he, h.executionState_preservation hs⟩

theorem EnvSubtype.loop_executionState_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LLBCA.LftCtx} {Ω Ω' : Env}
    (h : EnvSubtype D Δ Γ Ω Ω') (hle : Γ.toLftCtx.Le Γ'.toLftCtx)
    (hlive : Env.AllValidLifetimes Γ' Ω') (hs : ExecutionState D Δ Γ Ω) :
    ExecutionState D Δ Γ' Ω' := by
  have hboundary : Ω'.WeakWellFormed D Δ Γ' ∧ Env.AllValidLifetimes Γ' Ω' :=
    ⟨(h.weak_preservation hs.1).mono hle, hlive⟩
  exact ⟨hboundary.1, h.closedCycles hs.2⟩

theorem EnvSubtype.loop_execution_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LLBCA.LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (h : EnvSubtype D Δ Γ Ω Ω') (hle : Γ.toLftCtx.Le Γ'.toLftCtx)
    (hlive : Env.AllValidLifetimes Γ' Ω') (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧
      ExecutionState D Δ Γ' Ω' := by
  obtain ⟨Ω'_l, hr, he, hm⟩ :=
    SubtypingSimulation.envSubtype_transfer hs.refinement.memory h hEnv hs.1.bindingsWf
  exact ⟨Ω'_l, hr, he, h.loop_executionState_preservation hle hlive hs⟩

theorem RawRefine.execution_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (h : RawRefine D Δ Γ Ω Ω') (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧
      ExecutionState D Δ Γ Ω' := by
  obtain ⟨Ω'_l, hr, he, hm⟩ := RefinementSimulation.refine_transfer h hs hEnv
  exact ⟨Ω'_l, hr, he, h.weak_preservation hs⟩

end BorrowCheck.LLBCA

end
