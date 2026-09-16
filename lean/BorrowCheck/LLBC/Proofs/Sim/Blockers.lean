module

public import BorrowCheck.LLBC.Proofs.Sim.CaseContracts
public import BorrowCheck.LLBC.Proofs.Sim.Rvalue
public import BorrowCheck.LLBC.Proofs.Sim.ExecutionPreservation

@[expose] public section

namespace BorrowCheck.LLBCA

theorem EvalRv.held_executionState {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value}
    (h : EvalRv D Δ Γ Ω rv v Ω') (hs : ExecutionState D Δ Γ Ω) :
    ExecutionState D Δ Γ (Env.consAnon v Ω') := by
  /- Certified false: borrowing through a CML can put an ordinary ML into its
     CMB payload, violating the old base-forgettable MoveShape guard even with
     the new MB held. See A5Probe.a7_failure in the prove-provable-sorries report. -/
  sorry

theorem Forgettable.held_destination_moveable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Ω_l : LLBC.Env} {p : BC.Place} {π : Path}
    {π_l : LLBC.Path} {v_rv v_dest : Value} {w_rv w_dest : LLBC.Value}
    (hs : ExecutionState D Δ Γ (Env.consAnon v_rv Ω))
    (hEnv : EnvToLLBC D Δ Ω Ω_l) (hRv : ToLLBC D Δ v_rv w_rv)
    (hp : Place Γ Ω p .mut v_dest π) (hp_l : LLBC.Place Ω_l p .mut w_dest π_l)
    (hv : ToLLBC D Δ v_dest w_dest) (hf : Forgettable D Δ Γ ∅ false v_dest) :
    LLBC.Moveable (LLBC.Env.consAnon w_rv Ω_l) w_dest := by
  /- Certified false at this helper domain: CML base ML a u32 with latest u32
     passes ExecutionState without a CMB; a held literal adds no partner.
     Standard-only ReviewA8A9 evidence is reproduced in the
     prove-provable-sorries report. This is not an initial-SimInv counterexample. -/
  sorry

theorem Forgettable.box_payload_moveable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Ω_l : LLBC.Env} {p : BC.Place} {π : Path}
    {v : Value} {w : LLBC.Value} (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) (hp : Place Γ Ω p .mut (.box v) π)
    (hv : ToLLBC D Δ v w) (hf : Forgettable D Δ Γ ∅ false v) :
    LLBC.Moveable Ω_l w := by
  /- Certified false at this helper domain: a boxed CML with base ML a u32,
     latest u32 and no CMB satisfies ExecutionState and Forgettable, but not
     target Moveable. See ReviewA8A9 in the prove-provable-sorries report. -/
  sorry

theorem ExecutionState.store {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {π : Path} {v old : Value}
    (hs : ExecutionState D Δ Γ (Env.consAnon v Ω)) (hp : Place Γ Ω p .mut old π)
    (hf : Forgettable D Δ Γ ∅ false old) (hc : Compat D v old)
    (hw : EnvWrite Ω π v Ω') : ExecutionState D Δ Γ (Ω'.pushAnon old) := by
  /- Certified false: a held live shared loan can replace a literal CMB payload
     and violate the old CML's MoveShape guard. The frozen interface does not
     require an EvalRv producing that RHS. See A5Probe.a10_failure in the report. -/
  sorry

theorem ExecutionState.free {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {π : Path} {v : Value} {τ τ_b : BC.Value}
    (hs : ExecutionState D Δ Γ Ω) (hp : Place Γ Ω p .mut (.box v) π)
    (ht : ToBC v τ) (hf : Forgettable D Δ Γ ∅ false v)
    (hc : BC.Compat D τ_b (.box τ)) (hw : EnvWrite Ω π (.bot none τ_b) Ω') :
    ExecutionState D Δ Γ (Ω'.pushAnon v) := by
  have he : EvalStmt D Δ Γ Ω 0 (.free p) (.state .unit Γ (Ω'.pushAnon v)) :=
    .free rfl hp ht hf hc hw rfl rfl
  exact he.free_executionState hs

theorem Compat.toLLBC_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v v' : Value} {w w' : LLBC.Value} (hD : D.WellFormed)
    (ht : OperandPreservation.LayoutTree D Δ v)
    (ht' : OperandPreservation.LayoutTree D Δ v')
    (hc : Compat D v v') (hv : ToLLBC D Δ v w) (hv' : ToLLBC D Δ v' w') :
    LLBC.ValuesCompatible D w w' := by
  obtain ⟨τ, τ', hτ, hτ', hcompat⟩ := hc
  rw [← hτ'.toBC_eq] at hcompat
  obtain ⟨μ, hμ, hcμ⟩ := OperandSimulation.field_compatible hD ht ⟨τ, hτ, hcompat⟩ hv
  obtain ⟨ν, hν, hcν⟩ := OperandPreservation.LayoutTree.compatible ht' hv'
  exact ⟨μ, ν, hμ, hν, hcμ.trans hcν.symm⟩

end BorrowCheck.LLBCA

end
