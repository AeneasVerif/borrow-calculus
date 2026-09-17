module

public import BorrowCheck.LLBC.Proofs.Sim.CaseContracts
public import BorrowCheck.LLBC.Proofs.Sim.Rvalue
public import BorrowCheck.LLBC.Proofs.Sim.ExecutionPreservation
public import BorrowCheck.LLBC.Proofs.Sim.WeakRvalues
public import BorrowCheck.LLBC.Proofs.Sim.WeakStatements
public import BorrowCheck.LLBC.Proofs.Sim.WeakReorganization

@[expose] public section

namespace BorrowCheck.LLBCA

theorem EvalRv.held_executionState {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value}
    (h : EvalRv D Δ Γ Ω rv v Ω') (hs : ExecutionState D Δ Γ Ω) :
    ExecutionState D Δ Γ (Env.consAnon v Ω') := by
  refine ⟨?_, h.closed_preserves hs.2⟩
  cases h with
  | op hrv hop =>
      exact (hop.weak_preserves hs).1.1
  | mutBorrow hrv hp ht hc hvalid hβ hα hfresh hw hv =>
      exact ((EvalRv.mutBorrow rfl hp ht hc hvalid hβ hα hfresh hw hv).mutBorrow_weak_preserves hs).1
  | shrBorrowFresh hrv hp hβ hα hview hvalid hfresh hw hv =>
      subst hv
      have hva := hs.1.read hp.read_at_output
      have hc := hview.toBC_compat_weak hs.1.declsWf hva
      have hτ := (BC.Compat.wellFormed_iff hs.1.declsWf hc).mp hva.toBC
      have hs' := FreshShared.weak_insert hs.1 hp.read_at_output hw hfresh
      exact hs'.cons_shrBorrow ⟨.refl rfl, hτ, hτ⟩ hw.readback (.base rfl rfl)
        ⟨_, hva.toBC_judgement, hc⟩
  | shrBorrowBorrow hrv hp hr hβ hα hproj hview hvalid hv =>
      subst hv
      have hva := hs.1.read (hproj.read_at_output (hr.append (.shrLoan rfl rfl (.base rfl rfl))))
      have hc := hview.toBC_compat_weak hs.1.declsWf hva
      have hτ := (BC.Compat.wellFormed_iff hs.1.declsWf hc).mp hva.toBC
      exact hs.1.cons_shrBorrow ⟨.refl rfl, hτ, hτ⟩ hr hproj.deref_to_immut
        ⟨_, hva.toBC_judgement, hc⟩
  | shrBorrowLoan hrv hp hβ hα hproj hview hvalid hv =>
      subst hv
      have hr := hp.read_at_output
      have hva := hs.1.read (hproj.read_at_output (hr.append (.shrLoan rfl rfl (.base rfl rfl))))
      have hc := hview.toBC_compat_weak hs.1.declsWf hva
      have hτ := (BC.Compat.wellFormed_iff hs.1.declsWf hc).mp hva.toBC
      exact hs.1.cons_shrBorrow ⟨.refl rfl, hτ, hτ⟩ hr hproj.deref_to_immut
        ⟨_, hva.toBC_judgement, hc⟩
  | boolNeg hrv hop hv =>
      subst hv
      exact (WeakOperands.cons_lit ((hop.weak_preserves hs).2 _ rfl) _).1
  | u32Add hrv hop₁ hop₂ hv =>
      subst hv
      have hs₁ := (hop₁.weak_preserves hs).2 _ rfl
      exact (WeakOperands.cons_lit ((hop₂.weak_preserves hs₁).2 _ rfl) _).1
  | new hrv hop hv =>
      subst hv
      exact (ExecutionState.box (hop.weak_preserves hs).1).1

theorem Forgettable.held_destination_moveable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Ω_l : LLBC.Env} {p : BC.Place} {π : Path}
    {π_l : LLBC.Path} {v_rv v_dest : Value} {w_rv w_dest : LLBC.Value}
    (hs : ExecutionState D Δ Γ (Env.consAnon v_rv Ω))
    (hEnv : EnvToLLBC D Δ Ω Ω_l) (hRv : ToLLBC D Δ v_rv w_rv)
    (hp : Place Γ Ω p .mut v_dest π) (hp_l : LLBC.Place Ω_l p .mut w_dest π_l)
    (hv : ToLLBC D Δ v_dest w_dest) (hf : Forgettable D Δ Γ ∅ false v_dest) :
    LLBC.Moveable (LLBC.Env.consAnon w_rv Ω_l) w_dest := by
  /- Certified false under the actual held weak+closed state: a none-lifetime
     SL is source-Forgettable but its extant SB prevents target Moveable.
     WeakSharedLoan.a8_failure in the current report supplies the held literal,
     both mutable Places, both value relations and every other actual premise. -/
  sorry

theorem Forgettable.box_payload_moveable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {Ω_l : LLBC.Env} {p : BC.Place} {π : Path}
    {v : Value} {w : LLBC.Value} (hs : ExecutionState D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) (hp : Place Γ Ω p .mut (.box v) π)
    (hv : ToLLBC D Δ v w) (hf : Forgettable D Δ Γ ∅ false v) :
    LLBC.Moveable Ω_l w := by
  /- Certified false in the actual weak+closed boxed context: the payload is
     an SL at none with an extant SB. It is source-Forgettable but not target
     Moveable. WeakSharedLoan.a9_failure in the current report supplies every
     premise, including the actual mutable box Place and payload relation. -/
  sorry

theorem ExecutionState.store {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {π : Path} {v old : Value}
    (hs : ExecutionState D Δ Γ (Env.consAnon v Ω)) (hp : Place Γ Ω p .mut old π)
    (hc : Compat D v old) (hw : EnvWrite Ω π v Ω') :
    ExecutionState D Δ Γ (Ω'.pushAnon old) :=
  EnvWrite.weak_store hs hp hc hw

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
