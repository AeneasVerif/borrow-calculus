module

public import BorrowCheck.LLBC.Proofs.Sim.Statement.CaseContracts
public import BorrowCheck.LLBC.Proofs.Sim.Statement.Rvalue
public import BorrowCheck.LLBC.Proofs.Sim.Statement.ExecutionPreservation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Rvalues
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Statements
public import BorrowCheck.LLBC.Proofs.Sim.Weak.FreshShared
public import BorrowCheck.LLBC.Proofs.Sim.Operand.Overwritable
@[expose] public section

namespace BorrowCheck.LLBCA

theorem EvalRv.held_executionState {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value}
    (h : EvalRv D Δ Γ Ω rv v Ω') (hs : ExecutionState D Δ Γ Ω) :
    ExecutionState D Δ Γ (Env.consAnon v Ω') := by
  refine ⟨?_, h.closed_preserves hs.1 hs.2⟩
  cases h with
  | op hrv hop =>
      exact (hop.weak_preserves hs).1.1
  | mutBorrow hrv hp hc hvalid hβ hα hfresh hw hv =>
      exact ((EvalRv.mutBorrow rfl hp hc hvalid hβ hα hfresh hw hv).mutBorrow_weak_preserves hs).1
  | resBorrow hrv hp hfresh hα hβ hle hpc hpf hpLive hfLive hw hv =>
      exact ((EvalRv.resBorrow rfl hp hfresh hα hβ hle hpc hpf hpLive hfLive hw hv).resBorrow_weak_preserves hs).1
  | shrBorrowFresh hrv hp hβ hα hview hvalid hfresh hw hv =>
      subst hv
      have hva := hs.1.read hp.read_at_output
      have hc := hview.toBC_compat_weak hs.1.declsWf hva
      have hτ := (BC.Compat.wellFormedRec_iff hs.1.declsWf hc).mp hva.toBC
      have hs' := FreshShared.weak_insert hs.1 hp.read_at_output hw hfresh
      exact hs'.cons_shrBorrow ⟨.refl rfl, hτ, hτ⟩
  | shrBorrowBorrow hrv he hp hr hβ hα hproj hview hvalid hfresh hw hv =>
      subst hv
      have hs := Env.ClosedCycles.enlargeCyclicSets he hs
      have hread := hproj.read_at_output (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
      have hva := hs.1.read hread
      have hc := hview.toBC_compat_weak hs.1.declsWf hva
      have hτ := (BC.Compat.wellFormedRec_iff hs.1.declsWf hc).mp hva.toBC
      have hs' := FreshShared.weak_insert hs.1 hread hw hfresh
      exact hs'.cons_shrBorrow ⟨.refl rfl, hτ, hτ⟩
  | shrBorrowLoan hrv he hp hβ hα hproj hview hvalid hfresh hw hv =>
      subst hv
      have hs := Env.ClosedCycles.enlargeCyclicSets he hs
      have hr := hp.read_at_output
      have hread := hproj.read_at_output (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
      have hva := hs.1.read hread
      have hc := hview.toBC_compat_weak hs.1.declsWf hva
      have hτ := (BC.Compat.wellFormedRec_iff hs.1.declsWf hc).mp hva.toBC
      have hs' := FreshShared.weak_insert hs.1 hread hw hfresh
      exact hs'.cons_shrBorrow ⟨.refl rfl, hτ, hτ⟩
  | boolNeg hrv hop hscalar hv =>
      subst hv
      exact (WeakOperands.cons_lit (WeakOperands.tail_lit (hop.weak_preserves hs).1) _).1
  | u32Add hrv hop₁ hscalar₁ hop₂ hscalar₂ hv =>
      subst hv
      have hs₁ := WeakOperands.tail_lit (hop₁.weak_preserves hs).1
      exact (WeakOperands.cons_lit (WeakOperands.tail_lit (hop₂.weak_preserves hs₁).1) _).1
  | new hrv hop hv =>
      subst hv
      exact (ExecutionState.box (hop.weak_preserves hs).1).1
  | fnPtr hrv hf hlα hlτ hwτ hτ hv hΩ =>
      rename_i f f_d n κs τs _
      subst hv hΩ hτ
      have hsig : D.fnSig f n (κs.map some) τs = f_d.sig n (κs.map some) τs := by
        simp only [BC.DeclCtx.fnSig]
        rw [hf]
      rw [hsig]
      have hws := BC.FunDecl.sig_wellFormedRec hs.1.declsWf hf n (κs.map some) hlτ
        (fun τ hτ => (hwτ τ hτ).toRec)
      exact (WeakOperands.cons_fnPtr hs ⟨hwτ, hws, f_d, hf, ⟨n, _, .refl rfl⟩, hlτ,
        .refl rfl, hws⟩).1

theorem ExecutionState.store {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {π : Path} {v old : Value}
    (hs : ExecutionState D Δ Γ (Env.consAnon v Ω)) (hp : Place Γ Ω p .mut old π)
    (hc : Compat D v old) (hw : EnvWrite Ω π v Ω') :
    ExecutionState D Δ Γ (Ω'.pushAnon old) :=
  EnvWrite.weak_store hs hp hc hw

theorem ExecutionState.free {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {π : Path} {v : Value} {τ τ_b : BC.Value}
    (hs : ExecutionState D Δ Γ Ω) (hp : Place Γ Ω p .mut (.box v) π)
    (ht : v.toBC = τ) (hf : Forgettable D Δ Γ ∅ false v)
    (hover : Overwritable Ω v)
    (hc : BC.Compat D τ_b (.box τ)) (hw : EnvWrite Ω π (.bot none τ_b) Ω') :
    ExecutionState D Δ Γ (Ω'.pushAnon v) := by
  have he : EvalStmt D Δ Γ Ω 0 (.free p) (.state .unit Γ (Ω'.pushAnon v)) :=
    .free rfl hp hf hover (by simpa only [ht] using hc) hw rfl rfl
  exact he.free_executionState hs

theorem Compat.toLLBC_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v v' : Value} {w w' : LLBC.Value} (hD : D.WellFormed)
    (ht : OperandPreservation.LayoutTree D Δ v)
    (ht' : OperandPreservation.LayoutTree D Δ v')
    (hc : Compat D v v') (hv : ToLLBC D Δ v w) (hv' : ToLLBC D Δ v' w') :
    LLBC.ValuesCompatible D w w' := by
  obtain ⟨μ, hμ, hcμ⟩ := OperandSimulation.field_compatible hD ht hc hv
  obtain ⟨ν, hν, hcν⟩ := OperandPreservation.LayoutTree.compatible hD ht' hv'
  exact ⟨μ, ν, hμ, hν, hcμ.trans hcν.symm⟩

end BorrowCheck.LLBCA

end
