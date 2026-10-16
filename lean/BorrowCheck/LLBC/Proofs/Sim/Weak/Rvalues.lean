module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Operands
public import BorrowCheck.LLBC.Proofs.Sim.Statement.ExecutionPreservation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.FreshReserved
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.WrapClosedCycles
@[expose] public section

namespace BorrowCheck.LLBCA

theorem EvalRv.closed_preserves {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value}
    (h : EvalRv D Δ Γ Ω rv v Ω') (hs : Ω.WeakWellFormed D Δ Γ) (hc : Ω.ClosedCycles) :
    (Env.consAnon v Ω').ClosedCycles := by
  cases h with
  | op hrv hop => exact hop.closed_preserves hc
  | mutBorrow hrv hp hcompat hvalid hβ hα hfresh hw hv =>
      subst hv
      obtain ⟨hn, hv⟩ := hp.cycleSafe hc ⟨by simp, fun α => by simp⟩
      exact (hc.envWrite hw Value.ClosedCycles.mutLoan hn).consAnon
        (Value.ClosedCycles.mutBorrow hv)
  | resBorrow hrv hp hfresh hα hβ hle hpc hpf hpLive hfLive hw hv =>
      subst hv
      obtain ⟨hn, hv⟩ := hp.cycleSafe hc ⟨by simp, fun α => by simp⟩
      exact (hc.envWrite hw (Value.ClosedCycles.resLoan hv) hn).consAnon Value.ClosedCycles.resBorrow
  | shrBorrowFresh hrv hp hβ hα hs hvalid hfresh hw hv =>
      subst hv
      obtain ⟨hn, hv⟩ := hp.cycleSafe hc ⟨by simp, fun α => by simp⟩
      exact (hc.envWrite hw (Value.ClosedCycles.shrLoan hv) hn).consAnon Value.ClosedCycles.shrBorrow
  | shrBorrowBorrow hrv he hp hr hβ hα hproj hv' hvalid hfresh hw hv =>
      subst hv
      have hc₁ := (Env.ClosedCycles.enlargeCyclicSets he ⟨hs, hc⟩).2
      have hread := hproj.read_at_output (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
      exact (hc₁.wrap hread hw).consAnon Value.ClosedCycles.shrBorrow
  | shrBorrowLoan hrv he hp hβ hα hproj hv' hvalid hfresh hw hv =>
      subst hv
      have hc₁ := (Env.ClosedCycles.enlargeCyclicSets he ⟨hs, hc⟩).2
      have hread := hproj.read_at_output
        (hp.read_at_output.append (.shrLoan rfl rfl (.base rfl rfl)))
      exact (hc₁.wrap hread hw).consAnon Value.ClosedCycles.shrBorrow
  | boolNeg hrv hop hscalar hv =>
      subst hv
      exact (hop.closed_preserves hc).tail_consAnon.consAnon Value.ClosedCycles.lit
  | u32Add hrv hop₁ hscalar₁ hop₂ hscalar₂ hv =>
      subst hv
      have hheld₁ := hop₁.closed_preserves hc
      have hheld₂ := hop₂.closed_preserves hheld₁.tail_consAnon
      exact hheld₂.tail_consAnon.consAnon Value.ClosedCycles.lit
  | new hrv hop hv =>
      subst hv
      have hheld := hop.closed_preserves hc
      exact hheld.tail_consAnon.consAnon hheld.head_consAnon.box
  | fnPtr hrv hf hlα hlτ hwτ hτ hv hΩ =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry


theorem EvalRv.weak_bindings_preserves {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value}
    (h : EvalRv D Δ Γ Ω rv v Ω') (hs : Ω.WeakWellFormed D Δ Γ) :
    ∀ p ∈ (Env.consAnon v Ω').bindings, p.2.WeakWellFormed D Δ := by
  have hD := hs.declsWf
  have hΔ := hs.tyVarsWf
  have hb := hs.bindingsWf
  cases h with
  | op hrv hop => exact hop.weak_bindings_preserves hD hΔ hb
  | mutBorrow hrv hp hcompat hvalid hβ hα hfresh hw hv =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | resBorrow hrv hp hfresh hα hβ hle hpc hpf hpLive hfLive hw hv =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrBorrowFresh hrv hp hβ hα hview hvalid hfresh hw hv =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrBorrowBorrow hrv he hp hr hβ hα hproj hview hvalid hfresh hw hv =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | shrBorrowLoan hrv he hp hβ hα hproj hview hvalid hfresh hw hv =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | boolNeg hrv hop hscalar hv =>
      subst hv
      have hheld := hop.weak_bindings_preserves hD hΔ hb
      exact WeakOperands.bindings_cons (WeakOperands.bindings_tail (vs := [_]) hheld) trivial
  | u32Add hrv hop₁ hscalar₁ hop₂ hscalar₂ hv =>
      subst hv
      have hheld₁ := hop₁.weak_bindings_preserves hD hΔ hb
      have hheld₂ := hop₂.weak_bindings_preserves hD hΔ (WeakOperands.bindings_tail (vs := [_]) hheld₁)
      exact WeakOperands.bindings_cons (WeakOperands.bindings_tail (vs := [_]) hheld₂) trivial
  | new hrv hop hv =>
      subst hv
      have hheld := hop.weak_bindings_preserves hD hΔ hb
      apply WeakOperands.bindings_cons (WeakOperands.bindings_tail (vs := [_]) hheld)
      simpa only [Value.WeakWellFormed] using WeakOperands.bindings_head hheld
  | fnPtr hrv hf hlα hlτ hwτ hτ hv hΩ =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

theorem EvalRv.mutBorrow_weak_preserves {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {v : Value}
    (h : EvalRv D Δ Γ Ω (.mutBorrow p) v Ω') (hs : LLBC.SimInv D Δ Γ Ω) :
    LLBC.SimInv D Δ Γ (Env.consAnon v Ω') := by
  refine ⟨?_, h.closed_preserves hs.1 hs.2⟩
  cases h with
  | mutBorrow hrv hp hc hvalid hβ hα hfresh hw hv =>
      subst hv
      exact Env.freshMutable_weak hs.1 hp.read_at_output
        (by simpa only [Env.FreshLoan, Env.loanSet, List.mem_toFinset] using hfresh) hc hw
  | op he | resBorrow he | shrBorrowFresh he | shrBorrowBorrow he | shrBorrowLoan he
  | boolNeg he | u32Add he | new he | fnPtr he => cases he

theorem EvalRv.resBorrow_weak_preserves {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {v : Value}
    (h : EvalRv D Δ Γ Ω (.resBorrow p) v Ω') (hs : LLBC.SimInv D Δ Γ Ω) :
    LLBC.SimInv D Δ Γ (Env.consAnon v Ω') := by
  refine ⟨?_, h.closed_preserves hs.1 hs.2⟩
  cases h with
  | resBorrow hrv hp hfresh hα hβ hle hpc hpf hpLive hfLive hw hv =>
      subst hv
      exact Env.freshReserved_weak hs.1 hp.read_at_output
        (by simpa only [Env.FreshLoan, Env.loanSet, List.mem_toFinset] using hfresh) hpc hpf hw
  | op he | mutBorrow he | shrBorrowFresh he | shrBorrowBorrow he | shrBorrowLoan he
  | boolNeg he | u32Add he | new he | fnPtr he => cases he

end BorrowCheck.LLBCA

end
