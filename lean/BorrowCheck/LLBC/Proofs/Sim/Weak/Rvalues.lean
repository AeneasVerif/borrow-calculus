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
      subst hv; subst hΩ
      refine hc.consAnon (Value.ClosedCycles.of_children trivial ?_)
      intro e w hch
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp [Value.childAt] at hch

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
      rename_i p vc tp π ℓ α β
      subst hv
      have hvc := hp.read_at_output.weak_value hb
      have htp := (BC.Compat.wellFormedRec_iff hD hcompat).mpr hvc.toBC
      have hnew : (Value.mutLoan true ℓ α α tp []).WeakWellFormed D Δ :=
        ⟨htp, by simp⟩
      have hcomp : BC.Compat D vc.toBC (Value.mutLoan true ℓ α α tp []).toBC := by
        simp only [Value.toBC, latestFuture]
        exact (BC.Compat.mutLoan rfl hcompat).symm
      apply WeakOperands.bindings_cons (hw.weak_bindings hD hΔ hb hnew hp.read_at_output hcomp)
      exact ⟨hcompat.symm, hvc, htp, .refl rfl, htp⟩
  | resBorrow hrv hp hfresh hα hβ hle hpc hpf hpLive hfLive hw hv =>
      rename_i p vc tp tf π ℓ α β
      subst hv
      have hvc := hp.read_at_output.weak_value hb
      have htp := (hpc.wellFormedRec_iff hD).mpr hvc.toBC
      have htf := (hpf.wellFormedRec_iff hD).mp htp
      have hnew : (Value.resLoan true ℓ α (some α) tp vc true β β tf []).WeakWellFormed D Δ :=
        ⟨hvc, hpc.symm, hpf, htp, htf, by simp⟩
      have hcomp : BC.Compat D vc.toBC (Value.resLoan true ℓ α (some α) tp vc true β β tf []).toBC := by
        simp only [Value.toBC, latestFuture]
        exact (BC.Compat.resLoan rfl hpc (hpc.symm.trans hpf) (.refl rfl)).symm
      apply WeakOperands.bindings_cons (hw.weak_bindings hD hΔ hb hnew hp.read_at_output hcomp)
      exact ⟨hpf, htp, htf, .refl rfl, htf, by simp⟩
  | shrBorrowFresh hrv hp hβ hα hview hvalid hfresh hw hv =>
      rename_i p va τ π ℓ α β
      subst hv
      have hva := hp.read_at_output.weak_value hb
      have hτ := (BC.Compat.wellFormedRec_iff hD (hview.toBC_compat_weak hD hva)).mp hva.toBC
      have hcomp : BC.Compat D va.toBC (Value.shrLoan true ℓ (some α) va).toBC := by
        simp only [Value.toBC]
        exact (BC.Compat.shrLoan rfl (.refl rfl)).symm
      exact WeakOperands.bindings_cons
        (hw.weak_bindings hD hΔ hb hva hp.read_at_output hcomp) ⟨.refl rfl, hτ, hτ⟩
  | shrBorrowBorrow hrv he hp hr hβ hα hproj hview hvalid hfresh hw hv =>
      subst hv
      have hb := (Env.WeakWellFormed.enlargeCyclicSets he hs).bindingsWf
      rename_i p τ₀ τ v_l v_a τ_c π_b π_l π' ℓ ℓ' P vis_l α₀ β α α_l
      have hread := hproj.read_at_output (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
      have hva := hread.weak_value hb
      have hτ := (BC.Compat.wellFormedRec_iff hD (hview.toBC_compat_weak hD hva)).mp hva.toBC
      have hcomp : BC.Compat D v_a.toBC (Value.shrLoan false ℓ' (some β) v_a).toBC := by
        simp only [Value.toBC]
        exact .refl rfl
      exact WeakOperands.bindings_cons
        (hw.weak_bindings hD hΔ hb hva hread hcomp) ⟨.refl rfl, hτ, hτ⟩
  | shrBorrowLoan hrv he hp hβ hα hproj hview hvalid hfresh hw hv =>
      subst hv
      have hb := (Env.WeakWellFormed.enlargeCyclicSets he hs).bindingsWf
      rename_i p v_l v_a τ_c π π' α β ℓ ℓ' P
      have hread := hproj.read_at_output
        (hp.read_at_output.append (.shrLoan rfl rfl (.base rfl rfl)))
      have hva := hread.weak_value hb
      have hτ := (BC.Compat.wellFormedRec_iff hD (hview.toBC_compat_weak hD hva)).mp hva.toBC
      have hcomp : BC.Compat D v_a.toBC (Value.shrLoan false ℓ' (some β) v_a).toBC := by
        simp only [Value.toBC]
        exact .refl rfl
      exact WeakOperands.bindings_cons
        (hw.weak_bindings hD hΔ hb hva hread hcomp) ⟨.refl rfl, hτ, hτ⟩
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
      rename_i f f_d n κs τs _
      subst hv hΩ hτ
      have hsig : D.fnSig f n (κs.map some) τs = f_d.sig n (κs.map some) τs := by
        simp only [BC.DeclCtx.fnSig]
        rw [hf]
      rw [hsig]
      exact WeakOperands.bindings_cons hb
        ⟨hwτ, BC.FunDecl.sig_wellFormedRec hD hf _ _ hlτ (fun τ hτ => (hwτ τ hτ).toRec), f_d, hf,
          ⟨n, _, .refl rfl⟩, hlτ, .refl rfl,
          BC.FunDecl.sig_wellFormedRec hD hf _ _ hlτ (fun τ hτ => (hwτ τ hτ).toRec)⟩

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
