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
  | fnPtr hrv hf hlα hlτ _ _ _ _ _ _ _ _ _ _ _ hv hΩ =>
      subst hv; subst hΩ
      refine hc.consAnon (Value.ClosedCycles.of_children trivial ?_)
      intro e w hch
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp [Value.childAt] at hch

/-- The instantiated signature of a function pointer created by `Rv-FnPtr` is well formed
    and closed. -/
theorem fnPtr_sig_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : BC.LftCtx}
    {f : String} {f_d : BC.FunDecl} {κs : List BC.LftVar} {τs : List BC.Value}
    {βs : List Lifetime} (hD : D.WellFormed) (hf : D.HasFunDecl f f_d)
    (hlα : κs.length = f_d.lifetimes.length) (hlτ : τs.length = f_d.typeVars.length)
    (hκ : ∀ κ ∈ κs, BC.LftLiveNonempty Γ' (BC.LftVar.openFree (βs.map some) κ))
    (hwτ : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ) :
    (f_d.sig βs (BC.LftVar.openFreeList (βs.map some) κs) τs).WellFormed D Δ.toBC := by
  /- TODO(fnptr): needs the signature lemmas for the closed-binder `FunDecl.sig`
     (well-formedness and closedness of `closeBody` of `substDecl`), not available yet
     (journal: missing fnPtr-core infrastructure). -/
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
      rename_i p vc tp π ℓ α β
      subst hv
      have hvc := hp.read_at_output.weak_value hb
      have htp : tp.WellFormed D Δ.toBC := BC.Value.WellFormed.iff_closed_L.mpr
        ⟨(by
          /- GAP (RULE-CHANGE REQUEST R-B2, reports/par-B-journal.md): `Rv-MutBorrow` relates
             the annotation `τ` to the borrowed value only up to `Compat`/validity, which constrain
             neither bottom contents nor layout arguments; nothing makes it closed, while
             the weak invariant now stores closed views. -/
          sorry),
          (BC.Compat.wellFormedL_iff hD hcompat).mpr hvc.toBC⟩
      have hnew : (Value.mutLoan true ℓ α α tp []).WeakWellFormed D Δ :=
        ⟨htp, by simp⟩
      have hcomp : BC.Compat D vc.toBC (Value.mutLoan true ℓ α α tp []).toBC := by
        simp only [Value.toBC, latestFuture]
        exact (BC.Compat.mutLoan (α := some α) rfl hcompat).symm
      apply WeakOperands.bindings_cons (hw.weak_bindings hD hΔ hb hnew hp.read_at_output hcomp)
      exact ⟨hcompat.symm, hvc, htp, .refl rfl, htp⟩
  | resBorrow hrv hp hfresh hα hβ hle hpc hpf hpLive hfLive hw hv =>
      rename_i p vc tp tf π ℓ α β
      subst hv
      have hvc := hp.read_at_output.weak_value hb
      have htp : tp.WellFormed D Δ.toBC := BC.Value.WellFormed.iff_closed_L.mpr
        ⟨(by
          /- GAP (RULE-CHANGE REQUEST R-B2, reports/par-B-journal.md): `Rv-ResBorrow` relates
             the annotation `τ_p` to the borrowed value only up to `Compat`/validity, which constrain
             neither bottom contents nor layout arguments; nothing makes it closed, while
             the weak invariant now stores closed views. -/
          sorry),
          (hpc.wellFormedL_iff hD).mpr hvc.toBC⟩
      have htf : tf.WellFormed D Δ.toBC := BC.Value.WellFormed.iff_closed_L.mpr
        ⟨(by
          /- GAP (RULE-CHANGE REQUEST R-B2, reports/par-B-journal.md): `Rv-ResBorrow` relates
             the annotation `τ_f` to the borrowed value only up to `Compat`/validity, which constrain
             neither bottom contents nor layout arguments; nothing makes it closed, while
             the weak invariant now stores closed views. -/
          sorry),
          (hpf.wellFormedL_iff hD).mp htp.toL⟩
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
      have hτ := hview.wellFormed_weak hD hva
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
      have hτ := hview.wellFormed_weak hD hva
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
      have hτ := hview.wellFormed_weak hD hva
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
  | @fnPtr Γ' _ _ _ _ f f_d n κs τs βs τ_fn C τs' τ' hrv hf hlα hlτ hfresh hsig hτ hκ _ _
      hwτ _ _ _ _ hv hΩ =>
      subst hv hΩ
      have hc : BC.Compat D
          (f_d.sig βs (BC.LftVar.openFreeList (List.map some βs) κs) τs) τ_fn := by
        rw [hsig, BC.DeclCtx.HasFunDecl.fnSig_eq hf]
        exact .refl rfl
      have hwfn : τ_fn.WellFormed D Δ.toBC := by
        rw [hsig, BC.DeclCtx.HasFunDecl.fnSig_eq hf]
        exact fnPtr_sig_wellFormed hD hf hlα hlτ hκ hwτ
      exact WeakOperands.bindings_cons hb ⟨hwτ, hwfn, _, hf,
        ⟨_, _, by simpa only [BC.LftVar.openFreeList, List.length_map] using hlα, hc⟩, hlτ,
        .refl rfl, hwfn⟩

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
