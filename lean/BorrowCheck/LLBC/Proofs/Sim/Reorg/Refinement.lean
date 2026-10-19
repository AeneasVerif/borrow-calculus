module

public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Reorganization
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.RefinementPreservation
public import BorrowCheck.LLBC.Proofs.Sim.Translation.Representation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Refinement
@[expose] public section

namespace BorrowCheck.LLBC

/-- A property of runtime shared-borrow annotations, not of types nested in
    layout metadata. It includes values in anonymous bindings and outer frames. -/
def Value.SharedBorrowTypes (P : BC.Value → Prop) : Value → Prop
  | .shrBorrow _ τ => P τ
  | .box _ v | .mutBorrow _ v | .shrLoan _ v | .cyclicMutBorrow _ _ v
  | .resLoan _ v _ | .cyclicResLoan _ _ v =>
      v.SharedBorrowTypes P
  | .tuple vs | .adt _ _ _ vs => ∀ v ∈ vs, v.SharedBorrowTypes P
  | .lit _ | .bot _ | .mutLoan _ _ | .cyclicMutLoan _ _ | .resBorrow .. | .cyclicResBorrow ..
  | .fnPtr .. => True

def Env.SharedBorrowTypes (P : BC.Value → Prop) (Ω : Env) : Prop :=
  ∀ b v, .binding b v ∈ Ω.elems → v.SharedBorrowTypes P

theorem Read.sharedBorrowTypes {P : BC.Value → Prop} {v w : Value} {π : PathElems}
    (hr : Read v π w) (hv : v.SharedBorrowTypes P) : w.SharedBorrowTypes P := by
  induction hr with
  | base hp he => subst he; exact hv
  | derefBox he hp hr ih =>
      subst he
      exact ih (by simpa only [Value.SharedBorrowTypes] using hv)
  | mutBorrow he hp hr ih =>
      subst he
      exact ih (by simpa only [Value.SharedBorrowTypes] using hv)
  | shrLoan he hp hr ih =>
      subst he
      exact ih (by simpa only [Value.SharedBorrowTypes] using hv)
  | cyclicMutBorrow he hp hr ih | resLoan he hp hr ih | cyclicResLoan he hp hr ih =>
      subst he
      exact ih (by simpa only [Value.SharedBorrowTypes] using hv)
  | fieldTuple he hg hp hr ih =>
      subst he
      simp only [Value.SharedBorrowTypes] at hv
      exact ih (hv _ (List.mem_of_getElem? hg))
  | fieldAdt he hg hp hr ih =>
      subst he
      simp only [Value.SharedBorrowTypes] at hv
      exact ih (hv _ (List.mem_of_getElem? hg))

theorem Write.sharedBorrowTypes {P : BC.Value → Prop} {v w v' : Value}
    {π : PathElems} (hw : Write v π w v')
    (hv : v.SharedBorrowTypes P) (hn : w.SharedBorrowTypes P) :
    v'.SharedBorrowTypes P := by
  induction hw with
  | base hp he => subst he; exact hn
  | derefBox he hp ho hw ih =>
      subst he; subst ho
      simp only [Value.SharedBorrowTypes] at hv ⊢
      exact ih hv hn
  | mutBorrow he hp ho hw ih =>
      subst he; subst ho
      simp only [Value.SharedBorrowTypes] at hv ⊢
      exact ih hv hn
  | shrLoan he hp ho hw ih =>
      subst he; subst ho
      simp only [Value.SharedBorrowTypes] at hv ⊢
      exact ih hv hn
  | cyclicMutBorrow he hp ho hw ih | resLoan he hp ho hw ih | cyclicResLoan he hp ho hw ih =>
      subst he; subst ho
      simp only [Value.SharedBorrowTypes] at hv ⊢
      exact ih hv hn
  | fieldTuple he hg hp ho hw ih =>
      subst he; subst ho
      simp only [Value.SharedBorrowTypes] at hv ⊢
      intro u hu
      rcases List.mem_or_eq_of_mem_set hu with hm | rfl
      · exact hv u hm
      · exact ih (hv _ (List.mem_of_getElem? hg)) hn
  | fieldAdt he hg hp ho hw ih =>
      subst he; subst ho
      simp only [Value.SharedBorrowTypes] at hv ⊢
      intro u hu
      rcases List.mem_or_eq_of_mem_set hu with hm | rfl
      · exact hv u hm
      · exact ih (hv _ (List.mem_of_getElem? hg)) hn

theorem Env.SharedBorrowTypes.lookup {P : BC.Value → Prop} {Ω : Env}
    {i : Nat} {v : Value} (hΩ : Ω.SharedBorrowTypes P) (hl : Ω.lookup i = some v) :
    v.SharedBorrowTypes P := by
  cases hg : Ω.elems[i]? with
  | none => simp [Env.lookup, hg] at hl
  | some e =>
      cases e with
      | frame => simp [Env.lookup, hg] at hl
      | binding b w =>
          simp only [Env.lookup, hg, Option.bind_some, Option.some.injEq] at hl
          subst w
          exact hΩ b v (List.mem_of_getElem? hg)

theorem EnvRead.sharedBorrowTypes {P : BC.Value → Prop} {Ω : Env}
    {π : Path} {v : Value} (hr : EnvRead Ω π v) (hΩ : Ω.SharedBorrowTypes P) :
    v.SharedBorrowTypes P := by
  cases hr with
  | base hl hr => exact hr.sharedBorrowTypes (hΩ.lookup hl)

theorem EnvWrite.sharedBorrowTypes {P : BC.Value → Prop} {Ω Ω' : Env}
    {π : Path} {v : Value} (hw : EnvWrite Ω π v Ω')
    (hΩ : Ω.SharedBorrowTypes P) (hv : v.SharedBorrowTypes P) :
    Ω'.SharedBorrowTypes P := by
  cases hw with
  | @base root out hl hw he =>
      have ho := hw.sharedBorrowTypes (hΩ.lookup hl) hv
      subst Ω'
      cases hg : Ω.elems[π.pos]? with
      | none => simp [Env.lookup, hg] at hl
      | some e =>
          cases e with
          | frame => simp [Env.lookup, hg] at hl
          | binding b w =>
              simp only [Env.update, hg]
              intro b' v' hm
              rcases List.mem_or_eq_of_mem_set hm with hold | he
              · exact hΩ b' v' hold
              · cases he
                exact ho

theorem Reorg.sharedBorrowTypes {D : BC.DeclCtx} {P : BC.Value → Prop}
    {Ω Ω' : Env} (hr : Reorg D Ω Ω') (hΩ : Ω.SharedBorrowTypes P) :
    Ω'.SharedBorrowTypes P := by
  induction hr with
  | refl he => subst he; exact hΩ
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂ (ih₁ hΩ)
  | shrBorrow hr hw =>
      exact hw.sharedBorrowTypes hΩ (by simp [Value.SharedBorrowTypes])
  | shrLoan hr hw =>
      have hv := hr.sharedBorrowTypes hΩ
      simp only [Value.SharedBorrowTypes] at hv
      exact hw.sharedBorrowTypes hΩ hv
  | shrLoanFresh hr hf hw =>
      apply hw.sharedBorrowTypes hΩ
      simpa only [Value.SharedBorrowTypes] using hr.sharedBorrowTypes hΩ
  | mutBorrow hr hl hd ht hw hw' =>
      have hv := hr.sharedBorrowTypes hΩ
      simp only [Value.SharedBorrowTypes] at hv
      exact hw'.sharedBorrowTypes
        (hw.sharedBorrowTypes hΩ (by simp [Value.SharedBorrowTypes])) hv
  | mutBorrowCyclic hr hl hw ht he =>
      have hv := hr.sharedBorrowTypes hΩ
      simp only [Value.SharedBorrowTypes] at hv
      apply he.sharedBorrowTypes hΩ
      simp only [Value.SharedBorrowTypes]
      exact hw.sharedBorrowTypes hv (by simp [Value.SharedBorrowTypes])
  | cyclicMutBorrowEnd hr hl hd hw hw' =>
      have hv := hr.sharedBorrowTypes hΩ
      simp only [Value.SharedBorrowTypes] at hv
      exact hw'.sharedBorrowTypes
        (hw.sharedBorrowTypes hΩ (by simp [Value.SharedBorrowTypes])) hv
  | resBorrow hl hb hd hw hw' | cyclicResBorrowBreakCycle hl hb hd hw hw' =>
      have hv := hl.sharedBorrowTypes hΩ
      simp only [Value.SharedBorrowTypes] at hv
      exact hw'.sharedBorrowTypes
        (hw.sharedBorrowTypes hΩ (by simp [Value.SharedBorrowTypes]))
        (by simpa only [Value.SharedBorrowTypes] using hv)
  | resBorrowCyclic hl hb hcut hw =>
      have hv := hl.sharedBorrowTypes hΩ
      simp only [Value.SharedBorrowTypes] at hv
      apply hw.sharedBorrowTypes hΩ
      simp only [Value.SharedBorrowTypes]
      exact hcut.sharedBorrowTypes hv (by simp [Value.SharedBorrowTypes])
  | cyclicResBorrowEnd hl hb hlayout hcut hw =>
      have hv := hl.sharedBorrowTypes hΩ
      simp only [Value.SharedBorrowTypes] at hv
      exact hw.sharedBorrowTypes hΩ (hcut.sharedBorrowTypes hv (by simp [Value.SharedBorrowTypes]))

end BorrowCheck.LLBC

namespace BorrowCheck.LLBCA.RefinementSimulation

structure State (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) : Prop where
  memory : ReorgMemory D Δ Ω
  cyclic : ∀ {π v}, EnvRead Ω π v → v.CyclicBaseShape

theorem State.of_simInv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    (h : LLBC.SimInv D Δ Γ Ω) : State D Δ Ω := by
  refine ⟨ReorgMemory.of_simInv h, ?_⟩
  intro π v hr
  exact (h.1.read hr).cyclicBaseShape

theorem State.write {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value} (h : State D Δ Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hm : new.MemoryWf D Δ) (hp : new.CyclicBaseShape)
    (hc : BC.Compat D old.toBC new.toBC)
    (hΔc : Δ.TypesClosed := by types_closed) : State D Δ Ω' := by
  refine ⟨h.memory.write hr hw hm hc, ?_⟩
  intro ρ u hu
  rcases OperandPreservation.env_write_read_cases hw hu with
    ⟨R, he, hi⟩ | ⟨before, hb, he | ⟨R, he, hi⟩⟩
  · exact hp.read hi
  · subst u
    exact h.cyclic hb
  · exact Value.CyclicBaseShape.write hi (h.cyclic hb) hp

theorem write_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω Ω' : Env}
    {Ω_l : LLBC.Env} {π : Path} {old new : Value}
    (hs : State D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hstep : ∀ {w : LLBC.Value}, ToLLBC D Δ old w →
      ∃ w', ToLLBC D Δ new w' ∧
        SubtypingSimulation.ValueChange D Ω.loanSet w w' ∧
        new.MemoryWf D Δ ∧ new.CyclicBaseShape ∧ BC.Compat D old.toBC new.toBC)
    (hΔc : Δ.TypesClosed := by types_closed) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ State D Δ Ω' := by
  obtain ⟨π_l, w, hπ, hr_l, hv⟩ := hr.toLLBC hEnv
  obtain ⟨w', hv', hchange, hm, hp, hc⟩ := hstep hv
  obtain ⟨C, hC, hpath⟩ := SubtypingSimulation.EnvContext.of_read hr_l
  have hallowed : C.Allowed Ω.loanSet := by
    apply SubtypingSimulation.EnvContext.allowed_of_cover (w := w)
    simpa only [hC] using ReorganizationSimulation.covers_related hEnv
  have hreorg : LLBC.Reorg D Ω_l (C.plug w') := by
    simpa only [hC] using hchange.contextual C hallowed
  obtain ⟨π'_l, Ω'_l, hπ', hw_l, hEnv'⟩ := hw.toLLBC hEnv hv'
  have hpathEq : π'_l = π_l := Option.some.inj (hπ'.symm.trans hπ)
  subst π'_l
  have hwContext : LLBC.EnvWrite Ω_l π_l w' (C.plug w') := by
    simpa only [hC, hpath] using C.write w w'
  have hout := SubtypingSimulation.target_env_write_det hw_l hwContext
  refine ⟨Ω'_l, ?_, hEnv', hs.write hr hw hm hp hc⟩
  rw [hout]
  exact hreorg

theorem refine_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (h : RawRefine D Δ Γ Ω Ω') (hs : LLBC.SimInv D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ State D Δ Ω' := by
  induction h generalizing Ω_l with
  | subtype hsub =>
      obtain ⟨Ω'_l, hr, he, hm⟩ :=
        SubtypingSimulation.envSubtype_transfer (ReorgMemory.of_simInv hs) hsub hEnv hs.1.bindingsWf
      exact ⟨Ω'_l, hr, he, State.of_simInv
        ⟨hsub.weak_preservation hs.1, hsub.closedCycles hs.2⟩⟩
  | eqModComp hrepr =>
      exact ⟨Ω_l, .refl rfl, hrepr.toLLBC hs.1.declsWf hs.1.bindingsWf hEnv,
        State.of_simInv ⟨hrepr.weak_preservation hs.1, hrepr.closedCycles hs.2⟩⟩
  | refl he =>
      subst he
      exact ⟨Ω_l, .refl rfl, hEnv, State.of_simInv hs⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      obtain ⟨Ω₁_l, hr₁, he₁, hm₁⟩ := ih₁ hs hEnv
      obtain ⟨Ω'_l, hr₂, he₂, hm₂⟩ := ih₂ (h₁.simInv_preservation hs) he₁
      exact ⟨Ω'_l, hr₁.trans hr₂, he₂, hm₂⟩

end BorrowCheck.LLBCA.RefinementSimulation

namespace BorrowCheck.LLBCA

theorem RawRefine.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (hinv : LLBC.SimInv D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (h : RawRefine D Δ Γ Ω Ω') :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧
      RefinementSimulation.State D Δ Ω' :=
  RefinementSimulation.refine_transfer h hinv hEnv

end BorrowCheck.LLBCA

end
