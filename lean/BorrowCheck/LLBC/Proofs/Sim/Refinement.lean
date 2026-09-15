module

public import BorrowCheck.LLBC.Proofs.Sim.Reorganization
public import BorrowCheck.LLBC.Proofs.Sim.RefinementPreservation

@[expose] public section

namespace BorrowCheck.LLBC

/-- A property of runtime shared-borrow annotations, not of types nested in
    layout metadata. It includes values in anonymous bindings and outer frames. -/
def Value.SharedBorrowTypes (P : BC.Value → Prop) : Value → Prop
  | .shrBorrow _ _ τ => P τ
  | .box v | .mutBorrow _ v | .shrLoan _ v | .cyclicMutBorrow _ _ v =>
      v.SharedBorrowTypes P
  | .tuple vs | .adt _ _ _ vs => ∀ v ∈ vs, v.SharedBorrowTypes P
  | .lit _ | .bot _ | .mutLoan _ _ | .cyclicMutLoan _ _ => True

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
  | cyclicMutBorrow he hp hr ih =>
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
  | cyclicMutBorrow he hp ho hw ih =>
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
  | cyclicMutBorrow hr hl hd hw hw' =>
      have hv := hr.sharedBorrowTypes hΩ
      simp only [Value.SharedBorrowTypes] at hv
      exact hw'.sharedBorrowTypes
        (hw.sharedBorrowTypes hΩ (by simp [Value.SharedBorrowTypes])) hv

end BorrowCheck.LLBC

namespace BorrowCheck.LLBCA.RefinementSimulation

structure RawValueResult (D : BC.DeclCtx) (Δ : TyVarCtx)
    (v v' : Value) (w : LLBC.Value) : Prop where
  related : ToLLBC D Δ v' w
  memory : v'.MemoryWf D Δ
  cyclic : v'.CyclicBaseShape
  compatible : BC.Compat D v.toBC v'.toBC

private theorem finish {D : BC.DeclCtx} {Δ : TyVarCtx} {v v' : Value} {w : LLBC.Value}
    (hD : D.WellFormed) (hm : v.MemoryWf D Δ) (hr : ToLLBC D Δ v w)
    (hr' : ToLLBC D Δ v' w) (hc : BC.Compat D v.toBC v'.toBC)
    (hp : v'.CyclicBaseShape) (ha : v'.AnnotationsWf D Δ.toBC)
    (ht : v'.CtorWf D Δ.toBC)
    (hs : ∀ {ℓ P α₀ τ₀ α τ}, v' = .shrBorrow ℓ P α₀ τ₀ α τ →
      τ₀.WellFormed D Δ.toBC ∧ BC.Compat D τ₀ τ)
    (hchildren : ∀ {e u}, v'.childAt e = some u → u.MemoryWf D Δ) :
    RawValueResult D Δ v v' w := by
  have hw := (BC.Compat.wellFormed_iff hD hc).mp hm.root.layout.bcWf
  exact ⟨hr', Value.MemoryWf.of_shape_layout hD hc.toShape hm hr hr' rfl
    hw ha ht hs hchildren, hp, hc⟩

private theorem mutLoan_compat {D : BC.DeclCtx} {α : Option Lifetime} {τ τ' : BC.Value}
    (h : BC.Compat D τ τ') :
    BC.Compat D (.mutLoan α τ) (.mutLoan α τ') :=
  (BC.Compat.mutLoan rfl h).trans (BC.Compat.mutLoan rfl (.refl rfl)).symm

private theorem shrLoan_compat {D : BC.DeclCtx} {α : Option Lifetime} {τ τ' : BC.Value}
    (h : BC.Compat D τ τ') :
    BC.Compat D (.shrLoan α τ) (.shrLoan α τ') :=
  (BC.Compat.shrLoan rfl h).trans (BC.Compat.shrLoan rfl (.refl rfl)).symm

private theorem annotation_transport {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ τ' τ_l : BC.Value} (hD : D.WellFormed) (hw : τ.WellFormed D Δ.toBC)
    (hc : BC.Compat D τ τ') (hr : BC.Compat D (τ.subst Δ.layoutSubst) τ_l) :
    BC.Compat D (τ'.subst Δ.layoutSubst) τ_l :=
  (Call.compat_subst hD hw.arityOk hc).symm.trans hr

mutual

theorem raw_value {D : BC.DeclCtx} {Δ : TyVarCtx} {v v' : Value} {w : LLBC.Value}
    (h : RawCyclicRepr D v v') (hD : D.WellFormed)
    (hm : v.MemoryWf D Δ) (hp : v.CyclicBaseShape) (hr : ToLLBC D Δ v w) :
    RawValueResult D Δ v v' w := by
  have hold := hr
  cases v with
  | lit lv =>
      have he := h.invert
      dsimp at he
      subst v'
      exact ⟨hr, hm, hp, .refl rfl⟩
  | mutLoan vis ℓ α₀ α τ ts =>
      have he := h.invert
      dsimp at he
      subst v'
      exact ⟨hr, hm, hp, .refl rfl⟩
  | var a v =>
      obtain ⟨v', rfl, hchild⟩ := h.invert
      rw [ToLLBC.cases_iff] at hr
      have hs : Read (.var a v) [.var] v := .var rfl rfl (.base rfl rfl)
      have r := raw_value hchild hD (hm.read hs) (hp.read hs) hr
      apply finish hD hm hold (.var rfl r.related) (.refl (by simp [Value.toBC]))
      · simpa only [Value.CyclicBaseShape] using r.cyclic
      · simpa only [Value.AnnotationsWf] using r.memory.root.annotations
      · simp [Value.CtorWf]
      · intro ℓ P α₀ τ₀ α τ he; cases he
      · intro e u hg
        have he : u = v' := by unfold Value.childAt at hg; grind
        subst u; exact r.memory
  | tuple vs =>
      obtain ⟨vs', rfl, hfields⟩ := h.invert
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨ws, rfl, hr⟩ := hr
      have hmem : ∀ v ∈ vs, v.MemoryWf D Δ := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        exact hm.read (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
      have hcyc : ∀ v ∈ vs, v.CyclicBaseShape := by
        simpa only [Value.CyclicBaseShape] using hp
      obtain ⟨hr', hm', hp', hc⟩ := raw_list hfields hD hmem hcyc hr
      have hr'v : ToLLBC D Δ (.tuple vs') (.tuple ws) := by
        rw [ToLLBC.cases_iff]
        exact ⟨ws, rfl, hr'⟩
      apply finish hD hm hold hr'v
      · simp only [Value.toBC]
        exact .tuple rfl rfl hc.length_eq
          (fun i hi => hc.get hi (by simpa only [← hc.length_eq] using hi))
      · simpa only [Value.CyclicBaseShape] using hp'
      · simp only [Value.AnnotationsWf]
        exact fun v hv => (hm' v hv).root.annotations
      · simp [Value.CtorWf]
      · intro ℓ P α₀ τ₀ α τ he; cases he
      · intro e u hg
        have hu : u ∈ vs' := by unfold Value.childAt at hg; grind
        exact hm' u hu
  | box v =>
      obtain ⟨v', rfl, hchild⟩ := h.invert
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨w, rfl, hr⟩ := hr
      have hs : Read (.box v) [.deref] v := .derefBox rfl rfl (.base rfl rfl)
      have r := raw_value hchild hD (hm.read hs) (hp.read hs) hr
      apply finish hD hm hold (.box rfl r.related rfl)
      · simpa only [Value.toBC] using BC.Compat.box rfl rfl r.compatible
      · simpa only [Value.CyclicBaseShape] using r.cyclic
      · simpa only [Value.AnnotationsWf] using r.memory.root.annotations
      · simp [Value.CtorWf]
      · intro ℓ P α₀ τ₀ α τ he; cases he
      · intro e u hg
        have he : u = v' := by unfold Value.childAt at hg; grind
        subst u; exact r.memory
  | mutBorrow ℓ α₀ α τ v =>
      obtain ⟨v', rfl, hchild⟩ := h.invert
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨w, rfl, hr⟩ := hr
      have hs : Read (.mutBorrow ℓ α₀ α τ v) [.deref] v :=
        .derefMutBorrow rfl rfl (.base rfl rfl)
      have r := raw_value hchild hD (hm.read hs) (hp.read hs) hr
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      apply finish hD hm hold (.mutBorrow rfl r.related rfl)
      · simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.refl rfl) r.compatible
      · simpa only [Value.CyclicBaseShape] using r.cyclic
      · simpa only [Value.AnnotationsWf] using And.intro ha.1 r.memory.root.annotations
      · simp [Value.CtorWf]
      · intro ℓ P α₀ τ₀ α τ he; cases he
      · intro e u hg
        have he : u = v' := by unfold Value.childAt at hg; grind
        subst u; exact r.memory
  | cyclicMutBorrow ℓ α tp tc v =>
      obtain ⟨v', rfl, hchild⟩ := h.invert
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_l, w, rfl, hAnn, hr⟩ := hr
      have hs : Read (.cyclicMutBorrow ℓ α tp tc v) [.cycle] v :=
        .cyclicMutBorrow rfl rfl (.base rfl rfl)
      have r := raw_value hchild hD (hm.read hs) (hp.read hs) hr
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      apply finish hD hm hold (.cyclicMutBorrow rfl hAnn r.related rfl)
        (.refl (by simp [Value.toBC]))
      · simpa only [Value.CyclicBaseShape] using r.cyclic
      · simpa only [Value.AnnotationsWf] using
          And.intro ha.1 (And.intro ha.2.1 r.memory.root.annotations)
      · simp [Value.CtorWf]
      · intro ℓ P α₀ τ₀ α τ he; cases he
      · intro e u hg
        have he : u = v' := by unfold Value.childAt at hg; grind
        subst u; exact r.memory
  | virtualMutLoan α₀ α v τ ts =>
      obtain ⟨v', rfl, hchild⟩ := h.invert
      rw [ToLLBC.cases_iff] at hr
      have hs : Read (.virtualMutLoan α₀ α v τ ts) [.loan] v :=
        .virtualMutLoan rfl rfl (.base rfl rfl)
      have r := raw_value hchild hD (hm.read hs) (hp.read hs) hr
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      apply finish hD hm hold (.virtualMutLoan rfl r.related)
        (.refl (by simp [Value.toBC]))
      · simpa only [Value.CyclicBaseShape] using r.cyclic
      · simpa only [Value.AnnotationsWf] using And.intro r.memory.root.annotations ha.2
      · simp [Value.CtorWf]
      · intro ℓ P α₀ τ₀ α τ he; cases he
      · intro e u hg
        have he : u = v' := by unfold Value.childAt at hg; grind
        subst u; exact r.memory
  | fakeMutLoan α v =>
      obtain ⟨v', rfl, hchild⟩ := h.invert
      rw [ToLLBC.cases_iff] at hr
      have hs : Read (.fakeMutLoan α v) [.loan] v :=
        .fakeMutLoan rfl rfl (.base rfl rfl)
      have r := raw_value hchild hD (hm.read hs) (hp.read hs) hr
      apply finish hD hm hold (.fakeMutLoan rfl r.related)
      · simpa only [Value.toBC] using mutLoan_compat (α := α) r.compatible
      · simpa only [Value.CyclicBaseShape] using r.cyclic
      · simpa only [Value.AnnotationsWf] using r.memory.root.annotations
      · simp [Value.CtorWf]
      · intro ℓ P α₀ τ₀ α τ he; cases he
      · intro e u hg
        have he : u = v' := by unfold Value.childAt at hg; grind
        subst u; exact r.memory
  | shrLoan vis ℓ α v =>
      obtain ⟨v', rfl, hchild⟩ := h.invert
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨w, rfl, hr⟩ := hr
      have hs : Read (.shrLoan vis ℓ α v) [.loan] v :=
        .shrLoan rfl rfl (.base rfl rfl)
      have r := raw_value hchild hD (hm.read hs) (hp.read hs) hr
      apply finish hD hm hold (.shrLoan rfl r.related rfl)
      · cases vis with
        | false => simpa only [Value.toBC] using r.compatible
        | true => simpa only [Value.toBC] using shrLoan_compat (α := α) r.compatible
      · simpa only [Value.CyclicBaseShape] using r.cyclic
      · simpa only [Value.AnnotationsWf] using r.memory.root.annotations
      · simp [Value.CtorWf]
      · intro ℓ P α₀ τ₀ α τ he; cases he
      · intro e u hg
        have he : u = v' := by unfold Value.childAt at hg; grind
        subst u; exact r.memory
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      obtain ⟨τ', rfl, hc⟩ := h.invert
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_l, rfl, hAnn⟩ := hr
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      have hw' := (BC.Compat.wellFormed_iff hD hc).mp ha.2
      have hc' := annotation_transport hD ha.2 hc hAnn
      apply finish hD hm hold (.shrBorrow rfl hc' rfl)
      · simpa only [Value.toBC] using BC.Compat.shrBorrow rfl rfl hc
      · simp [Value.CyclicBaseShape]
      · simpa only [Value.AnnotationsWf] using And.intro ha.1 hw'
      · simp [Value.CtorWf]
      · intro k Q β₀ σ₀ β σ he
        cases he
        exact ⟨ha.1, (hm.root.layout.copyView rfl).2.trans hc⟩
      · intro e u hg; simp [Value.childAt] at hg
  | deadMutBorrow α tp tc ov =>
      obtain ⟨ov', rfl, hchild⟩ := h.invert
      cases ov with
      | none =>
          cases ov' with
          | none => exact ⟨hr, hm, hp, .refl rfl⟩
          | some v' => cases hchild
      | some v =>
          cases ov' with
          | none => cases hchild
          | some v' =>
              rw [ToLLBC.cases_iff] at hr
              have hs : Read (.deadMutBorrow α tp tc (some v)) [.bot] v :=
                .deadMutBorrow rfl rfl (.base rfl rfl)
              have r := raw_value hchild hD (hm.read hs) (hp.read hs) hr
              have ha := hm.root.annotations
              simp only [Value.AnnotationsWf] at ha
              apply finish hD hm hold (.deadMutBorrowSome rfl r.related)
                (.refl (by simp [Value.toBC]))
              · simp only [Value.CyclicBaseShape]
                intro u hu; cases hu; exact r.cyclic
              · simp only [Value.AnnotationsWf]
                exact ⟨ha.1, ha.2.1, fun u hu => Option.some.inj hu ▸ r.memory.root.annotations⟩
              · simp [Value.CtorWf]
              · intro ℓ P α₀ τ₀ α τ he; cases he
              · intro e u hg
                have he : u = v' := by unfold Value.childAt at hg; grind
                subst u; exact r.memory
  | deadShrBorrow α τ ov =>
      obtain ⟨ov', rfl, hchild⟩ := h.invert
      cases ov with
      | none =>
          cases ov' with
          | none => exact ⟨hr, hm, hp, .refl rfl⟩
          | some v' => cases hchild
      | some v =>
          cases ov' with
          | none => cases hchild
          | some v' =>
              rw [ToLLBC.cases_iff] at hr
              have hs : Read (.deadShrBorrow α τ (some v)) [.bot] v :=
                .deadShrBorrow rfl rfl (.base rfl rfl)
              have r := raw_value hchild hD (hm.read hs) (hp.read hs) hr
              have ha := hm.root.annotations
              simp only [Value.AnnotationsWf] at ha
              apply finish hD hm hold (.deadShrBorrowSome rfl r.related)
                (.refl (by simp [Value.toBC]))
              · simp only [Value.CyclicBaseShape]
                intro u hu; cases hu; exact r.cyclic
              · simp only [Value.AnnotationsWf]
                exact ⟨ha.1, fun u hu => Option.some.inj hu ▸ r.memory.root.annotations⟩
              · simp [Value.CtorWf]
              · intro ℓ P α₀ τ₀ α τ he; cases he
              · intro e u hg
                have he : u = v' := by unfold Value.childAt at hg; grind
                subst u; exact r.memory
  | bot ov τ =>
      obtain ⟨ov', rfl, hchild⟩ := h.invert
      cases ov with
      | none =>
          cases ov' with
          | none => exact ⟨hr, hm, hp, .refl rfl⟩
          | some v' => cases hchild
      | some v =>
          cases ov' with
          | none => cases hchild
          | some v' =>
              rw [ToLLBC.cases_iff] at hr
              have hs : Read (.bot (some v) τ) [.bot] v := .bot rfl rfl (.base rfl rfl)
              have r := raw_value hchild hD (hm.read hs) (hp.read hs) hr
              have ha := hm.root.annotations
              simp only [Value.AnnotationsWf] at ha
              apply finish hD hm hold (.botSome rfl r.related)
                (.refl (by simp [Value.toBC]))
              · simp only [Value.CyclicBaseShape]
                intro u hu; cases hu; exact r.cyclic
              · simp only [Value.AnnotationsWf]
                exact ⟨ha.1, fun u hu => Option.some.inj hu ▸ r.memory.root.annotations⟩
              · simp [Value.CtorWf]
              · intro ℓ P α₀ τ₀ α τ he; cases he
              · intro e u hg
                have he : u = v' := by unfold Value.childAt at hg; grind
                subst u; exact r.memory
  | adt T tag cons αs ts vs =>
      obtain ⟨cons', vs', rfl, hflag, hfields⟩ := h.invert
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨ts_l, ws, rfl, hAnn, hr⟩ := hr
      have hmem : ∀ v ∈ vs, v.MemoryWf D Δ := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        exact hm.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
      have hcyc : ∀ v ∈ vs, v.CyclicBaseShape := by
        simpa only [Value.CyclicBaseShape] using hp
      obtain ⟨hr', hm', hp', hc⟩ := raw_list hfields hD hmem hcyc hr
      obtain ⟨n, htag, hctor⟩ := hm.root.ctor rfl
      have hctor' := cons_wf_transport hD hctor (BC.Compat.refl rfl) hc
      have hw' : (Value.adt T tag cons' αs ts vs').toBC.WellFormed D Δ.toBC := by
        cases cons' with
        | false =>
            simpa only [Value.toBC] using (BC.Value.WellFormed.cons_iff.mp hctor').1
        | true => simpa only [htag, Value.toBC] using hctor'
      have hshape :
          (Value.adt T tag cons αs ts vs).toBC.shape =
          (Value.adt T tag cons' αs ts vs').toBC.shape := by
        cases cons with
        | false => cases cons' with
          | false => simp [Value.toBC]
          | true => simp [htag, Value.toBC, BC.Value.shape]
        | true => cases cons' with
          | false => simp [htag, Value.toBC, BC.Value.shape]
          | true => simp [htag, Value.toBC, BC.Value.shape]
      have hrel : ToLLBC D Δ (.adt T tag cons' αs ts vs') (.adt T tag ts_l ws) := by
        rw [ToLLBC.cases_iff]
        exact ⟨ts_l, ws, rfl, hAnn, hr'⟩
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      apply finish hD hm hold hrel (BC.Compat.ofShape hm.root.layout.bcWf hw' hshape)
      · simpa only [Value.CyclicBaseShape] using hp'
      · simp only [Value.AnnotationsWf]
        exact ⟨ha.1, fun v hv => (hm' v hv).root.annotations⟩
      · intro U tag' cons'' βs us vals he
        cases he
        exact ⟨n, htag, hctor'⟩
      · intro ℓ P α₀ τ₀ α τ he; cases he
      · intro e u hg
        have hu : u ∈ vs' := by unfold Value.childAt at hg; grind
        exact hm' u hu
  | cyclicMutLoan vis ℓ α τ ts =>
      obtain ⟨τ', ts', rfl, hc, hts⟩ := h.invert
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_l, rfl, hAnn⟩ := hr
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      have hwbase := (BC.Compat.wellFormed_iff hD hc).mp ha.1
      have hwts : ∀ σ ∈ ts', σ.WellFormed D Δ.toBC :=
        fun σ hσ => (BC.Compat.wellFormed_iff hD (hts σ hσ)).mp hwbase
      have hlast : BC.Compat D τ' (latestFuture τ' ts') := by
        rcases List.mem_cons.mp (latestFuture_mem τ' ts') with he | hmem
        · rw [he]; exact .refl rfl
        · exact hts _ hmem
      have hp' : (Value.cyclicMutLoan vis ℓ α τ' ts').CyclicBaseShape := by
        simpa only [Value.CyclicBaseShape] using hlast.toShape.symm
      have hshape : (Value.cyclicMutLoan vis ℓ α τ ts).toBC.shape =
          (Value.cyclicMutLoan vis ℓ α τ' ts').toBC.shape := by
        simp only [Value.CyclicBaseShape] at hp
        cases vis with
        | false => simpa only [Value.toBC] using hp.trans (hc.toShape.trans hlast.toShape)
        | true =>
            simpa only [Value.toBC, BC.Value.shape] using hp.trans (hc.toShape.trans hlast.toShape)
      have hw' : (Value.cyclicMutLoan vis ℓ α τ' ts').toBC.WellFormed D Δ.toBC := by
        have hf := BC.Value.WellFormed.latestFuture hwbase hwts
        cases vis with
        | false => simpa only [Value.toBC] using hf
        | true => simpa only [Value.toBC, BC.Value.WellFormed] using hf
      apply finish hD hm hold
        (.cyclicMutLoan rfl (annotation_transport hD ha.1 hc hAnn) rfl)
        (BC.Compat.ofShape hm.root.layout.bcWf hw' hshape) hp'
      · simpa only [Value.AnnotationsWf] using And.intro hwbase hwts
      · simp [Value.CtorWf]
      · intro ℓ P α₀ τ₀ α τ he; cases he
      · intro e u hg; simp [Value.childAt] at hg
termination_by sizeOf v

theorem raw_list {D : BC.DeclCtx} {Δ : TyVarCtx} {vs vs' : List Value}
    {ws : List LLBC.Value} (h : RawCyclicReprList D vs vs') (hD : D.WellFormed)
    (hm : ∀ v ∈ vs, v.MemoryWf D Δ) (hp : ∀ v ∈ vs, v.CyclicBaseShape)
    (hr : List.Forall₂ (ToLLBC D Δ) vs ws) :
    List.Forall₂ (ToLLBC D Δ) vs' ws ∧
      (∀ v ∈ vs', v.MemoryWf D Δ) ∧ (∀ v ∈ vs', v.CyclicBaseShape) ∧
      List.Forall₂ (BC.Compat D) (vs.map Value.toBC) (vs'.map Value.toBC) := by
  cases vs with
  | nil =>
      cases vs' with
      | nil =>
          cases hr
          exact ⟨.nil, by simp, by simp, .nil⟩
      | cons v vs => cases h
  | cons v vs =>
      cases vs' with
      | nil => cases h
      | cons v' vs' =>
          cases hr with
          | cons hr hrs =>
              have r := raw_value h.1 hD (hm v (by simp)) (hp v (by simp)) hr
              obtain ⟨hr', hm', hp', hc'⟩ :=
                raw_list h.2 hD (fun u hu => hm u (by simp [hu]))
                  (fun u hu => hp u (by simp [hu])) hrs
              refine ⟨.cons r.related hr', ?_, ?_, .cons r.compatible hc'⟩
              · intro u hu
                rcases List.mem_cons.mp hu with rfl | hu
                · exact r.memory
                · exact hm' u hu
              · intro u hu
                rcases List.mem_cons.mp hu with rfl | hu
                · exact r.cyclic
                · exact hp' u hu
termination_by sizeOf vs

end

structure State (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) : Prop where
  memory : ReorgMemory D Δ Ω
  cyclic : ∀ {π v}, EnvRead Ω π v → v.CyclicBaseShape

theorem State.of_simInv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : LLBC.SimInv D Δ Γ Ω) : State D Δ Ω := by
  refine ⟨ReorgMemory.of_simInv h, ?_⟩
  intro π v hr
  obtain ⟨Α, hw⟩ := h.toWellFormed.readValue hr
  exact hw.cyclicBaseShape

theorem State.write {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value} (h : State D Δ Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hm : new.MemoryWf D Δ) (hp : new.CyclicBaseShape)
    (hc : BC.Compat D old.toBC new.toBC) : State D Δ Ω' := by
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
        new.MemoryWf D Δ ∧ new.CyclicBaseShape ∧ BC.Compat D old.toBC new.toBC) :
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

theorem initial_value {D : BC.DeclCtx} {Δ : TyVarCtx}
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ τ'₀ τ : BC.Value}
    {α : Option Lifetime} {w : LLBC.Value}
    (hD : D.WellFormed)
    (hm : (Value.shrBorrow ℓ P α₀ τ₀ α τ).MemoryWf D Δ)
    (hc : BC.Compat D τ₀ τ'₀)
    (hr : ToLLBC D Δ (.shrBorrow ℓ P α₀ τ₀ α τ) w) :
    RawValueResult D Δ (.shrBorrow ℓ P α₀ τ₀ α τ)
      (.shrBorrow ℓ P α₀ τ'₀ α τ) w := by
  have hold := hr
  rw [ToLLBC.cases_iff] at hr
  obtain ⟨τ_l, rfl, hAnn⟩ := hr
  have ha := hm.root.annotations
  simp only [Value.AnnotationsWf] at ha
  have hw₀ := (BC.Compat.wellFormed_iff hD hc).mp ha.1
  apply finish hD hm hold (.shrBorrow rfl hAnn rfl)
    (.refl (by simp only [Value.toBC]))
  · simp [Value.CyclicBaseShape]
  · simpa only [Value.AnnotationsWf] using And.intro hw₀ ha.2
  · simp [Value.CtorWf]
  · intro k Q β₀ σ₀ β σ he
    cases he
    exact ⟨hw₀, hc.symm.trans (hm.root.layout.copyView rfl).2⟩
  · intro e u hg
    simp [Value.childAt] at hg

theorem direct_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (h : RawDirectRefine D Δ Γ Ω Ω') (hs : State D Δ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ State D Δ Ω' := by
  cases h with
  | @physical i v v' hlook hsub hwrite =>
      have hr : EnvRead Ω ⟨i, []⟩ v := .base hlook (.base rfl rfl)
      apply write_transfer hs hEnv hr hwrite
      intro w hv
      obtain ⟨w', hv', hc, hm'⟩ :=
        SubtypingSimulation.subtype_value hsub hs.memory.declsWf (hs.memory.read hr) hv
      have hp' := hsub.cyclicBaseShape (hs.cyclic hr)
      have hbc := BC.Compat.ofShape (hs.memory.read hr).root.layout.bcWf
        hm'.root.layout.bcWf hsub.toBC_shape
      exact ⟨w', hv', hc, hm', hp', hbc⟩
  | @initial i v v' Pi ℓ P α₀ τ₀ τ'₀ τ α hlook hread hc hwrite henv =>
      have hr : EnvRead Ω ⟨i, Pi⟩ (.shrBorrow ℓ P α₀ τ₀ α τ) :=
        .base hlook hread
      have he : Ω' = Ω.update i v' := henv.det (.base hlook (.base rfl rfl) rfl)
      have hw : EnvWrite Ω ⟨i, Pi⟩ (.shrBorrow ℓ P α₀ τ'₀ α τ) Ω' := by
        rw [he]
        exact .base hlook hwrite rfl
      apply write_transfer hs hEnv hr hw
      intro w hv
      have r := initial_value hs.memory.declsWf (hs.memory.read hr) hc hv
      exact ⟨w, r.related, SubtypingSimulation.ValueChange.refl D Ω.loanSet w,
        r.memory, r.cyclic, r.compatible⟩
  | @current i v v' Pi ℓ P α₀ τ₀ τ τ' α hlook hread hc hwrite henv =>
      have hr : EnvRead Ω ⟨i, Pi⟩ (.shrBorrow ℓ P α₀ τ₀ α τ) :=
        .base hlook hread
      have he : Ω' = Ω.update i v' := henv.det (.base hlook (.base rfl rfl) rfl)
      have hw : EnvWrite Ω ⟨i, Pi⟩ (.shrBorrow ℓ P α₀ τ₀ α τ') Ω' := by
        rw [he]
        exact .base hlook hwrite rfl
      have hrepr : RawCyclicRepr D (.shrBorrow ℓ P α₀ τ₀ α τ)
          (.shrBorrow ℓ P α₀ τ₀ α τ') := by
        simpa [RawCyclicRepr] using hc
      apply write_transfer hs hEnv hr hw
      intro w hv
      have r := raw_value hrepr hs.memory.declsWf (hs.memory.read hr) (hs.cyclic hr) hv
      exact ⟨w, r.related, SubtypingSimulation.ValueChange.refl D Ω.loanSet w,
        r.memory, r.cyclic, r.compatible⟩
  | @cyclic i v v' hlook hrepr hwrite =>
      have hr : EnvRead Ω ⟨i, []⟩ v := .base hlook (.base rfl rfl)
      apply write_transfer hs hEnv hr hwrite
      intro w hv
      have r := raw_value hrepr hs.memory.declsWf (hs.memory.read hr) (hs.cyclic hr) hv
      exact ⟨w, r.related, SubtypingSimulation.ValueChange.refl D Ω.loanSet w,
        r.memory, r.cyclic, r.compatible⟩

theorem refine_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (h : RawRefine D Δ Γ Ω Ω') (hs : State D Δ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ State D Δ Ω' := by
  induction h generalizing Ω_l with
  | refl he =>
      subst he
      exact ⟨Ω_l, .refl rfl, hEnv, hs⟩
  | step hd ht ih =>
      obtain ⟨Ω₁_l, hr₁, hEnv₁, hs₁⟩ := direct_transfer hd hs hEnv
      obtain ⟨Ω'_l, hr₂, hEnv', hs'⟩ := ih hs₁ hEnv₁
      exact ⟨Ω'_l, hr₁.trans hr₂, hEnv', hs'⟩

end BorrowCheck.LLBCA.RefinementSimulation

namespace BorrowCheck.LLBCA

theorem RawRefine.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (hinv : LLBC.SimInv D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (h : RawRefine D Δ Γ Ω Ω') :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧
      RefinementSimulation.State D Δ Ω' :=
  RefinementSimulation.refine_transfer h (RefinementSimulation.State.of_simInv hinv) hEnv

end BorrowCheck.LLBCA

end
