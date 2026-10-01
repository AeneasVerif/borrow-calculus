module

public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.LLBC.Proofs.Sim.OperandPreservation

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only well-formedness of stored BC annotations, independent of runtime lifetimes. -/
def Value.AnnotationsWf (D : BC.DeclCtx) (δ : BC.TyVarCtx) : Value → Prop
  | .symbolic _ _ => True
  | .ifThenElse _ _ v τ => v.AnnotationsWf D δ ∧ τ.WellFormed D δ
  | .lit _ => True
  | .var _ v | .fakeMutLoan _ v | .shrLoan _ _ _ v | .box v => v.AnnotationsWf D δ
  | .tuple vs => ∀ v ∈ vs, v.AnnotationsWf D δ
  | .mutLoan _ _ _ _ τ ts | .cyclicMutLoan _ _ _ τ ts =>
      τ.WellFormed D δ ∧ ∀ τ' ∈ ts, τ'.WellFormed D δ
  | .mutBorrow _ _ _ τ v => τ.WellFormed D δ ∧ v.AnnotationsWf D δ
  | .deadMutBorrow _ τ_p τ_c ov =>
      τ_p.WellFormed D δ ∧ τ_c.WellFormed D δ ∧
        ∀ v, ov = some v → v.AnnotationsWf D δ
  | .cyclicMutBorrow _ _ τ_p τ_c v =>
      τ_p.WellFormed D δ ∧ τ_c.WellFormed D δ ∧ v.AnnotationsWf D δ
  | .virtualMutLoan _ _ v τ ts =>
      v.AnnotationsWf D δ ∧ τ.WellFormed D δ ∧ ∀ τ' ∈ ts, τ'.WellFormed D δ
  | .resBorrow _ _ _ _ p ts _ _ f | .cyclicResBorrow _ _ _ f p ts =>
      p.WellFormed D δ ∧ f.WellFormed D δ ∧ ∀ t ∈ ts, t.WellFormed D δ
  | .activatedResBorrow _ p _ f v =>
      p.WellFormed D δ ∧ f.WellFormed D δ ∧ v.AnnotationsWf D δ
  | .resLoan _ _ _ _ p v _ _ _ f ts =>
      p.WellFormed D δ ∧ f.WellFormed D δ ∧
        (∀ t ∈ ts, t.WellFormed D δ) ∧ v.AnnotationsWf D δ
  | .activatedResLoan _ p c _ f v =>
      p.WellFormed D δ ∧ c.WellFormed D δ ∧ f.WellFormed D δ ∧ v.AnnotationsWf D δ
  | .cyclicResLoan _ _ _ _ f ts v =>
      f.WellFormed D δ ∧ (∀ t ∈ ts, t.WellFormed D δ) ∧ v.AnnotationsWf D δ
  | .shrBorrow _ _ _ τ₀ _ τ => τ₀.WellFormed D δ ∧ τ.WellFormed D δ
  | .deadShrBorrow _ τ ov | .bot ov τ =>
      τ.WellFormed D δ ∧ ∀ v, ov = some v → v.AnnotationsWf D δ
  | .adt _ _ _ _ ts vs =>
      (∀ τ ∈ ts, τ.WellFormed D δ) ∧ ∀ v ∈ vs, v.AnnotationsWf D δ
termination_by v => sizeOf v

theorem Value.WellFormed.annotationsWf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) : v.AnnotationsWf D Δ.toBC := by
  cases v with
  | symbolic => simp only [Value.AnnotationsWf]
  | ifThenElse s b child other =>
      simp only [Value.AnnotationsWf]
      exact ⟨Value.WellFormed.annotationsWf h.1, h.2.1⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f =>
      obtain ⟨hle, hβ, hαβ, hres, hs, hpf, hp, hf, hts⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, hts⟩
  | cyclicResBorrow ℓ β₀ β f p ts =>
      obtain ⟨hle, hfp, hs, hf, hp, hts⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, hts⟩
  | activatedResBorrow α p β f v =>
      obtain ⟨hmeta, hwv, ht⟩ := h
      obtain ⟨hpf, hp, hf⟩ := BC.Value.WellFormed.resBorrow_iff.mp hmeta
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, hwv.annotationsWf⟩
  | resLoan res ℓ α₀ α p v vis β₀ β f ts =>
      obtain ⟨hle, hβ, hαβ, hwv, hcp, hpf, hs, hhidden, hvis, hp, hf, hts⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, hts, hwv.annotationsWf⟩
  | activatedResLoan α p c β f v =>
      obtain ⟨hd, hmeta, hwv, ht⟩ := h
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := BC.Value.WellFormed.resLoan_iff.mp hmeta
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hc, hf, hwv.annotationsWf⟩
  | cyclicResLoan vis ℓ β₀ β f ts v =>
      obtain ⟨hle, hhidden, hs, hwv, hforget, hf, hts⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hf, hts, hwv.annotationsWf⟩
  | lit lv => simp [Value.AnnotationsWf]
  | var a v =>
      obtain ⟨τ, hlookup, hw, htype, hfrozen, hτ, hforget⟩ := h
      simp only [Value.AnnotationsWf]
      exact hw.annotationsWf
  | tuple vs =>
      simp only [Value.AnnotationsWf]
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact (Values.WellFormed.get h i hi).annotationsWf
  | mutLoan vis ℓ α₀ α τ ts =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  | mutBorrow ℓ α₀ α τ v =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.2.2, h.2.2.1.annotationsWf⟩
  | deadMutBorrow α τ_p τ_c ov =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.2.2.1, h.2.2.2, fun v he => by cases he⟩
      | some v =>
          obtain ⟨hc, hd, ht, hf, hw, hp, hcur⟩ := h
          simp only [Value.AnnotationsWf]
          exact ⟨hp, hcur, fun u he => Option.some.inj he ▸ hw.annotationsWf⟩
  | cyclicMutLoan vis ℓ α τ ts =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.2.1, h.2.2.2⟩
  | cyclicMutBorrow ℓ β τ_p τ_c v =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1.annotationsWf⟩
  | virtualMutLoan α₀ α v τ ts =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.1.annotationsWf, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  | fakeMutLoan α v =>
      simp only [Value.WellFormed] at h
      simp only [Value.AnnotationsWf]
      exact h.annotationsWf
  | shrLoan vis ℓ α v =>
      simp only [Value.AnnotationsWf]
      exact h.2.annotationsWf
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.2.1, h.2.2.2⟩
  | deadShrBorrow α τ ov =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.2, fun v he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.2.2.2.2, fun u he => Option.some.inj he ▸ h.2.2.2.1.annotationsWf⟩
  | box v =>
      simp only [Value.WellFormed] at h
      simp only [Value.AnnotationsWf]
      exact h.annotationsWf
  | adt T tag cons αs ts vs =>
      have hargs := h.2.2
      simp only [Value.AnnotationsWf]
      refine ⟨hargs, ?_⟩
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact (Values.WellFormed.get h.2.1 i hi).annotationsWf
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf]
          exact ⟨h, fun v he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.2.2.2, fun u he => Option.some.inj he ▸ h.2.2.1.annotationsWf⟩
termination_by sizeOf v

theorem Value.WeakWellFormed.annotationsWf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} (h : v.WeakWellFormed D Δ) : v.AnnotationsWf D Δ.toBC := by
  cases v with
  | symbolic => simp only [Value.AnnotationsWf]
  | ifThenElse s b child other =>
      simp only [Value.AnnotationsWf]
      exact ⟨Value.WeakWellFormed.annotationsWf h.1, h.2.1⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f =>
      obtain ⟨hpf, hp, hf, hs⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, fun t ht => (hs t ht).1⟩
  | cyclicResBorrow ℓ β₀ β f p ts =>
      obtain ⟨hfp, hf, hp, hs⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, fun t ht => (hs t ht).1⟩
  | activatedResBorrow α p β f v =>
      obtain ⟨hmeta, hwv, ht⟩ := h
      obtain ⟨hpf, hp, hf⟩ := BC.Value.WellFormed.resBorrow_iff.mp hmeta
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, hwv.annotationsWf⟩
  | resLoan res ℓ α₀ α p v vis β₀ β f ts =>
      obtain ⟨hwv, hcp, hpf, hp, hf, hs⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, (fun t ht => (hs t ht).1), hwv.annotationsWf⟩
  | activatedResLoan α p c β f v =>
      obtain ⟨hmeta, hwv, ht⟩ := h
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := BC.Value.WellFormed.resLoan_iff.mp hmeta
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hc, hf, hwv.annotationsWf⟩
  | cyclicResLoan vis ℓ β₀ β f ts v =>
      obtain ⟨hwv, hf, hs⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hf, (fun t ht => (hs t ht).1), hwv.annotationsWf⟩
  | lit lv => simp only [Value.AnnotationsWf]
  | var a v =>
      obtain ⟨τ, hl, ht, hc, hv⟩ := h
      simp only [Value.AnnotationsWf]
      exact hv.annotationsWf
  | tuple vs =>
      simp only [Value.AnnotationsWf]
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact (Values.WeakWellFormed.get h (List.getElem?_eq_getElem hi)).annotationsWf
  | mutLoan vis ℓ α₀ α τ ts | cyclicMutLoan vis ℓ α τ ts =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.1, fun t ht => (h.2 t ht).1⟩
  | mutBorrow ℓ α₀ α τ v =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.2, h.2.1.annotationsWf⟩
  | deadMutBorrow α tp tc ov =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.2.1, h.2.2, fun v he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.2.2.2.1, h.2.2.2.2,
            fun u he => Option.some.inj he ▸ h.2.2.1.annotationsWf⟩
  | cyclicMutBorrow ℓ α tp tc v =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.2.2.1, h.2.2.2.2, h.2.2.1.annotationsWf⟩
  | virtualMutLoan α₀ α v τ ts =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.1.annotationsWf, h.2.2.1, fun t ht => (h.2.2.2 t ht).1⟩
  | fakeMutLoan α v | shrLoan vis ℓ α v | box v =>
      simp only [Value.WeakWellFormed] at h
      simp only [Value.AnnotationsWf]
      exact Value.WeakWellFormed.annotationsWf h
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      simp only [Value.AnnotationsWf]
      exact h.2
  | deadShrBorrow α τ ov =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf]
          exact ⟨h, fun v he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.2.2, fun u he => Option.some.inj he ▸ h.2.1.annotationsWf⟩
  | adt T tag cons αs ts vs =>
      have hargs := h.2.2
      simp only [Value.AnnotationsWf]
      refine ⟨hargs, ?_⟩
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact (Values.WeakWellFormed.get h.2.1 (List.getElem?_eq_getElem hi)).annotationsWf
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf]
          exact ⟨h, fun v he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.2.2, fun u he => Option.some.inj he ▸ h.2.1.annotationsWf⟩
termination_by sizeOf v

theorem Value.AnnotationsWf.read {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {v u : Value} {P : PathElems} (h : v.AnnotationsWf D δ) (hr : Read v P u) :
    u.AnnotationsWf D δ := by
  induction hr with
  | ifThenElse hv hp hr ih =>
      subst hv
      simp only [Value.AnnotationsWf] at h
      exact ih h.1
  | base hp hv => subst hv; exact h
  | var hv hp hr ih => subst hv; simp only [Value.AnnotationsWf] at h; exact ih h
  | derefBox hv hp hr ih => subst hv; simp only [Value.AnnotationsWf] at h; exact ih h
  | derefMutBorrow hv hp hr ih =>
      subst hv; simp only [Value.AnnotationsWf] at h; exact ih h.2
  | deadMutBorrow hv hp hr ih =>
      subst hv; simp only [Value.AnnotationsWf] at h; exact ih (h.2.2 _ rfl)
  | deadShrBorrow hv hp hr ih =>
      subst hv; simp only [Value.AnnotationsWf] at h; exact ih (h.2 _ rfl)
  | cyclicMutBorrow hv hp hr ih =>
      subst hv; simp only [Value.AnnotationsWf] at h; exact ih h.2.2
  | virtualMutLoan hv hp hr ih =>
      subst hv; simp only [Value.AnnotationsWf] at h; exact ih h.1
  | fakeMutLoan hv hp hr ih => subst hv; simp only [Value.AnnotationsWf] at h; exact ih h
  | activatedResBorrow hv hp hr ih | cyclicResLoan hv hp hr ih =>
      subst hv; simp only [Value.AnnotationsWf] at h; exact ih h.2.2
  | activatedResLoan hv hp hr ih | resLoan hv hp hr ih =>
      subst hv; simp only [Value.AnnotationsWf] at h; exact ih h.2.2.2
  | bot hv hp hr ih => subst hv; simp only [Value.AnnotationsWf] at h; exact ih (h.2 _ rfl)
  | shrLoan hv hp hr ih => subst hv; simp only [Value.AnnotationsWf] at h; exact ih h
  | fieldTuple hv hg hp hr ih =>
      subst hv
      simp only [Value.AnnotationsWf] at h
      exact ih (h _ (List.mem_of_getElem? hg))
  | fieldAdt hv hg hp hr ih =>
      subst hv
      simp only [Value.AnnotationsWf] at h
      exact ih (h.2 _ (List.mem_of_getElem? hg))

def Env.AnnotationsWf (D : BC.DeclCtx) (δ : BC.TyVarCtx) (Ω : Env) : Prop :=
  ∀ {π v}, EnvRead Ω π v → v.AnnotationsWf D δ

theorem Env.AnnotationsWf.binding {D : BC.DeclCtx} {δ : BC.TyVarCtx} {Ω : Env}
    {b : Binder} {v : Value} (h : Ω.AnnotationsWf D δ) (hm : (b, v) ∈ Ω.bindings) :
    v.AnnotationsWf D δ := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  have hl : Ω.lookup i = some v := by
    simp [Env.lookup, List.getElem?_eq_getElem hi, he]
  exact h (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))

theorem _root_.BorrowCheck.LLBC.SimInv.annotationsWf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (h : LLBC.SimInv D Δ Γ Ω) : Ω.AnnotationsWf D Δ.toBC := by
  intro π v hr
  exact (h.1.read hr).annotationsWf

theorem cons_wf_transport {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {T : String} {n : Nat}
    {ts ts' vs vs' : List BC.Value} (hD : D.WellFormed)
    (hw : (BC.Value.cons T n ts vs).WellFormed D δ)
    (hh : List.Forall₂ (BC.Compat D) ts ts')
    (hv : List.Forall₂ (BC.Compat D) vs vs') :
    (BC.Value.cons T n ts' vs').WellFormed D δ := by
  obtain ⟨hargs, ⟨T_d, hd, ht, hn, hlen, hfields⟩, hvalues⟩ :=
    BC.Value.WellFormed.cons_iff.mp hw
  have hargs' : ∀ t ∈ ts', t.WellFormed D δ := by
    intro t hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi' : i < ts.length := by simpa only [hh.length_eq] using hi
    exact ((hh.get hi' hi).wellFormed_iff hD).mp (hargs _ (List.getElem_mem hi'))
  have hheader : (BC.Value.adt T (List.replicate T_d.lifetimes.length none) ts).WellFormed D δ :=
    BC.Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, by simp, ht⟩, hargs⟩
  have hheader' : (BC.Value.adt T (List.replicate T_d.lifetimes.length none) ts').WellFormed D δ :=
    BC.Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, by simp, ht.trans hh.length_eq⟩, hargs'⟩
  have hshape : ts.map BC.Value.shape = ts'.map BC.Value.shape := by
    apply List.ext_getElem
    · simpa only [List.length_map] using hh.length_eq
    · intro i hi hi'
      simpa only [List.getElem_map, List.get_eq_getElem] using
        (hh.get (by simpa only [List.length_map] using hi)
          (by simpa only [List.length_map] using hi')).toShape
  have hlen' : (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts').length =
      vs'.length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hlen.trans hv.length_eq
  apply BC.Value.WellFormed.cons_iff.mpr
  refine ⟨hargs', ⟨T_d, hd, ht.trans hh.length_eq, hn, hlen', ?_⟩, ?_⟩
  · intro i hi hi'
    have hiv : i < vs.length := by simpa only [hv.length_eq] using hi'
    have hif : i < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts).length := by omega
    have ht := BC.TypeDecl.fieldTypes_compat hD hd hheader hheader' hshape i hif hi
    exact ht.symm.trans ((hfields i hif hiv).trans (hv.get hiv hi'))
  · intro v hv'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv'
    have hi₀ : i < vs.length := by simpa only [hv.length_eq] using hi
    exact (BC.Compat.wellFormed_iff hD (hv.get hi₀ hi)).mp
      (hvalues _ (List.getElem_mem hi₀))

/-- Physical ADT fields retain their declared layout even when the BC view is folded. -/
def Value.CtorWf (D : BC.DeclCtx) (δ : BC.TyVarCtx) (v : Value) : Prop :=
  ∀ {T tag cons αs ts vs}, v = .adt T tag cons αs ts vs →
    (BC.Value.cons T tag ts (vs.map Value.toBC)).WellFormed D δ

theorem Value.WellFormed.ctorWf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) (hD : D.WellFormed) : v.CtorWf D Δ.toBC := by
  intro T tag cons αs ts vs he
  subst v
  obtain ⟨⟨T_d, hd, hshape, hα, hτ, hn, hfields⟩, hvalues, hargs⟩ := h
  obtain ⟨hlen, hcompat, htyped⟩ := hfields _ rfl
  have ha : (αs.getD (List.replicate T_d.lifetimes.length none)).length = T_d.lifetimes.length := by
    cases αs with
    | none => simp
    | some as => exact hα as rfl
  have hheader : (BC.Value.adt T (αs.getD (List.replicate T_d.lifetimes.length none)) ts).WellFormed D Δ.toBC :=
    BC.Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, ha.symm, hτ.symm⟩, hargs⟩
  have hheader' : (BC.Value.adt T (List.replicate T_d.lifetimes.length none) ts).WellFormed D Δ.toBC :=
    BC.Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, by simp, hτ.symm⟩, hargs⟩
  refine BC.Value.WellFormed.cons_iff.mpr ⟨hargs, ⟨T_d, hd, hτ.symm, hn, ?_, ?_⟩, ?_⟩
  · simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hlen.symm
  · intro i hi hi'
    have hiv : i < vs.length := by simpa only [List.length_map] using hi'
    have hif : i < (T_d.fieldTypes tag (αs.getD (List.replicate T_d.lifetimes.length none)) ts).length := by
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hi
    have hc := BC.TypeDecl.fieldTypes_compat hD hd hheader hheader' rfl i hif hi
    simpa only [List.getElem_map] using hc.symm.trans (hcompat i hiv hif).symm
  · intro μ hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact (Values.WellFormed.get hvalues i hi).toBC

theorem Value.WeakWellFormed.ctorWf {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) (hD : D.WellFormed) : v.CtorWf D Δ.toBC := by
  intro T tag cons αs ts vs he
  subst v
  obtain ⟨⟨T_d, hd, hshape, hα, hτ, hn, hfields⟩, hvalues, hargs⟩ := h
  obtain ⟨hlen, hcompat⟩ := hfields _ rfl
  have ha : (αs.getD (List.replicate T_d.lifetimes.length none)).length = T_d.lifetimes.length := by
    cases αs with
    | none => simp
    | some as => exact hα as rfl
  have hheader : (BC.Value.adt T (αs.getD (List.replicate T_d.lifetimes.length none)) ts).WellFormed D Δ.toBC :=
    BC.Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, ha.symm, hτ.symm⟩, hargs⟩
  have hheader' : (BC.Value.adt T (List.replicate T_d.lifetimes.length none) ts).WellFormed D Δ.toBC :=
    BC.Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, by simp, hτ.symm⟩, hargs⟩
  refine BC.Value.WellFormed.cons_iff.mpr ⟨hargs, ⟨T_d, hd, hτ.symm, hn, ?_, ?_⟩, ?_⟩
  · simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hlen.symm
  · intro i hi hi'
    have hiv : i < vs.length := by simpa only [List.length_map] using hi'
    have hif : i < (T_d.fieldTypes tag (αs.getD (List.replicate T_d.lifetimes.length none)) ts).length := by
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hi
    have hc := BC.TypeDecl.fieldTypes_compat hD hd hheader hheader' rfl i hif hi
    simpa only [List.getElem_map] using hc.symm.trans (hcompat i hiv hif).symm
  · intro μ hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    exact (hvalues.mem hu).toBC

structure MemoryFacts (D : BC.DeclCtx) (Δ : TyVarCtx) (v : Value) : Prop where
  layout : OperandPreservation.LayoutFacts D Δ v
  annotations : v.AnnotationsWf D Δ.toBC
  ctor : v.CtorWf D Δ.toBC

structure Value.MemoryWf (D : BC.DeclCtx) (Δ : TyVarCtx) (v : Value) : Prop where
  atRead : ∀ {P u}, Read v P u → MemoryFacts D Δ u

theorem MemoryFacts.of_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (h : v.WellFormed D Δ Γ Α allowDead) : MemoryFacts D Δ v :=
  ⟨OperandPreservation.LayoutFacts.of_wf hD hΔ h, h.annotationsWf, h.ctorWf hD⟩

theorem Value.MemoryWf.of_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (h : v.WellFormed D Δ Γ Α allowDead) : v.MemoryWf D Δ := by
  constructor
  intro P u hr
  obtain ⟨Α', hu⟩ := h.read hr
  exact MemoryFacts.of_wf hD hΔ hu

theorem MemoryFacts.of_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (h : v.WeakWellFormed D Δ) : MemoryFacts D Δ v :=
  ⟨OperandPreservation.LayoutFacts.of_weak hD hΔ h, h.annotationsWf, h.ctorWf hD⟩

theorem Value.MemoryWf.of_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (h : v.WeakWellFormed D Δ) : v.MemoryWf D Δ := by
  constructor
  intro P u hr
  exact MemoryFacts.of_weak hD hΔ (h.read hr)

theorem Value.MemoryWf.root {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.MemoryWf D Δ) : MemoryFacts D Δ v :=
  h.atRead (.base rfl rfl)

theorem Value.MemoryWf.layout {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.MemoryWf D Δ) : OperandPreservation.LayoutTree D Δ v := by
  intro P u hr
  exact (h.atRead hr).layout

theorem Value.MemoryWf.read {D : BC.DeclCtx} {Δ : TyVarCtx} {v u : Value} {P : PathElems}
    (h : v.MemoryWf D Δ) (hr : Read v P u) : u.MemoryWf D Δ :=
  ⟨fun hq => h.atRead (hr.append hq)⟩

theorem Value.MemoryWf.botNone {D : BC.DeclCtx} {Δ : TyVarCtx} {τ : BC.Value}
    (hτ : τ.WellFormed D Δ.toBC) : (Value.bot none τ).MemoryWf D Δ := by
  constructor
  intro P u hr
  obtain ⟨rfl, rfl⟩ := OperandSafety.read_leaf_self
    (by intro e; simp [Value.childAt]) hr
  refine ⟨OperandPreservation.LayoutTree.root (OperandPreservation.LayoutTree.bot hτ), ?_, ?_⟩
  · simp only [Value.AnnotationsWf]
    exact ⟨hτ, fun v he => by cases he⟩
  · intro T tag cons αs ts vs he
    cases he

theorem Value.MemoryWf.of_children {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : MemoryFacts D Δ v) (hc : ∀ {e u}, v.childAt e = some u → u.MemoryWf D Δ) :
    v.MemoryWf D Δ := by
  constructor
  intro P u hr
  cases P with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst u
      exact h
  | cons e Q =>
      obtain ⟨u₀, hg, hq⟩ := Read.cons_iff.mp hr
      exact (hc hg).atRead hq

structure ReorgMemory (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) : Prop where
  declsWf : D.WellFormed
  atRead : ∀ {π v}, EnvRead Ω π v → MemoryFacts D Δ v

theorem ReorgMemory.of_simInv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : LLBC.SimInv D Δ Γ Ω) : ReorgMemory D Δ Ω := by
  refine ⟨h.1.declsWf, ?_⟩
  intro π v hr
  exact MemoryFacts.of_weak h.1.declsWf h.1.tyVarsWf (h.1.read hr)

theorem ReorgMemory.of_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Ω.WeakWellFormed D Δ Γ) : ReorgMemory D Δ Ω := by
  refine ⟨h.declsWf, ?_⟩
  intro π v hr
  exact MemoryFacts.of_weak h.declsWf h.tyVarsWf (h.read hr)

theorem ReorgMemory.read {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {π : Path} {v : Value}
    (h : ReorgMemory D Δ Ω) (hr : EnvRead Ω π v) : v.MemoryWf D Δ :=
  ⟨fun hq => h.atRead (hr.append hq)⟩

theorem Value.AnnotationsWf.write {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {v out new : Value} {P : PathElems} (hw : Write v P new out)
    (h : v.AnnotationsWf D δ) (hn : new.AnnotationsWf D δ) : out.AnnotationsWf D δ := by
  induction hw with
  | ifThenElse hv hp ho hi ih =>
      subst hv; subst ho
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨ih h.1 hn, h.2⟩
  | base hp hout => subst hout; exact hn
  | var hv hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      exact ih h hn
  | derefBox hv hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      exact ih h hn
  | derefMutBorrow hv hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨h.1, ih h.2 hn⟩
  | deadMutBorrow hv hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      refine ⟨h.1, h.2.1, ?_⟩
      intro u he
      cases he
      exact ih (h.2.2 _ rfl) hn
  | deadShrBorrow hv hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      refine ⟨h.1, ?_⟩
      intro u he
      cases he
      exact ih (h.2 _ rfl) hn
  | cyclicMutBorrow hv hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨h.1, h.2.1, ih h.2.2 hn⟩
  | virtualMutLoan hv hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨ih h.1 hn, h.2⟩
  | fakeMutLoan hv hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      exact ih h hn
  | activatedResBorrow hv hp hout hw ih | cyclicResLoan hv hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨h.1, h.2.1, ih h.2.2 hn⟩
  | activatedResLoan hv hp hout hw ih | resLoan hv hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 hn⟩
  | bot hv hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      refine ⟨h.1, ?_⟩
      intro u he
      cases he
      exact ih (h.2 _ rfl) hn
  | shrLoan hv hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      exact ih h hn
  | fieldTuple hv hg hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      intro u hu
      rcases List.mem_or_eq_of_mem_set hu with hu | rfl
      · exact h u hu
      · exact ih (h _ (List.mem_of_getElem? hg)) hn
  | fieldAdt hv hg hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      refine ⟨h.1, ?_⟩
      intro u hu
      rcases List.mem_or_eq_of_mem_set hu with hu | rfl
      · exact h.2 u hu
      · exact ih (h.2 _ (List.mem_of_getElem? hg)) hn

theorem MemoryFacts.write {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v out old new : Value} {P : PathElems} (hD : D.WellFormed)
    (hw : Write v P new out) (hr : Read v P old)
    (h : v.MemoryWf D Δ) (hn : new.MemoryWf D Δ)
    (hc : BC.Compat D old.toBC new.toBC) : MemoryFacts D Δ out := by
  refine ⟨OperandPreservation.LayoutFacts.write hD hw hr h.layout hn.root.layout hc,
    Value.AnnotationsWf.write hw h.root.annotations hn.root.annotations, ?_⟩
  intro T tag cons αs ts vs he
  cases hw with
  | ifThenElse hv hp ho hi => subst ho; cases he
  | base hp hout => subst hout; exact hn.root.ctor he
  | var hv hp hout hw => subst hout; cases he
  | derefBox hv hp hout hw => subst hout; cases he
  | derefMutBorrow hv hp hout hw => subst hout; cases he
  | deadMutBorrow hv hp hout hw => subst hout; cases he
  | deadShrBorrow hv hp hout hw => subst hout; cases he
  | cyclicMutBorrow hv hp hout hw => subst hout; cases he
  | virtualMutLoan hv hp hout hw => subst hout; cases he
  | fakeMutLoan hv hp hout hw => subst hout; cases he
  | activatedResBorrow hv hp hout hw | activatedResLoan hv hp hout hw
  | resLoan hv hp hout hw | cyclicResLoan hv hp hout hw => subst hout; cases he
  | bot hv hp hout hw => subst hout; cases he
  | shrLoan hv hp hout hw => subst hout; cases he
  | fieldTuple hv hg hp hout hw => subst hout; cases he
  | @fieldAdt v new out vi vi' T₀ tag₀ cons₀ αs₀ ts₀ vs₀ i P Q hv hg hp hout hw =>
      subst hv; subst hp; subst hout
      injection he with hT htag hcons hα hts hvs
      subst T; subst tag; subst cons; subst αs; subst ts; subst vs
      have hctor := h.root.ctor rfl
      have hi := h.read (.fieldAdt rfl hg rfl (.base rfl rfl))
      have hcomp := OperandPreservation.write_toBC_compat hw (hr.after_child hg) hi.layout hc
      have hfields := OperandPreservation.list_compat_set_at Value.toBC hg hcomp
      exact cons_wf_transport hD hctor (List.forall₂_same.mpr (fun _ _ => .refl rfl)) hfields

theorem Value.MemoryWf.write {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v out old new : Value} {P : PathElems} (hD : D.WellFormed)
    (hw : Write v P new out) (hr : Read v P old)
    (h : v.MemoryWf D Δ) (hn : new.MemoryWf D Δ)
    (hc : BC.Compat D old.toBC new.toBC) : out.MemoryWf D Δ := by
  constructor
  intro Q u hu
  rcases OperandPreservation.write_read_cases hw hu with
    ⟨hdis, hr'⟩ | ⟨R, he, hr'⟩ | ⟨R, before, he, hb, hi⟩
  · exact h.atRead hr'
  · exact hn.atRead hr'
  · subst P
    obtain ⟨mid, hm, hrest⟩ := hr.split
    have heq := hm.det hb
    subst mid
    exact MemoryFacts.write hD hi hrest (h.read hb) hn hc

theorem ReorgMemory.write {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value} (h : ReorgMemory D Δ Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hn : new.MemoryWf D Δ) (hc : BC.Compat D old.toBC new.toBC) :
    ReorgMemory D Δ Ω' := by
  refine ⟨h.declsWf, ?_⟩
  intro ρ u hu
  rcases OperandPreservation.env_write_read_cases hw hu with
    ⟨R, he, hi⟩ | ⟨before, hb, he | ⟨R, he, hi⟩⟩
  · exact hn.atRead hi
  · subst u
    exact h.atRead hb
  · subst π
    obtain ⟨mid, hm, hrest⟩ := hr.split
    have heq := hm.det hb
    subst mid
    exact MemoryFacts.write h.declsWf hi hrest (h.read hb) hn hc

/-- Root metadata arity needed to construct memory facts for arbitrary raw values. -/
def Value.CtorDeclared (D : BC.DeclCtx) (v : Value) : Prop :=
  ∀ {T tag cons αs ts vs}, v = .adt T tag cons αs ts vs →
    ∃ Td, D.HasTypeDecl T Td ∧
      (Value.operandLifetimes D T αs).length = Td.lifetimes.length

theorem Value.MemoryWf.ctorDeclared {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.MemoryWf D Δ) : v.CtorDeclared D := by
  intro T tag cons αs ts vs he
  exact OperandPreservation.LayoutTree.declared h.layout (.base rfl he.symm)

theorem MemoryFacts.of_shape_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v v' : Value} {w w' : LLBC.Value} (hD : D.WellFormed)
    (hdecl : OperandPreservation.Declared D v')
    (hshape : v.toBC.shape = v'.toBC.shape)
    (h : v.MemoryWf D Δ) (hr : ToLLBC D Δ v w) (hr' : ToLLBC D Δ v' w')
    (hl : w.layout D = w'.layout D)
    (hbc : ∀ {P u}, Read v' P u → u.toBC.WellFormed D Δ.toBC)
    (ha : v'.AnnotationsWf D Δ.toBC) (hctor : v'.CtorWf D Δ.toBC)
    (hcopy : ∀ {ℓ P α₀ τ₀ α τ}, v' = .shrBorrow ℓ P α₀ τ₀ α τ →
      τ₀.WellFormed D Δ.toBC ∧ BC.Compat D τ₀ τ)
    (hreserved : ∀ {res vis ℓ α₀ α p c β₀ β f ts},
      v' = .resLoan res ℓ α₀ α p c vis β₀ β f ts → BC.Compat D c.toBC f) : MemoryFacts D Δ v' := by
  have hw := hbc (.base rfl rfl)
  obtain ⟨μ, hμ, hview⟩ := OperandPreservation.LayoutTree.compatible h.layout hr
  obtain ⟨ν, hν, hview'⟩ := OperandPreservation.layout_of_related hdecl hr'
  have he : μ = ν := Option.some.inj (hμ.symm.trans (hl.trans hν))
  subst ν
  have hcomp := BC.Compat.ofShape h.root.layout.bcWf hw hshape
  have hsubst := Call.compat_subst (σ := Δ.layoutSubst) hD h.root.layout.bcWf.arityOk hcomp
  exact ⟨⟨hw, hview'.symm.trans (hview.trans hsubst), hcopy, hreserved⟩, ha, hctor⟩

theorem Value.MemoryWf.of_shape_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v v' : Value} {w w' : LLBC.Value} (hD : D.WellFormed)
    (hdecl : v'.CtorDeclared D)
    (hshape : v.toBC.shape = v'.toBC.shape)
    (h : v.MemoryWf D Δ) (hr : ToLLBC D Δ v w) (hr' : ToLLBC D Δ v' w')
    (hl : w.layout D = w'.layout D) (hw : v'.toBC.WellFormed D Δ.toBC)
    (ha : v'.AnnotationsWf D Δ.toBC) (hctor : v'.CtorWf D Δ.toBC)
    (hcopy : ∀ {ℓ P α₀ τ₀ α τ}, v' = .shrBorrow ℓ P α₀ τ₀ α τ →
      τ₀.WellFormed D Δ.toBC ∧ BC.Compat D τ₀ τ)
    (hchildren : ∀ {e u}, v'.childAt e = some u → u.MemoryWf D Δ)
    (hreserved : ∀ {res vis ℓ α₀ α p c β₀ β f ts},
      v' = .resLoan res ℓ α₀ α p c vis β₀ β f ts → BC.Compat D c.toBC f := by
        intros; contradiction) : v'.MemoryWf D Δ := by
  have hbc : ∀ {P u}, Read v' P u → u.toBC.WellFormed D Δ.toBC := by
    intro P u hu
    cases P with
    | nil =>
        have he := hu.det (.base rfl rfl)
        subst u
        exact hw
    | cons e Q =>
        obtain ⟨u₀, hg, hq⟩ := Read.cons_iff.mp hu
        exact ((hchildren hg).atRead hq).layout.bcWf
  have hd : OperandPreservation.Declared D v' := by
    intro P T tag cons αs ts vs hr
    cases P with
    | nil => exact hdecl ((hr.det (.base rfl rfl)).symm)
    | cons e Q =>
        obtain ⟨u, hg, hq⟩ := Read.cons_iff.mp hr
        exact OperandPreservation.LayoutTree.declared (hchildren hg).layout hq
  apply Value.MemoryWf.of_children
  · exact MemoryFacts.of_shape_layout hD hd hshape h hr hr' hl hbc ha hctor hcopy hreserved
  · exact hchildren

theorem Value.MemoryWf.of_subtype_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    {w w' : LLBC.Value} (hD : D.WellFormed) (hdecl : v'.CtorDeclared D)
    (hs : Subtype D Δ Γ Α Λ v v')
    (h : v.MemoryWf D Δ) (hr : ToLLBC D Δ v w) (hr' : ToLLBC D Δ v' w')
    (hl : w.layout D = w'.layout D) (hw : v'.toBC.WellFormed D Δ.toBC)
    (ha : v'.AnnotationsWf D Δ.toBC) (hctor : v'.CtorWf D Δ.toBC)
    (hcopy : ∀ {ℓ P α₀ τ₀ α τ}, v' = .shrBorrow ℓ P α₀ τ₀ α τ →
      τ₀.WellFormed D Δ.toBC ∧ BC.Compat D τ₀ τ)
    (hchildren : ∀ {e u}, v'.childAt e = some u → u.MemoryWf D Δ)
    (hweak : v.WeakWellFormed D Δ := by assumption)
    (hreserved : ∀ {res vis ℓ α₀ α p c β₀ β f ts},
      v' = .resLoan res ℓ α₀ α p c vis β₀ β f ts → BC.Compat D c.toBC f := by
        intros; contradiction) : v'.MemoryWf D Δ :=
  Value.MemoryWf.of_shape_layout hD hdecl (hs.toBC_shape hD hweak)
    h hr hr' hl hw ha hctor hcopy hchildren hreserved

theorem Value.MemoryWf.deadMutBorrowNone {D : BC.DeclCtx} {Δ : TyVarCtx}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (hw : (BC.Value.mutBorrow α τ_p τ_c).WellFormed D Δ.toBC) :
    (Value.deadMutBorrow α τ_p τ_c none).MemoryWf D Δ := by
  have hparts := BC.Value.WellFormed.mutBorrow_iff.mp hw
  apply Value.MemoryWf.of_children
  · refine ⟨⟨?_, ?_, ?_, by intros; contradiction⟩, ?_, ?_⟩
    · simpa only [Value.toBC] using hw
    · apply BC.Compat.refl
      simp [Value.operandLayout, Value.toBC]
    · intro ℓ P α₀ τ₀ α τ he
      cases he
    · simp only [Value.AnnotationsWf]
      exact ⟨hparts.2.1, hparts.2.2, fun v he => by cases he⟩
    · intro T tag cons αs ts vs he
      cases he
  · intro e u he
    simp [Value.childAt] at he

theorem Value.MemoryWf.deadShrBorrowNone {D : BC.DeclCtx} {Δ : TyVarCtx}
    {α : Option Lifetime} {τ : BC.Value} (hw : τ.WellFormed D Δ.toBC) :
    (Value.deadShrBorrow α τ none).MemoryWf D Δ := by
  apply Value.MemoryWf.of_children
  · refine ⟨⟨?_, ?_, ?_, by intros; contradiction⟩, ?_, ?_⟩
    · simpa only [Value.toBC, BC.Value.WellFormed] using hw
    · apply BC.Compat.refl
      simp [Value.operandLayout, Value.toBC]
    · intro ℓ P α₀ τ₀ α τ he
      cases he
    · simp only [Value.AnnotationsWf]
      exact ⟨hw, fun v he => by cases he⟩
    · intro T tag cons αs ts vs he
      cases he
  · intro e u he
    simp [Value.childAt] at he

theorem Value.MemoryWf.cyclicMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {ℓ : LoanId} {β : Option Lifetime} {τ_p τ_c : BC.Value} {v : Value}
    (hw : (BC.Value.mutBorrow β τ_p τ_c).WellFormed D Δ.toBC) (hv : v.MemoryWf D Δ) :
    (Value.cyclicMutBorrow ℓ β τ_p τ_c v).MemoryWf D Δ := by
  have hparts := BC.Value.WellFormed.mutBorrow_iff.mp hw
  apply Value.MemoryWf.of_children
  · refine ⟨⟨?_, ?_, ?_, by intros; contradiction⟩, ?_, ?_⟩
    · simpa only [Value.toBC] using hw
    · apply BC.Compat.refl
      simp [Value.operandLayout, Value.toBC]
    · intro ℓ P α₀ τ₀ α τ he
      cases he
    · simp only [Value.AnnotationsWf]
      exact ⟨hparts.2.1, hparts.2.2, hv.root.annotations⟩
    · intro T tag cons αs ts vs he
      cases he
  · intro e u hg
    have he : u = v := by unfold Value.childAt at hg; grind
    subst u
    exact hv

theorem Value.MemoryWf.fakeMutLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {α : Option Lifetime} {v : Value} (hv : v.MemoryWf D Δ) :
    (Value.fakeMutLoan α v).MemoryWf D Δ := by
  apply Value.MemoryWf.of_children
  · refine ⟨⟨?_, ?_, ?_, by intros; contradiction⟩, ?_, ?_⟩
    · simpa only [Value.toBC, BC.Value.WellFormed] using hv.root.layout.bcWf
    · simp only [Value.operandLayout, Value.toBC, BC.Value.subst]
      exact hv.root.layout.aligned.trans (BC.Compat.mutLoan rfl (.refl rfl)).symm
    · intro ℓ P α₀ τ₀ α τ he
      cases he
    · simpa only [Value.AnnotationsWf] using hv.root.annotations
    · intro T tag cons αs ts vs he
      cases he
  · intro e u hg
    have he : u = v := by unfold Value.childAt at hg; grind
    subst u
    exact hv

theorem ReorgMemory.binding {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    {b : Binder} {v : Value} (h : ReorgMemory D Δ Ω) (hv : (b, v) ∈ Ω.bindings) :
    v.MemoryWf D Δ := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hv
  have hl : Ω.lookup i = some v := by simp [Env.lookup, List.getElem?_eq_getElem hi, he]
  exact h.read (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))

theorem ReorgMemory.of_bindings {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    (hD : D.WellFormed) (h : ∀ b v, (b, v) ∈ Ω.bindings → v.MemoryWf D Δ) :
    ReorgMemory D Δ Ω := by
  refine ⟨hD, ?_⟩
  intro π v hr
  cases hr with
  | @base root hl hp =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact (h b root hb).atRead hp

theorem ReorgMemory.cons {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
    (h : ReorgMemory D Δ Ω) (b : Binder) (hv : v.MemoryWf D Δ) :
    ReorgMemory D Δ ⟨.binding b v :: Ω.elems⟩ := by
  apply ReorgMemory.of_bindings h.declsWf
  intro b' v' hm
  simp only [Env.bindings, List.filterMap_cons, List.mem_cons] at hm
  rcases hm with he | hm
  · cases he
    exact hv
  · exact h.binding hm

theorem ReorgMemory.tail {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    {b : Binder} {v : Value} (h : ReorgMemory D Δ ⟨.binding b v :: Ω.elems⟩) :
    ReorgMemory D Δ Ω := by
  apply ReorgMemory.of_bindings h.declsWf
  intro b' v' hm
  apply h.binding (b := b')
  simpa only [Env.bindings, List.filterMap_cons] using List.mem_cons_of_mem (b, v) hm

theorem ReorgMemory.pushFrame {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    (h : ReorgMemory D Δ Ω) : ReorgMemory D Δ Ω.pushFrame := by
  apply ReorgMemory.of_bindings h.declsWf
  intro b v hm
  exact h.binding (by simpa [Env.bindings, Env.pushFrame] using hm)

theorem ReorgMemory.of_pushFrame {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    (h : ReorgMemory D Δ Ω.pushFrame) : ReorgMemory D Δ Ω := by
  apply ReorgMemory.of_bindings h.declsWf
  intro b v hm
  exact h.binding (by simpa [Env.bindings, Env.pushFrame] using hm)

end BorrowCheck.LLBCA

end
