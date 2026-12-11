/-
  BorrowCheck.LLBCA.Proofs.AnnotationsWf — well-formedness of the stored BC
  annotations of an LLBCα value (proof-only).

  `Value.AnnotationsWf` asks every BC annotation stored in a value (promises,
  futures, views, constructor arguments, …) to be well formed, with none of the
  compatibility or typing obligations of the invariants: it follows from them
  (`Value.WellFormed.annotationsWf`, `Value.WeakWellFormed.annotationsWf`), is kept by
  reads, and, unlike them, by every write of a value with well-formed annotations
  (`Value.AnnotationsWf.write`).
-/
module

public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only well-formedness of stored BC annotations, independent of runtime lifetimes. -/
def Value.AnnotationsWf (D : BC.DeclCtx) (δ : BC.TyVarCtx) : Value → Prop
  | .ifThenElse _ _ v _ τ => v.AnnotationsWf D δ ∧ τ.WellFormed D δ
  | .lit _ _ => True
  | .var _ v | .fakeMutLoan _ v | .shrLoan _ _ _ v | .box v => v.AnnotationsWf D δ
  | .tuple vs => ∀ v ∈ vs, v.AnnotationsWf D δ
  | .mutLoan _ _ _ _ τ ts | .cyclicMutLoan _ _ _ _ τ ts =>
      τ.WellFormed D δ ∧ ∀ τ' ∈ ts, τ'.WellFormed D δ
  | .mutBorrow _ _ _ _ τ v => τ.WellFormed D δ ∧ v.AnnotationsWf D δ
  | .deadMutBorrow _ _ τ_p _ τ_c ov =>
      τ_p.WellFormed D δ ∧ τ_c.WellFormed D δ ∧ ∀ v, ov = some v → v.AnnotationsWf D δ
  | .cyclicMutBorrow _ _ _ _ τ_p _ τ_c v | .pinnedMutBorrow _ _ _ _ τ_p τ_c v =>
      τ_p.WellFormed D δ ∧ τ_c.WellFormed D δ ∧ v.AnnotationsWf D δ
  | .virtualMutLoan _ _ v τ ts =>
      v.AnnotationsWf D δ ∧ τ.WellFormed D δ ∧ ∀ τ' ∈ ts, τ'.WellFormed D δ
  | .resBorrow _ _ _ _ p ts _ _ _ f | .cyclicResBorrow _ _ _ _ _ f p ts =>
      p.WellFormed D δ ∧ f.WellFormed D δ ∧ ∀ t ∈ ts, t.WellFormed D δ
  | .activatedResBorrow _ p _ f v =>
      p.WellFormed D δ ∧ f.WellFormed D δ ∧ v.AnnotationsWf D δ
  | .resLoan _ _ _ _ p v _ _ _ f ts =>
      p.WellFormed D δ ∧ f.WellFormed D δ ∧
        (∀ t ∈ ts, t.WellFormed D δ) ∧ v.AnnotationsWf D δ
  | .activatedResLoan _ p c _ f v =>
      p.WellFormed D δ ∧ c.WellFormed D δ ∧ f.WellFormed D δ ∧ v.AnnotationsWf D δ
  | .cyclicResLoan _ _ _ _ _ f ts v =>
      f.WellFormed D δ ∧ (∀ t ∈ ts, t.WellFormed D δ) ∧ v.AnnotationsWf D δ
  | .shrBorrow _ _ τ₀ _ τ => τ₀.WellFormed D δ ∧ τ.WellFormed D δ
  | .deadShrBorrow _ _ τ ov =>
      τ.WellFormed D δ ∧ ∀ v, ov = some v → v.AnnotationsWf D δ
  | .bot ov τ =>
      τ.WellFormed D δ ∧ ∀ v, ov = some v → v.AnnotationsWf D δ
  | .adt _ _ _ _ ts vs _ _ _ =>
      (∀ τ ∈ ts, τ.WellFormed D δ) ∧ ∀ v ∈ vs, v.AnnotationsWf D δ
  | .variants T n ts vs V =>
      (∃ T_d, D.HasTypeDecl T T_d ∧ n < T_d.constructors.length ∧
        BC.Variants.lookup V n = none ∧
        (BC.Ty.variants T ts (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs ts)))).WellFormed
          D δ) ∧
      ∀ v ∈ vs, v.AnnotationsWf D δ
  | .fnPtr _ τs _ _ => ∀ τ ∈ τs, τ.WellFormed D δ
termination_by v => sizeOf v

theorem Value.WellFormed.annotationsWf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) : v.AnnotationsWf D Δ.toBC := by
  cases v with
  | ifThenElse s b child τ_i_0 other =>
      simp only [Value.AnnotationsWf]
      exact ⟨Value.WellFormed.annotationsWf h.1, h.2.1⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      obtain ⟨hle, hβ, hαβ, hres, hs, hpf, -, hp, hf, hts⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, (fun _x _hx => (hts _x _hx))⟩
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      obtain ⟨hle, -, hfp, -, hs, hf, hp, hts⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, (fun _x _hx => (hts _x _hx))⟩
  | activatedResBorrow α p β f v =>
      obtain ⟨hmeta, hwv, ht⟩ := h
      obtain ⟨hpf, hp, hf, -, -⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hmeta
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, hwv.annotationsWf⟩
  | resLoan res ℓ α₀ α p v vis β₀ β f ts =>
      obtain ⟨hle, hβ, hαβ, hwv, hcp, hpf, hs, hhidden, hvis, hp, hf, hts⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, (fun _x _hx => (hts _x _hx)), hwv.annotationsWf⟩
  | activatedResLoan α p c β f v =>
      obtain ⟨hd, hmeta, hwv, ht⟩ := h
      obtain ⟨hpc, hpf, hp, hc, hf, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hmeta
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hc, hf, hwv.annotationsWf⟩
  | cyclicResLoan vis ℓ Α_c β₀ β f ts v =>
      obtain ⟨hle, hhidden, hs, hwv, hforget, hf, hts⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hf, (fun _x _hx => (hts _x _hx)), hwv.annotationsWf⟩
  | lit tag lv => simp [Value.AnnotationsWf]
  | fnPtr f τs τ_fn τ_fn_0 =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hwfτ, _⟩ := h
      simp only [Value.AnnotationsWf]
      exact fun τ hm => (hwfτ τ hm)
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
      exact ⟨h.2.2.2.1, (fun _x _hx => (h.2.2.2.2 _x _hx))⟩
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.2.2.2, h.2.2.2.1.annotationsWf⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.2.2.1, h.2.2.2.1, fun v he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.2.2.1, h.2.2.2.1,
            fun u he => Option.some.inj he ▸ h.2.2.2.2.2.2.2.2.2.annotationsWf⟩
  | cyclicMutLoan vis ℓ Α_c α τ ts =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.2.2.1, (fun _x _hx => (h.2.2.2.2 _x _hx))⟩
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.1.annotationsWf⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.1.annotationsWf⟩
  | virtualMutLoan α₀ α v τ ts =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.1.annotationsWf, h.2.2.2.2.2.1, (fun _x _hx => (h.2.2.2.2.2.2 _x _hx))⟩
  | fakeMutLoan α v =>
      simp only [Value.WellFormed] at h
      simp only [Value.AnnotationsWf]
      exact h.annotationsWf
  | shrLoan vis ℓ α v =>
      simp only [Value.AnnotationsWf]
      exact h.2.annotationsWf
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.2.1, h.2.2.2⟩
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.2.1, fun v he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.2.1, fun u he => Option.some.inj he ▸ h.2.2.2.2.2.2.annotationsWf⟩
  | box v =>
      simp only [Value.WellFormed] at h
      simp only [Value.AnnotationsWf]
      exact h.annotationsWf
  | adt T tag cons αs ts vs ηs ζ φ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hvsW, hargs⟩ := h
      simp only [Value.AnnotationsWf]
      refine ⟨(fun _x _hx => (hargs _x _hx)), ?_⟩
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact (Values.WellFormed.get hvsW i hi).annotationsWf
  | variants T tag ts vs V =>
      simp only [Value.AnnotationsWf]
      obtain ⟨hnone, ⟨T_d, hd, hn, hV, -⟩, hvs⟩ := h
      refine ⟨⟨T_d, hd, hn, hnone, hV⟩, ?_⟩
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact (Values.WellFormed.get hvs i hi).annotationsWf
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf]
          exact ⟨(show BC.Ty.WellFormed D Δ.toBC τ from h), fun v he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.2.2.2, fun u he => Option.some.inj he ▸ h.2.2.1.annotationsWf⟩
termination_by sizeOf v

theorem Value.WeakWellFormed.annotationsWf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} (h : v.WeakWellFormed D Δ) : v.AnnotationsWf D Δ.toBC := by
  cases v with
  | ifThenElse s b child τ_i_0 other =>
      simp only [Value.AnnotationsWf]
      exact ⟨Value.WeakWellFormed.annotationsWf h.1, h.2.1⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      obtain ⟨hpf, hp, hf, hfpin, hwfpin, hs⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, fun t ht => ((hs t ht).1)⟩
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      obtain ⟨hfp, hf, hfpin, hwfpin, hp, hs⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, fun t ht => ((hs t ht).1)⟩
  | activatedResBorrow α p β f v =>
      obtain ⟨hmeta, hwv, ht⟩ := h
      obtain ⟨hpf, hp, hf, -, -⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hmeta
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, hwv.annotationsWf⟩
  | resLoan res ℓ α₀ α p v vis β₀ β f ts =>
      obtain ⟨hwv, hcp, hpf, hp, hf, hs⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hf, (fun t ht => ((hs t ht).1)), hwv.annotationsWf⟩
  | activatedResLoan α p c β f v =>
      obtain ⟨hmeta, hwv, ht⟩ := h
      obtain ⟨hpc, hpf, hp, hc, hf, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hmeta
      simp only [Value.AnnotationsWf]
      exact ⟨hp, hc, hf, hwv.annotationsWf⟩
  | cyclicResLoan vis ℓ Α_c β₀ β f ts v =>
      obtain ⟨hwv, hf, hs⟩ := h
      simp only [Value.AnnotationsWf]
      exact ⟨hf, (fun t ht => ((hs t ht).1)), hwv.annotationsWf⟩
  | lit tag lv => simp only [Value.AnnotationsWf]
  | fnPtr f τs τ_fn τ_fn_0 =>
      simp only [Value.AnnotationsWf]
      exact fun τ hm => (h.1 τ hm)
  | var a v =>
      obtain ⟨τ, hl, ht, hc, hv⟩ := h
      simp only [Value.AnnotationsWf]
      exact hv.annotationsWf
  | tuple vs =>
      simp only [Value.AnnotationsWf]
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact (Values.WeakWellFormed.get h (List.getElem?_eq_getElem hi)).annotationsWf
  | mutLoan vis ℓ α₀ α τ ts | cyclicMutLoan vis ℓ Α_c α τ ts =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.1, fun t ht => ((h.2 t ht).1)⟩
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.2.1, h.2.1.annotationsWf⟩
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc ov =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.2.1, h.2.2.1, fun v he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.2.1, h.2.2.1,
            fun u he => Option.some.inj he ▸ h.2.2.2.2.2.2.2.2.annotationsWf⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.1.annotationsWf⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 tp tc v =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.1.annotationsWf⟩
  | virtualMutLoan α₀ α v τ ts =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.1.annotationsWf, h.2.2.1, fun t ht => ((h.2.2.2 t ht).1)⟩
  | fakeMutLoan α v | shrLoan vis ℓ α v | box v =>
      simp only [Value.WeakWellFormed] at h
      simp only [Value.AnnotationsWf]
      exact Value.WeakWellFormed.annotationsWf h
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.AnnotationsWf]
      exact ⟨h.2.1, h.2.2⟩
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.1, fun v he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf]
          exact ⟨h.1, fun u he => Option.some.inj he ▸ h.2.2.2.2.annotationsWf⟩
  | adt T tag cons αs ts vs ηs ζ φ =>
      have hargs := h.2.2
      simp only [Value.AnnotationsWf]
      refine ⟨(fun _x _hx => (hargs _x _hx)), ?_⟩
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact (Values.WeakWellFormed.get h.2.1 (List.getElem?_eq_getElem hi)).annotationsWf
  | variants T tag ts vs V =>
      simp only [Value.AnnotationsWf]
      obtain ⟨hnone, ⟨T_d, hd, hn, hV, -⟩, hvs⟩ := h
      refine ⟨⟨T_d, hd, hn, hnone, hV⟩, ?_⟩
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact (Values.WeakWellFormed.get hvs (List.getElem?_eq_getElem hi)).annotationsWf
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf]
          exact ⟨(show BC.Ty.WellFormed D Δ.toBC τ from h), fun v he => by cases he⟩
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
  | pinnedMutBorrow hv hp hr ih =>
      subst hv; simp only [Value.AnnotationsWf] at h; exact ih h.2.2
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
  | deadMutBorrow hv hp hr ih =>
      subst hv; simp only [Value.AnnotationsWf] at h; exact ih (h.2.2 _ rfl)
  | deadShrBorrow hv hp hr ih =>
      subst hv; simp only [Value.AnnotationsWf] at h; exact ih (h.2 _ rfl)
  | shrLoan hv hp hr ih => subst hv; simp only [Value.AnnotationsWf] at h; exact ih h
  | fieldTuple hv hg hp hr ih =>
      subst hv
      simp only [Value.AnnotationsWf] at h
      exact ih (h _ (List.mem_of_getElem? hg))
  | fieldAdt hv hg hp hr ih | fieldVariants hv hg hp hr ih =>
      subst hv
      simp only [Value.AnnotationsWf] at h
      exact ih (h.2 _ (List.mem_of_getElem? hg))

theorem Value.AnnotationsWf.cyclicMutBorrow_child {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {v : Value} (h : (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v).AnnotationsWf D δ) :
    v.AnnotationsWf D δ := by
  simp only [Value.AnnotationsWf] at h
  exact h.2.2

theorem Value.AnnotationsWf.cyclicResLoan_child {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} {v : Value}
    (h : (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v).AnnotationsWf D δ) :
    v.AnnotationsWf D δ := by
  simp only [Value.AnnotationsWf] at h
  exact h.2.2

/-- Clearing a cyclic reserved loan to a mutable loan with the same future keeps the
    annotations well formed. -/
theorem Value.AnnotationsWf.cyclicResLoan_mutLoan {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {vis vis' : Bool} {ℓ ℓ' : LoanId} {Α_c : BC.LftSet} {β₀ β α₀ α : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} {v : Value}
    (h : (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v).AnnotationsWf D δ) :
    (Value.mutLoan vis' ℓ' α₀ α τ_f τs).AnnotationsWf D δ := by
  simp only [Value.AnnotationsWf] at h ⊢
  exact ⟨h.1, h.2.1⟩

def Env.AnnotationsWf (D : BC.DeclCtx) (δ : BC.TyVarCtx) (Ω : Env) : Prop :=
  ∀ {π v}, EnvRead Ω π v → v.AnnotationsWf D δ

theorem Env.AnnotationsWf.binding {D : BC.DeclCtx} {δ : BC.TyVarCtx} {Ω : Env}
    {b : Binder} {v : Value} (h : Ω.AnnotationsWf D δ) (hm : (b, v) ∈ Ω.bindings) :
    v.AnnotationsWf D δ := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  have hl : Ω.lookup i = some v := by
    simp [Env.lookup, List.getElem?_eq_getElem hi, he]
  exact h (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))

/-- Writing a value with well-formed annotations keeps the annotations well formed:
    the write rebuilds only the nodes on the path, with their stored annotations. -/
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
  | pinnedMutBorrow hv hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨h.1, h.2.1, ih h.2.2 hn⟩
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
  | fieldTuple hv hg hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      intro u hu
      rcases List.mem_or_eq_of_mem_set hu with hu | rfl
      · exact h u hu
      · exact ih (h _ (List.mem_of_getElem? hg)) hn
  | fieldAdt hv hg hp hout hw ih | fieldVariants hv hg hp hout hw ih =>
      subst hv; subst hout
      simp only [Value.AnnotationsWf] at h ⊢
      refine ⟨h.1, ?_⟩
      intro u hu
      rcases List.mem_or_eq_of_mem_set hu with hu | rfl
      · exact h.2 u hu
      · exact ih (h.2 _ (List.mem_of_getElem? hg)) hn

theorem Env.AnnotationsWf.of_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) : Ω.AnnotationsWf D Δ.toBC := by
  intro π v hr
  cases hr with
  | base hl hread =>
      obtain ⟨⟨b, v₀⟩, hb, he⟩ := Option.map_eq_some_iff.mp hl
      simp only at he
      subst he
      exact (hw _ (List.mem_of_getElem? hb)).annotationsWf.read hread

theorem Env.AnnotationsWf.of_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {Ω : Env}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ Α allowDead) : Ω.AnnotationsWf D Δ.toBC := by
  intro π v hr
  cases hr with
  | base hl hread =>
      obtain ⟨⟨b, v₀⟩, hb, he⟩ := Option.map_eq_some_iff.mp hl
      simp only at he
      subst he
      exact (hw _ (List.mem_of_getElem? hb)).annotationsWf.read hread

theorem Env.AnnotationsWf.envWrite {D : BC.DeclCtx} {δ : BC.TyVarCtx} {Ω Ω' : Env}
    {π : Path} {v_n : Value} (h : Ω.AnnotationsWf D δ) (hn : v_n.AnnotationsWf D δ)
    (hw : EnvWrite Ω π v_n Ω') : Ω'.AnnotationsWf D δ := by
  cases hw with
  | base hl hwrite hΩ =>
      subst hΩ
      intro π' u hr
      cases hr with
      | base hl' hread =>
          by_cases hpos : π.pos = π'.pos
          · rw [← hpos, Env.lookup_update_self hl, Option.some.injEq] at hl'
            subst hl'
            exact ((Value.AnnotationsWf.write hwrite (h (EnvRead.base (π := ⟨π.pos, []⟩) hl (.base rfl rfl))) hn)).read hread
          · rw [Env.lookup_update_ne hpos] at hl'
            exact h (EnvRead.base hl' hread)

end BorrowCheck.LLBCA

end
