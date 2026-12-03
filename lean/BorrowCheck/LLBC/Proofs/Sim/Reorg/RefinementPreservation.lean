module

public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Subtyping
public import BorrowCheck.LLBCA.Proofs.RawRepresentationPaths

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The pre-substitution base/current shape agreement needed when raw cyclic
    refinement replaces a future list. This is derived, not a SimInv conjunct. -/
def Value.CyclicBaseShape : Value → Prop
  | .ifThenElse _ _ v _ _ => v.CyclicBaseShape
  | .cyclicMutLoan _ _ _ _ τ ts => (latestFuture τ ts).shape = τ.shape
  | .var _ v | .box v | .mutBorrow _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .cyclicResLoan _ _ _ _ _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .activatedResLoan _ _ _ _ _ v => v.CyclicBaseShape
  | .tuple vs | .adt _ _ _ _ _ vs | .variants _ _ _ vs _ => ∀ v ∈ vs, v.CyclicBaseShape
  | .deadMutBorrow _ _ _ _ _ ov | .deadShrBorrow _ _ _ ov | .bot ov _ =>
      ∀ v, ov = some v → v.CyclicBaseShape
  | .lit .. | .mutLoan .. | .shrBorrow .. | .resBorrow .. | .cyclicResBorrow .. | .fnPtr .. => True

theorem Value.CyclicBaseShape.read {v u : Value} {P : PathElems}
    (h : v.CyclicBaseShape) (hr : Read v P u) : u.CyclicBaseShape := by
  induction hr with
  | base hp hu => subst hu; exact h
  | ifThenElse hv hp hr ih =>
      subst hv; simp only [Value.CyclicBaseShape] at h; exact ih h
  | var hv hp hr ih => subst hv; simp only [Value.CyclicBaseShape] at h; exact ih h
  | derefBox hv hp hr ih => subst hv; simp only [Value.CyclicBaseShape] at h; exact ih h
  | derefMutBorrow hv hp hr ih =>
      subst hv; simp only [Value.CyclicBaseShape] at h; exact ih h
  | cyclicMutBorrow hv hp hr ih =>
      subst hv; simp only [Value.CyclicBaseShape] at h; exact ih h
  | virtualMutLoan hv hp hr ih =>
      subst hv; simp only [Value.CyclicBaseShape] at h; exact ih h
  | fakeMutLoan hv hp hr ih =>
      subst hv; simp only [Value.CyclicBaseShape] at h; exact ih h
  | resLoan hv hp hr ih | cyclicResLoan hv hp hr ih
  | activatedResBorrow hv hp hr ih | activatedResLoan hv hp hr ih =>
      subst hv; simp only [Value.CyclicBaseShape] at h; exact ih h
  | bot hv hp hr ih =>
      subst hv; simp only [Value.CyclicBaseShape] at h; exact ih (h _ rfl)
  | deadShrBorrow hv hp hr ih =>
      subst hv; simp only [Value.CyclicBaseShape] at h; exact ih (h _ rfl)
  | deadMutBorrow hv hp hr ih =>
      subst hv; simp only [Value.CyclicBaseShape] at h; exact ih (h _ rfl)
  | shrLoan hv hp hr ih =>
      subst hv; simp only [Value.CyclicBaseShape] at h; exact ih h
  | fieldTuple hv hg hp hr ih =>
      subst hv; simp only [Value.CyclicBaseShape] at h
      exact ih (h _ (List.mem_of_getElem? hg))
  | fieldAdt hv hg hp hr ih =>
      subst hv; simp only [Value.CyclicBaseShape] at h
      exact ih (h _ (List.mem_of_getElem? hg))
  | fieldVariants hv hg hp hr ih =>
      subst hv; simp only [Value.CyclicBaseShape] at h
      exact ih (h _ (List.mem_of_getElem? hg))

theorem Value.CyclicBaseShape.of_reads {v : Value}
    (h : ∀ {P vis ℓ Α_c α τ ts}, Read v P (.cyclicMutLoan vis ℓ Α_c α τ ts) →
      (latestFuture τ ts).shape = τ.shape) : v.CyclicBaseShape := by
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      simp only [Value.CyclicBaseShape]
      exact of_reads (fun hr => h (.ifThenElse rfl rfl hr))
  | lit tag lv => simp [Value.CyclicBaseShape]
  | fnPtr => simp [Value.CyclicBaseShape]
  | mutLoan vis ℓ α₀ α τ ts => simp [Value.CyclicBaseShape]
  | shrBorrow ℓ α₀ τ₀ α τ => simp [Value.CyclicBaseShape]
  | resBorrow | cyclicResBorrow => simp [Value.CyclicBaseShape]
  | activatedResBorrow α p β f v =>
      simp only [Value.CyclicBaseShape]
      exact of_reads (fun hr => h (.activatedResBorrow rfl rfl hr))
  | activatedResLoan α p c β f v =>
      simp only [Value.CyclicBaseShape]
      exact of_reads (fun hr => h (.activatedResLoan rfl rfl hr))
  | resLoan res ℓ α₀ α p v vis β₀ β f ts =>
      simp only [Value.CyclicBaseShape]
      exact of_reads (fun hr => h (.resLoan rfl rfl hr))
  | cyclicResLoan vis ℓ Α_c β₀ β f ts v =>
      simp only [Value.CyclicBaseShape]
      exact of_reads (fun hr => h (.cyclicResLoan rfl rfl hr))
  | cyclicMutLoan vis ℓ Α_c α τ ts =>
      simpa only [Value.CyclicBaseShape] using h (.base rfl rfl)
  | var a v =>
      simp only [Value.CyclicBaseShape]
      exact of_reads (fun hr => h (.var rfl rfl hr))
  | box v =>
      simp only [Value.CyclicBaseShape]
      exact of_reads (fun hr => h (.derefBox rfl rfl hr))
  | mutBorrow ℓ α₀ α τ v =>
      simp only [Value.CyclicBaseShape]
      exact of_reads (fun hr => h (.derefMutBorrow rfl rfl hr))
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v =>
      simp only [Value.CyclicBaseShape]
      exact of_reads (fun hr => h (.cyclicMutBorrow rfl rfl hr))
  | virtualMutLoan α₀ α v τ ts =>
      simp only [Value.CyclicBaseShape]
      exact of_reads (fun hr => h (.virtualMutLoan rfl rfl hr))
  | fakeMutLoan α v =>
      simp only [Value.CyclicBaseShape]
      exact of_reads (fun hr => h (.fakeMutLoan rfl rfl hr))
  | shrLoan vis ℓ α v =>
      simp only [Value.CyclicBaseShape]
      exact of_reads (fun hr => h (.shrLoan rfl rfl hr))
  | tuple vs =>
      simp only [Value.CyclicBaseShape]
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact of_reads (fun hr => h (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr))
  | adt T tag cons αs ts vs =>
      simp only [Value.CyclicBaseShape]
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact of_reads (fun hr => h (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr))
  | variants T tag ts vs V =>
      simp only [Value.CyclicBaseShape]
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact of_reads (fun hr => h (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl hr))
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      simp only [Value.CyclicBaseShape]
      intro v he
      subst ov
      exact of_reads (fun hr => h (.deadMutBorrow rfl rfl hr))
  | deadShrBorrow α τ₀ τ ov =>
      simp only [Value.CyclicBaseShape]
      intro v he
      subst ov
      exact of_reads (fun hr => h (.deadShrBorrow rfl rfl hr))
  | bot ov τ =>
      simp only [Value.CyclicBaseShape]
      intro v he
      subst ov
      exact of_reads (fun hr => h (.bot rfl rfl hr))
termination_by sizeOf v

theorem Value.CyclicBaseShape.iff_reads {v : Value} :
    v.CyclicBaseShape ↔
      ∀ {P vis ℓ Α_c α τ ts}, Read v P (.cyclicMutLoan vis ℓ Α_c α τ ts) →
        (latestFuture τ ts).shape = τ.shape := by
  constructor
  · intro h P vis ℓ A α τ ts hr
    simpa only [Value.CyclicBaseShape] using h.read hr
  · exact of_reads

theorem Value.WellFormed.cyclicBaseShape {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) (hD : D.WellFormed := by assumption) :
    v.CyclicBaseShape := by
  apply Value.CyclicBaseShape.of_reads
  intro P vis ℓ A α τ ts hr
  obtain ⟨Α', hw⟩ := h.read hr
  exact hw.2.2.1.latestFuture_shape

theorem Value.WeakWellFormed.cyclicBaseShape {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} (h : v.WeakWellFormed D Δ) : v.CyclicBaseShape := by
  apply Value.CyclicBaseShape.of_reads
  intro P vis ℓ A α τ ts hr
  have hw := h.read hr
  exact (weak_latestFuture hw.1.toL (fun _x _hx => ⟨(hw.2 _x _hx).1.toL, (hw.2 _x _hx).2⟩)).2.toShape.symm

theorem Value.CyclicBaseShape.write {v out new : Value} {P : PathElems}
    (hw : Write v P new out) (h : v.CyclicBaseShape) (hn : new.CyclicBaseShape) :
    out.CyclicBaseShape := by
  induction hw with
  | base hp he => subst he; exact hn
  | ifThenElse hv hp he hw ih =>
      subst hv; subst he
      simp only [Value.CyclicBaseShape] at h ⊢
      exact ih h hn
  | var hv hp he hw ih =>
      subst hv; subst he; simp only [Value.CyclicBaseShape] at h ⊢; exact ih h hn
  | derefBox hv hp he hw ih =>
      subst hv; subst he; simp only [Value.CyclicBaseShape] at h ⊢; exact ih h hn
  | derefMutBorrow hv hp he hw ih =>
      subst hv; subst he; simp only [Value.CyclicBaseShape] at h ⊢; exact ih h hn
  | cyclicMutBorrow hv hp he hw ih =>
      subst hv; subst he; simp only [Value.CyclicBaseShape] at h ⊢; exact ih h hn
  | virtualMutLoan hv hp he hw ih =>
      subst hv; subst he; simp only [Value.CyclicBaseShape] at h ⊢; exact ih h hn
  | fakeMutLoan hv hp he hw ih =>
      subst hv; subst he; simp only [Value.CyclicBaseShape] at h ⊢; exact ih h hn
  | resLoan hv hp he hw ih | cyclicResLoan hv hp he hw ih
  | activatedResBorrow hv hp he hw ih | activatedResLoan hv hp he hw ih =>
      subst hv; subst he; simp only [Value.CyclicBaseShape] at h ⊢; exact ih h hn
  | bot hv hp he hw ih =>
      subst hv; subst he; simp only [Value.CyclicBaseShape] at h ⊢
      intro u hu; cases hu; exact ih (h _ rfl) hn
  | deadShrBorrow hv hp he hw ih =>
      subst hv; subst he; simp only [Value.CyclicBaseShape] at h ⊢
      intro u hu; cases hu; exact ih (h _ rfl) hn
  | deadMutBorrow hv hp he hw ih =>
      subst hv; subst he; simp only [Value.CyclicBaseShape] at h ⊢
      intro u hu; cases hu; exact ih (h _ rfl) hn
  | shrLoan hv hp he hw ih =>
      subst hv; subst he; simp only [Value.CyclicBaseShape] at h ⊢; exact ih h hn
  | fieldTuple hv hg hp he hw ih =>
      subst hv; subst he; simp only [Value.CyclicBaseShape] at h ⊢
      intro u hu
      rcases List.mem_or_eq_of_mem_set hu with hu | rfl
      · exact h u hu
      · exact ih (h _ (List.mem_of_getElem? hg)) hn
  | fieldAdt hv hg hp he hw ih =>
      subst hv; subst he; simp only [Value.CyclicBaseShape] at h ⊢
      intro u hu
      rcases List.mem_or_eq_of_mem_set hu with hu | rfl
      · exact h u hu
      · exact ih (h _ (List.mem_of_getElem? hg)) hn
  | fieldVariants hv hg hp he hw ih =>
      subst hv; subst he; simp only [Value.CyclicBaseShape] at h ⊢
      intro u hu
      rcases List.mem_or_eq_of_mem_set hu with hu | rfl
      · exact h u hu
      · exact ih (h _ (List.mem_of_getElem? hg)) hn

theorem Subtype.cyclicBaseShape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hs : Subtype D Δ Γ Α Λ v v') (h : v.CyclicBaseShape) : v'.CyclicBaseShape := by
  suffices v.CyclicBaseShape → v'.CyclicBaseShape from this h
  clear h
  apply Subtype.rec (t := hs)
    (motive_1 := fun _ _ v v' _ => v.CyclicBaseShape → v'.CyclicBaseShape)
    (motive_2 := fun _ _ _ _ => True)
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros
    subst_vars
    simp only [Value.CyclicBaseShape]
  case fnPtr => intros; trivial
  case ifThenElse =>
    intro Α Λ source target v v' s b τ_i_0 τ τ' hv hv' hs ht ih h
    subst source; subst target
    simp only [Value.CyclicBaseShape] at h ⊢
    exact ih h
  case refl => intro Α Λ v v' he h; subst v'; exact h
  case transRule => intro Α Λ v u v' h₁ h₂ ih₁ ih₂ h; exact ih₂ (ih₁ h)
  case resBorrow =>
    intro Α Λ v v' res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hv hv' hα hβ hpre hseq hf hres h
    subst v'
    simp only [Value.CyclicBaseShape]
  case cyclicResBorrow =>
    intro Α Λ v v' ℓ Α_c β₀ β β' f₀ f f' p ts ts' hv hv' hβ hpre hf hseq h
    subst v'
    simp only [Value.CyclicBaseShape]
  case activatedResBorrow =>
    intro Α Λ v v' vb vb' α α' β β' p p' f f' hv hv' hmeta hsub ht ih h
    subst v; subst v'
    simp only [Value.CyclicBaseShape] at h ⊢
    exact ih h
  case activatedResBorrowLeft =>
    intro Α Λ v v' vb α β p f hv hd hsub ht ih h
    subst v
    simp only [Value.CyclicBaseShape] at h
    exact ih h
  case activatedResBorrowRight =>
    intro Α Λ v v' α β p f hv ht h
    subst v'
    simp only [Value.CyclicBaseShape]
    exact h
  case resLoan =>
    intro Α Λ v v' vc vc' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
      hv hv' hα hβ hp hsub hpre hseq hd hf ht hvis ih ihf h
    subst v; subst v'
    simp only [Value.CyclicBaseShape] at h ⊢
    exact ih h
  case cyclicResLoan =>
    intro Α Λ v v' vc vis vis' ℓ Α_c β₀ β β' f ts ts' hv hv' hβ hpre hseq hd h
    subst v; subst v'
    simp only [Value.CyclicBaseShape] at h ⊢
    exact h
  case activatedResLoan =>
    intro Α Λ v v' vl vl' α α' β β' p p' c c' f f' hv hv' hmeta hd hsub ht ih h
    subst v; subst v'
    simp only [Value.CyclicBaseShape] at h ⊢
    exact ih h
  case activatedResLoanLeft =>
    intro Α Λ v v' vl α β p c f hv hf hd hsub ht ih h
    subst v
    simp only [Value.CyclicBaseShape] at h
    exact ih h
  case activatedResLoanRight =>
    intro Α Λ v v' α β p c f hv hd hpc hcf ht h
    subst v'
    simp only [Value.CyclicBaseShape]
    exact h
  case mutBorrow =>
    intro Α Λ v v' ℓ α₀ α β tp₀ tp tp' vc vc' hv hv' hl hs hp ih h
    subst v; subst v'; simp only [Value.CyclicBaseShape] at h ⊢; exact ih h
  case cyclicMutBorrow =>
    intro Α Λ v v' ℓ Α_c α β tp₀ tp tc₀ tc tp' tc' vc hv hv' hl hp hc h
    subst v; subst v'; simpa only [Value.CyclicBaseShape] using h
  case deadMutBorrow =>
    intro Α Λ v v' α β τ_p_0 tp tp' τ_c_0 tc tc' ov hv hv' hl hp hc h
    subst v; subst v'; simpa only [Value.CyclicBaseShape] using h
  case deadMutBorrowValue =>
    intro Α Λ v v' vi vi' α β τ_p_0 tp tp' τ_c_0 tc tc' hv hv' hl hp hc hs hf ht ih ihf h
    subst v; subst v'
    simp only [Value.CyclicBaseShape] at h ⊢
    intro u hu; cases hu; exact ih (h _ rfl)
  case shrBorrow =>
    intro Α Λ v v' ℓ α₀ τ₀ α β τ τ' hv hv' hl hs h
    subst v'; simp [Value.CyclicBaseShape]
  case deadShrBorrow =>
    intro Α Λ v v' α β τ₀ τ τ' ov hv hv' hl ht h
    subst v; subst v'; simpa only [Value.CyclicBaseShape] using h
  case deadShrBorrowValue =>
    intro Α Λ v v' vi vi' α β τ₀ τ τ' hv hv' hl ht hs hf hc ih ihf h
    subst v; subst v'
    simp only [Value.CyclicBaseShape] at h ⊢
    intro u hu; cases hu; exact ih (h _ rfl)
  case mutBorrowDeadRight =>
    intro Α Λ v v' vi' α tp tc hv hd hs hf hc ht ih ihf h
    subst v'; simp only [Value.CyclicBaseShape]
    intro u hu; cases hu; exact ih h
  case shrBorrowDeadRight =>
    intro Α Λ v v' vi' α τ hv hd hs hf ht ih ihf h
    subst v'; simp only [Value.CyclicBaseShape]
    intro u hu; cases hu; exact ih h
  case mutLoan =>
    intro Α Λ v v' vis vis' ℓ α₀ α β τ ts ts' hv hv' hl hp hseq hd h
    subst v'; simp [Value.CyclicBaseShape]
  case cyclicMutLoan =>
    intro Α Λ v v' vis vis' ℓ Α_c α β τ ts ts' hv hv' hl hp hseq hd h
    subst v'
    simpa only [Value.CyclicBaseShape] using hseq.latestFuture_shape
  case virtualMutLoan =>
    intro Α Λ v v' vi vi' α₀ α β τ ts ts' hv hv' hl hp hs hseq hb hf ih ihf h
    subst v; subst v'; simp only [Value.CyclicBaseShape] at h ⊢; exact ih h
  case fakeMutLoan =>
    intro Α Λ v v' vi vi' α β hv hv' hl hs ih h
    subst v; subst v'; simp only [Value.CyclicBaseShape] at h ⊢; exact ih h
  case virtualMutLoanDeadLeft =>
    intro Α Λ v v' vi α₀ α τ ts vl hv hd hlen hfirst hlast hs ht ih h
    subst v
    simp only [Value.CyclicBaseShape] at h
    have loop : ∀ i (hi : i ≤ (τ :: ts).length), vl[i].CyclicBaseShape := by
      intro i
      induction i with
      | zero => intro hi; simpa only [hfirst] using h
      | succ i ihi =>
          intro hi
          exact ih i (by omega) (ihi (by omega))
    simpa only [hlast] using loop (τ :: ts).length le_rfl
  case fakeMutLoanDeadLeft =>
    intro Α Λ v v' vi α hv hd hs ih h
    subst v; simp only [Value.CyclicBaseShape] at h; exact ih h
  case shrLoan =>
    intro Α Λ v v' vi vi' vis vis' ℓ α β hv hv' hl hd hs ih h
    subst v; subst v'; simp only [Value.CyclicBaseShape] at h ⊢; exact ih h
  case shrLoanDeadLeft =>
    intro Α Λ v v' vi vis ℓ α hv hd hs ih h
    subst v; simp only [Value.CyclicBaseShape] at h; exact ih h
  case box =>
    intro Α Λ v v' vi vi' hv hv' hs ih h
    subst v; subst v'; simp only [Value.CyclicBaseShape] at h ⊢; exact ih h
  case tuple =>
    intro Α Λ v v' vs vs' hv hv' hlen hs ih h
    subst v; subst v'; simp only [Value.CyclicBaseShape] at h ⊢
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ih i (by omega) (h _ (List.getElem_mem (by omega)))
  case adt =>
    intro Α Λ v v' T tag cons cons' αs αs' ts ts' vs vs'
      hv hv' hshape hshape' hlents hargs hh hlen hs ht ih h
    subst v; subst v'; simp only [Value.CyclicBaseShape] at h ⊢
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ih i (by omega) (h _ (List.getElem_mem (by omega)))
  case variants =>
    intro Α Λ v v' T _ n ts ts' vs vs' V V' _ hv hv' _ _ _ _ _ _ hnone _ _ _ _ _ _ hlen hs ih h
    subst v; subst v'; simp only [Value.CyclicBaseShape] at h ⊢
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ih i (by omega) (h _ (List.getElem_mem (by omega)))
  case variants => intros; trivial
  case consVariants =>
    intro Α Λ v v' T T_d n ts vs vs' V hv hv' hd hn hV hnone hlen hs ih h
    subst v; subst v'; simp only [Value.CyclicBaseShape] at h ⊢
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ih i (by omega) (h _ (List.getElem_mem (by omega)))
  case variantsCons =>
    intro Α Λ v v' T T_d n ts vs vs' V hv hv' hd hn hV hlen hs ih h
    subst v; subst v'; simp only [Value.CyclicBaseShape] at h ⊢
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ih i (by omega) (h _ (List.getElem_mem (by omega)))
  case variantsAdt =>
    intro Α Λ v v' T T_d n ts ts' αs' σ vs vs' V hv hv' hlenτ hcompat hlen hs hd hα hn hσ
      htyped ih h
    subst v; subst v'; simp only [Value.CyclicBaseShape] at h ⊢
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    exact ih i (by omega) (h _ (List.getElem_mem (by omega)))
  case bot =>
    intro Α Λ v v' vi vi' τ hv hv' hs hf hc ih ihf h
    subst v; subst v'
    simp only [Value.CyclicBaseShape]
    intro u hu; cases hu; exact ih h
  case botBotEmpty =>
    intro Α Λ v v' τ τ' hv hv' hc h
    subst v'; simp [Value.CyclicBaseShape]
  case botBotValue =>
    intro Α Λ v v' vi vi' τ τ' hv hv' hc hs hf ht ih ihf h
    subst v; subst v'
    simp only [Value.CyclicBaseShape] at h ⊢
    intro u hu; cases hu; exact ih (h _ rfl)
  case virtualMutLoanRight =>
    intro Α Λ v v' vi vi' α τ ts hv hv' hl hs hf hb hseq ih ihf h
    subst v; subst v'; simp only [Value.CyclicBaseShape]; exact ih h
  case fakeMutLoanRight =>
    intro Α Λ v v' vi vi' α hv hv' hs ih h
    subst v; subst v'; simp only [Value.CyclicBaseShape]; exact ih h
  case shrLoanRight =>
    intro Α Λ v v' vi vi' vis ℓ α hv hv' hf₁ hf₂ hd hs ih h
    subst v; subst v'; simp only [Value.CyclicBaseShape]; exact ih h
  case lit => intros; trivial
  case ifThenElse => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial
  case resBorrow => intros; trivial
  case activatedResBorrow => intros; trivial
  case cyclicResBorrow => intros; trivial
  case resLoan => intros; trivial
  case activatedResLoan => intros; trivial
  case cyclicResLoan => intros; trivial

end BorrowCheck.LLBCA

end
