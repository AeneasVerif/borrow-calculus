module

public import BorrowCheck.LLBC.Proofs.Sim.Erasure
public import BorrowCheck.LLBC.Proofs.Sim.ReorgPreservation

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem end_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {τ τ' : BC.Value} (hD : D.WellFormed) (hw : τ.WellFormed D Δ.toBC)
    (he : τ.EndLifetimes D Γ τ') :
    BC.Compat D (τ.subst Δ.layoutSubst) (τ'.subst Δ.layoutSubst) :=
  Call.compat_subst hD hw.arityOk ((he.wellFormed_compat hD).2 hw)

private theorem mut_type_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {α : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Value}
    (hp : BC.Compat D (τ_p.subst Δ.layoutSubst) (τ'_p.subst Δ.layoutSubst))
    (hc : BC.Compat D (τ_c.subst Δ.layoutSubst) (τ'_c.subst Δ.layoutSubst)) :
    BC.Compat D ((BC.Value.mutBorrow α τ_p τ_c).subst Δ.layoutSubst)
      ((BC.Value.mutBorrow α τ'_p τ'_c).subst Δ.layoutSubst) := by
  simp only [BC.Value.subst]
  exact .mutBorrow rfl rfl hp hc

/-- Metadata lifetime ending retains every supplied target value and its actual annotations. -/
theorem Value.EndLifetimes.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v') (hD : D.WellFormed) :
    ∀ {w : LLBC.Value}, v.AnnotationsWf D Δ.toBC → ToLLBC D Δ v w → ToLLBC D Δ v' w := by
  induction he with
  | symbolic hv hv' =>
      intro w ha hr
      subst hv; subst hv'
      exact hr
  | ifThenElse hv hv' he ht ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      exact .ifThenElse rfl (ih ha.1 (ToLLBC.cases_iff.mp hr))
  | resBorrow hv hv' hp hlen hs hf =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      obtain ⟨τ, rfl, hc⟩ := ToLLBC.cases_iff.mp hr
      exact .resBorrow rfl ((end_compat hD ha.1 hp).symm.trans hc) rfl
  | cyclicResBorrow hv hv' hp hlen hs hf =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      obtain ⟨τ, rfl, hc⟩ := ToLLBC.cases_iff.mp hr
      exact .cyclicResBorrow rfl ((end_compat hD ha.1 hp).symm.trans hc) rfl
  | activatedResBorrow hv hv' hp hf he ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      exact .activatedResBorrow rfl (ih ha.2.2 (ToLLBC.cases_iff.mp hr))
  | resLoan hv hv' hp he hf hlen hs ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      obtain ⟨τ, wc, rfl, hc, hAnn⟩ := ToLLBC.cases_iff.mp hr
      exact .resLoan rfl (ih ha.2.2.2 hc) ((end_compat hD ha.2.1 hf).symm.trans hAnn) rfl
  | activatedResLoan hv hv' hp hc hf he ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      exact .activatedResLoan rfl (ih ha.2.2.2 (ToLLBC.cases_iff.mp hr))
  | cyclicResLoan hv hv' hf hlen hs he ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      obtain ⟨τ, wc, rfl, hc, hAnn⟩ := ToLLBC.cases_iff.mp hr
      exact .cyclicResLoan rfl (ih ha.2.2 hc) ((end_compat hD ha.1 hf).symm.trans hAnn) rfl
  | lit hv hv' =>
      intro w ha hr
      subst hv; subst hv'
      exact hr
  | var hv hv' he ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      exact .var rfl (ih ha hr)
  | @tuple v v' vs vs' hv hv' hlen he ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨ws, rfl, hvs⟩ := hr
      rw [ToLLBC.cases_iff]
      refine ⟨ws, rfl, ?_⟩
      apply List.forall₂_of_length_eq_of_get (hlen.symm.trans hvs.length_eq)
      intro i hiv' hiw
      have hiv : i < vs.length := by omega
      exact ih i hiv (ha _ (List.getElem_mem hiv)) (hvs.get hiv hiw)
  | mutLoan hv hv' he hlen hes =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_w, rfl, hAnn⟩ := hr
      exact .mutLoan rfl ((end_compat hD ha.1 he).symm.trans hAnn) rfl
  | mutBorrow hv hv' he hc ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨wc, rfl, hr⟩ := hr
      exact .mutBorrow rfl (ih ha.2 hr) rfl
  | deadMutBorrowNone hv hv' hp hc =>
      rename_i α τ_p τ'_p τ_c τ'_c
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_w, rfl, hAnn⟩ := hr
      have htype := mut_type_compat (α := α) (end_compat hD ha.1 hp) (end_compat hD ha.2.1 hc)
      exact .deadMutBorrowNone rfl (htype.symm.trans hAnn) rfl
  | deadMutBorrowSome hv hv' hp hc he ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      exact .deadMutBorrowSome rfl (ih (ha.2.2 _ rfl) hr)
  | cyclicMutLoan hv hv' he hlen hes =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_w, rfl, hAnn⟩ := hr
      exact .cyclicMutLoan rfl ((end_compat hD ha.1 he).symm.trans hAnn) rfl
  | cyclicMutBorrow hv hv' hp hc he ih =>
      rename_i v_c v'_c ℓ β τ_p τ'_p τ_c τ'_c
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_w, wc, rfl, hAnn, hr⟩ := hr
      have htype := mut_type_compat (α := β) (end_compat hD ha.1 hp) (end_compat hD ha.2.1 hc)
      exact .cyclicMutBorrow rfl (htype.symm.trans hAnn) (ih ha.2.2 hr) rfl
  | virtualMutLoan hv hv' he ht hlen hes ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      exact .virtualMutLoan rfl (ih ha.1 hr)
  | fakeMutLoan hv hv' he ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      exact .fakeMutLoan rfl (ih ha hr)
  | shrLoan hv hv' he ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨wc, rfl, hr⟩ := hr
      exact .shrLoan rfl (ih ha hr) rfl
  | shrBorrow hv hv' he₀ he =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_w, rfl, hAnn⟩ := hr
      exact .shrBorrow rfl ((end_compat hD ha.2 he).symm.trans hAnn) rfl
  | deadShrBorrowNone hv hv' he =>
      rename_i α τ τ'
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_w, rfl, hAnn⟩ := hr
      have htype := end_compat hD ha.1 he
      have hfull : BC.Compat D ((BC.Value.shrBorrow α τ).subst Δ.layoutSubst)
          ((BC.Value.shrBorrow α τ').subst Δ.layoutSubst) := by
        simp only [BC.Value.subst]
        exact .shrBorrow rfl rfl htype
      exact .deadShrBorrowNone rfl (hfull.symm.trans hAnn) rfl
  | deadShrBorrowSome hv hv' ht he ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      exact .deadShrBorrowSome rfl (ih (ha.2 _ rfl) hr)
  | box hv hv' he ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨wc, rfl, hr⟩ := hr
      exact .box rfl (ih ha hr) rfl
  | @adt v v' T tag αs ts ts' vs vs' hv hv' hlenτ hts hlenv hvs ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨ts_l, ws, rfl, hAnn, hvals⟩ := hr
      rw [ToLLBC.cases_iff]
      refine ⟨ts_l, ws, rfl, ?_, ?_⟩
      · apply List.forall₂_of_length_eq_of_get (hlenτ.symm.trans hAnn.length_eq)
        intro i hi' hil
        have hi : i < ts.length := by omega
        exact (end_compat hD (ha.1 _ (List.getElem_mem hi)) (hts i hi)).symm.trans (hAnn.get hi hil)
      · apply List.forall₂_of_length_eq_of_get (hlenv.symm.trans hvals.length_eq)
        intro i hi' hil
        have hi : i < vs.length := by omega
        exact ih i hi (ha.2 _ (List.getElem_mem hi)) (hvals.get hi hil)
  | @cons v v' T tag ts ts' vs vs' hv hv' hlenτ hts hlenv hvs ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨ts_l, ws, rfl, hAnn, hvals⟩ := hr
      rw [ToLLBC.cases_iff]
      refine ⟨ts_l, ws, rfl, ?_, ?_⟩
      · apply List.forall₂_of_length_eq_of_get (hlenτ.symm.trans hAnn.length_eq)
        intro i hi' hil
        have hi : i < ts.length := by omega
        exact (Call.compat_subst hD (ha.1 _ (List.getElem_mem hi)).arityOk
          (hts i hi)).symm.trans (hAnn.get hi hil)
      · apply List.forall₂_of_length_eq_of_get (hlenv.symm.trans hvals.length_eq)
        intro i hi' hil
        have hi : i < vs.length := by omega
        exact ih i hi (ha.2 _ (List.getElem_mem hi)) (hvals.get hi hil)
  | botNone hv hv' hc =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_w, rfl, hAnn⟩ := hr
      exact .botNone rfl ((Call.compat_subst hD ha.1.arityOk hc).symm.trans hAnn) rfl
  | botSome hv hv' he hc ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      exact .botSome rfl (ih (ha.2 _ rfl) hr)

theorem Env.EndLifetimes.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env} (hD : D.WellFormed)
    (ha : Ω_r.AnnotationsWf D Δ.toBC) (he : Env.EndLifetimes D Γ Ω_r Ω'_r)
    (hr : EnvToLLBC D Δ Ω_r Ω_l) : EnvToLLBC D Δ Ω'_r Ω_l := by
  obtain ⟨hf, he⟩ := he
  have hb := hr.bindings
  apply EnvToLLBC.of_frames_bindings (hf.symm.trans hr.frames)
  apply List.forall₂_of_length_eq_of_get (he.length_eq.symm.trans hb.length_eq)
  intro i hi' hil
  have hi : i < Ω_r.bindings.length := by simpa only [he.length_eq] using hi'
  obtain ⟨hbind, hend⟩ := he.get hi hi'
  obtain ⟨hbind_l, hrel⟩ := hb.get hi hil
  refine ⟨hbind.symm.trans hbind_l, ?_⟩
  have hann := Env.AnnotationsWf.binding ha (List.getElem_mem hi)
  exact hend.toLLBC hD hann hrel

private theorem end_mutBorrow_stable {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {p p' c c' : BC.Value} (h : BC.LftLiveOpt Γ α)
    (hp : p.EndLifetimes D Γ p') (hc : c.EndLifetimes D Γ c') :
    (BC.Value.mutBorrow α p c).EndLifetimes D Γ (.mutBorrow α p' c') := by
  cases α with
  | none => exact .mutBorrowDead rfl rfl .empty hp hc
  | some α => exact .mutBorrowLive rfl rfl h hp hc

private theorem end_shrBorrow_stable {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {τ τ' : BC.Value} (h : BC.LftLiveOpt Γ α)
    (ht : τ.EndLifetimes D Γ τ') :
    (BC.Value.shrBorrow α τ).EndLifetimes D Γ (.shrBorrow α τ') := by
  cases α with
  | none => exact .shrBorrowDead rfl rfl .empty ht
  | some α => exact .shrBorrowLive rfl rfl h ht

private theorem end_mutLoan_stable {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {τ τ' : BC.Value} (h : BC.LftLiveOpt Γ α)
    (ht : τ.EndLifetimes D Γ τ') :
    (BC.Value.mutLoan α τ).EndLifetimes D Γ (.mutLoan α τ') := by
  cases α with
  | none => exact .mutLoanDead rfl rfl .empty ht
  | some α => exact .mutLoanLive rfl rfl h ht

private theorem end_shrLoan_stable {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {τ τ' : BC.Value} (h : BC.LftLiveOpt Γ α)
    (ht : τ.EndLifetimes D Γ τ') :
    (BC.Value.shrLoan α τ).EndLifetimes D Γ (.shrLoan α τ') := by
  cases α with
  | none => exact .shrLoanDead rfl rfl .empty ht
  | some α => exact .shrLoanLive rfl rfl h ht

private theorem latest_end {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {τ τ' : BC.Value} {ts ts' : List BC.Value}
    (ht : τ.EndLifetimes D Γ τ') (hs : List.Forall₂ (BC.Value.EndLifetimes D Γ) ts ts') :
    (latestFuture τ ts).EndLifetimes D Γ (latestFuture τ' ts') := by
  induction hs generalizing τ τ' with
  | nil => exact ht
  | cons hv hs ih => exact ih hv

theorem Value.noLifetimeFor.read {Γ : BC.LftCtx} {v u : Value} {P : PathElems}
    (h : v.noLifetimeFor Γ) (hr : Read v P u) : u.noLifetimeFor Γ := by
  induction hr with
  | base hp hv => subst hv; exact h
  | ifThenElse hv hp hr ih =>
      subst hv
      simp only [Value.noLifetimeFor] at h
      exact ih h
  | var hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h
  | derefBox hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h
  | derefMutBorrow hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2.2
  | deadMutBorrow hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2
  | deadShrBorrow hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2
  | cyclicMutBorrow hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2
  | virtualMutLoan hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2.2
  | fakeMutLoan hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2
  | activatedResBorrow hv hp hr ih | activatedResLoan hv hp hr ih | cyclicResLoan hv hp hr ih =>
      subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2.2
  | resLoan hv hp hr ih =>
      subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2.2.2.2
  | bot hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h
  | shrLoan hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2
  | fieldTuple hv hg hp hr ih =>
      subst hv
      simp only [Value.noLifetimeFor] at h
      exact ih (h _ (List.mem_of_getElem? hg))
  | fieldAdt hv hg hp hr ih =>
      subst hv
      simp only [Value.noLifetimeFor] at h
      exact ih (h _ (List.mem_of_getElem? hg))

theorem Env.noLifetimeFor.read {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (h : Ω.noLifetimeFor Γ) (hr : EnvRead Ω π v) : v.noLifetimeFor Γ := by
  cases hr with
  | @base root hl hp =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact (h (b, root) hb).read hp

private theorem liveOpt_end_stable {Γ : BC.LftCtx} {α : Option Lifetime}
    (h : BC.LftLiveOpt Γ α) :
    α = (if BC.LftDead Γ α then none else α) := by
  classical
  cases α with
  | none => simp
  | some α => simp [show ¬ BC.LftDead Γ (some α) from fun hd => hd.not_live h]

theorem Value.EndLifetimes.toBC {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v') :
    v.noLifetimeFor Γ → v.toBC.EndLifetimes D Γ v'.toBC := by
  induction he with
  | symbolic hv hv' =>
      intro h
      subst hv; subst hv'
      simp only [Value.toBC]
      exact .symbolic rfl rfl
  | @ifThenElse source target v v' s b τ τ' hv hv' he ht ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
          exact .ifThenElse rfl rfl ht (ih h)
      | true =>
          simp only [Value.toBC, ↓reduceIte]
          exact .ifThenElse rfl rfl (ih h) ht
  | resBorrow hv hv' hp hlen hs hf =>
      intro h
      subst hv; subst hv'
      rename_i res ℓ α₀ α β₀ β p p' f f' ts ts'
      simp only [Value.noLifetimeFor] at h
      have hp' := latest_end hp
        (List.forall₂_of_length_eq_of_get hlen (fun i hi hj => hs i hi))
      cases res with
      | false =>
          simp only [Value.toBC]
          exact .mutBorrow_valid h.2.2.2 hf hp'
      | true =>
          simp only [Value.toBC]
          exact .resBorrow rfl rfl (liveOpt_end_stable h.2.1) (liveOpt_end_stable h.2.2.2) hp' hf
  | cyclicResBorrow hv hv' hp hlen hs hf =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor, Value.toBC] at h ⊢
      have hp' := latest_end hp
        (List.forall₂_of_length_eq_of_get hlen (fun i hi hj => hs i hi))
      exact end_mutBorrow_stable h.2 hf hp'
  | activatedResBorrow hv hv' hp hf he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor, Value.toBC] at h ⊢
      exact .resBorrow rfl rfl (liveOpt_end_stable h.1) (liveOpt_end_stable h.2.1) hp hf
  | @resLoan v v' vc vc' res vis ℓ α₀ β₀ α β p p' f f' ts ts' hv hv' hp he hf hlen hs ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      have hf' := latest_end hf
        (List.forall₂_of_length_eq_of_get hlen (fun i hi hj => hs i hi))
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hf'
          | true =>
              simp only [Value.toBC]
              exact .mutLoan_valid h.2.2.2.1 hf'
      | true =>
          simp only [Value.toBC]
          exact .resLoan rfl rfl (liveOpt_end_stable h.2.1)
            (liveOpt_end_stable h.2.2.2.1) hp (ih h.2.2.2.2) hf'
  | activatedResLoan hv hv' hp hc hf he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor, Value.toBC] at h ⊢
      exact .resLoan rfl rfl (liveOpt_end_stable h.1) (liveOpt_end_stable h.2.1) hp hc hf
  | @cyclicResLoan v v' vc vc' vis ℓ β₀ β f f' ts ts' hv hv' hf hlen hs he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      have hf' := latest_end hf
        (List.forall₂_of_length_eq_of_get hlen (fun i hi hj => hs i hi))
      cases vis with
      | false => simpa only [Value.toBC] using hf'
      | true => simp only [Value.toBC]; exact .mutLoanLive rfl rfl h.2.1 hf'
  | lit hv hv' =>
      intro h
      subst hv; subst hv'
      simp only [Value.toBC]
      exact .lit rfl rfl
  | var hv hv' he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.toBC]
      exact .var rfl rfl
  | @tuple v v' vs vs' hv hv' hlen he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simp only [Value.toBC]
      refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
      intro i hi
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using ih i hiv (h _ (List.getElem_mem hiv))
  | @mutLoan v v' vis ℓ α₀ α τ τ' ts ts' hv hv' he hlen hes =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      have hs : List.Forall₂ (BC.Value.EndLifetimes D Γ) ts ts' :=
        List.forall₂_of_length_eq_of_get hlen (fun i hi hi' => hes i hi)
      have ht := latest_end he hs
      cases vis with
      | false => simpa only [Value.toBC] using ht
      | true =>
          simpa only [Value.toBC] using BC.Value.EndLifetimes.mutLoanLive (α := some α) rfl rfl h.2 ht
  | mutBorrow hv hv' hp hc ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using end_mutBorrow_stable h.2.1 hp (ih h.2.2)
  | deadMutBorrowNone hv hv' hp hc =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using end_mutBorrow_stable h hp hc
  | deadMutBorrowSome hv hv' hp hc he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using end_mutBorrow_stable h.1 hp hc
  | @cyclicMutLoan v v' vis ℓ α τ τ' ts ts' hv hv' he hlen hes =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      have hs : List.Forall₂ (BC.Value.EndLifetimes D Γ) ts ts' :=
        List.forall₂_of_length_eq_of_get hlen (fun i hi hi' => hes i hi)
      have ht := latest_end he hs
      cases vis with
      | false => simpa only [Value.toBC] using ht
      | true => simpa only [Value.toBC] using end_mutLoan_stable h ht
  | cyclicMutBorrow hv hv' hp hc he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using end_mutBorrow_stable h.1 hp hc
  | virtualMutLoan hv hv' he ht hlen hes ih =>
      intro h
      subst hv; subst hv'
      rename_i v₀ v'₀ α₀ α τ_f τ'_f ts ts'
      simp only [Value.noLifetimeFor] at h
      have hs : List.Forall₂ (BC.Value.EndLifetimes D Γ) _ _ :=
        List.forall₂_of_length_eq_of_get hlen (fun i hi hi' => hes i hi)
      simpa only [Value.toBC] using
        BC.Value.EndLifetimes.mutLoanLive (α := some α) rfl rfl h.2.1 (latest_end ht hs)
  | fakeMutLoan hv hv' he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using end_mutLoan_stable h.1 (ih h.2)
  | @shrLoan v v' vi vi' vis ℓ α hv hv' he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      cases vis with
      | false => simpa only [Value.toBC] using ih h.2
      | true => simpa only [Value.toBC] using end_shrLoan_stable h.1 (ih h.2)
  | shrBorrow hv hv' he₀ he =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using end_shrBorrow_stable h.2 he
  | deadShrBorrowNone hv hv' he =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using end_shrBorrow_stable h he
  | deadShrBorrowSome hv hv' ht he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using end_shrBorrow_stable h.1 ht
  | box hv hv' he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using BC.Value.EndLifetimes.box rfl rfl (ih h)
  | adt hv hv' hlenτ hts hlenv hvs ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.toBC]
      exact .adt rfl rfl hlenτ hts
  | @cons v v' T tag ts ts' vs vs' hv hv' hlenτ hts hlenv hvs ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simp only [Value.toBC]
      refine .cons rfl rfl hlenτ hts (by simpa only [List.length_map] using hlenv) ?_
      intro i hi
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using ih i hiv (h _ (List.getElem_mem hiv))
  | botNone hv hv' hc =>
      intro h
      subst hv; subst hv'
      simp only [Value.toBC]
      exact .bot rfl rfl hc
  | botSome hv hv' he hc ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.toBC]
      exact .bot rfl rfl hc

private theorem annotation_list_end {D : BC.DeclCtx} {δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {ts ts' : List BC.Value} (hD : D.WellFormed) (hlen : ts.length = ts'.length)
    (he : ∀ i (hi : i < ts.length), ts[i].EndLifetimes D Γ ts'[i])
    (hw : ∀ τ ∈ ts, τ.WellFormed D δ) : ∀ τ ∈ ts', τ.WellFormed D δ := by
  intro τ hτ
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hτ
  have hi : i < ts.length := by omega
  exact ((he i hi).wellFormed_compat hD).1.mp (hw _ (List.getElem_mem hi))

theorem Value.EndLifetimes.annotationsWf {D : BC.DeclCtx} {δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v') (hD : D.WellFormed) :
    v.AnnotationsWf D δ → v'.AnnotationsWf D δ := by
  induction he with
  | symbolic hv hv' => intro h; subst hv'; simp only [Value.AnnotationsWf]
  | ifThenElse hv hv' he ht ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨ih h.1, (ht.wellFormed_compat hD).1.mp h.2⟩
  | resBorrow hv hv' hp hlen hs hf | cyclicResBorrow hv hv' hp hlen hs hf =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨(hp.wellFormed_compat hD).1.mp h.1, (hf.wellFormed_compat hD).1.mp h.2.1,
        annotation_list_end hD hlen hs h.2.2⟩
  | activatedResBorrow hv hv' hp hf he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨(hp.wellFormed_compat hD).1.mp h.1, (hf.wellFormed_compat hD).1.mp h.2.1,
        ih h.2.2⟩
  | resLoan hv hv' hp he hf hlen hs ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨(hp.wellFormed_compat hD).1.mp h.1, (hf.wellFormed_compat hD).1.mp h.2.1,
        annotation_list_end hD hlen hs h.2.2.1, ih h.2.2.2⟩
  | activatedResLoan hv hv' hp hc hf he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨(hp.wellFormed_compat hD).1.mp h.1, (hc.wellFormed_compat hD).1.mp h.2.1,
        (hf.wellFormed_compat hD).1.mp h.2.2.1, ih h.2.2.2⟩
  | cyclicResLoan hv hv' hf hlen hs he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨(hf.wellFormed_compat hD).1.mp h.1, annotation_list_end hD hlen hs h.2.1,
        ih h.2.2⟩
  | lit hv hv' => intro h; subst hv'; simp [Value.AnnotationsWf]
  | var hv hv' he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ih h
  | @tuple v v' vs vs' hv hv' hlen he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      intro u hu
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hu
      have hi : i < vs.length := by omega
      exact ih i hi (h _ (List.getElem_mem hi))
  | mutLoan hv hv' he hlen hes =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨(he.wellFormed_compat hD).1.mp h.1, annotation_list_end hD hlen hes h.2⟩
  | mutBorrow hv hv' hp he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨(hp.wellFormed_compat hD).1.mp h.1, ih h.2⟩
  | deadMutBorrowNone hv hv' hp hc =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨(hp.wellFormed_compat hD).1.mp h.1, (hc.wellFormed_compat hD).1.mp h.2.1,
        fun u he => by cases he⟩
  | deadMutBorrowSome hv hv' hp hc he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      refine ⟨(hp.wellFormed_compat hD).1.mp h.1, (hc.wellFormed_compat hD).1.mp h.2.1, ?_⟩
      intro u hu
      cases hu
      exact ih (h.2.2 _ rfl)
  | cyclicMutLoan hv hv' he hlen hes =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨(he.wellFormed_compat hD).1.mp h.1, annotation_list_end hD hlen hes h.2⟩
  | cyclicMutBorrow hv hv' hp hc he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨(hp.wellFormed_compat hD).1.mp h.1, (hc.wellFormed_compat hD).1.mp h.2.1, ih h.2.2⟩
  | virtualMutLoan hv hv' he ht hlen hes ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨ih h.1, (ht.wellFormed_compat hD).1.mp h.2.1, annotation_list_end hD hlen hes h.2.2⟩
  | fakeMutLoan hv hv' he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ih h
  | shrLoan hv hv' he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ih h
  | shrBorrow hv hv' he₀ he =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨(he₀.wellFormed_compat hD).1.mp h.1, (he.wellFormed_compat hD).1.mp h.2⟩
  | deadShrBorrowNone hv hv' he =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨(he.wellFormed_compat hD).1.mp h.1, fun u he => by cases he⟩
  | deadShrBorrowSome hv hv' ht he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      refine ⟨(ht.wellFormed_compat hD).1.mp h.1, ?_⟩
      intro u hu
      cases hu
      exact ih (h.2 _ rfl)
  | box hv hv' he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ih h
  | @adt v v' T tag αs ts ts' vs vs' hv hv' hlenτ hts hlenv hvs ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      refine ⟨annotation_list_end hD hlenτ hts h.1, ?_⟩
      intro u hu
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hu
      have hi : i < vs.length := by omega
      exact ih i hi (h.2 _ (List.getElem_mem hi))
  | @cons v v' T tag ts ts' vs vs' hv hv' hlenτ hts hlenv hvs ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      refine ⟨?_, ?_⟩
      · intro t ht
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem ht
        have hi : i < ts.length := by omega
        exact ((hts i hi).wellFormed_iff hD).mp (h.1 _ (List.getElem_mem hi))
      · intro u hu
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hu
        have hi : i < vs.length := by omega
        exact ih i hi (h.2 _ (List.getElem_mem hi))
  | botNone hv hv' hc =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨(BC.Compat.wellFormed_iff hD hc).mp h.1, fun u he => by cases he⟩
  | botSome hv hv' he hc ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      refine ⟨(BC.Compat.wellFormed_iff hD hc).mp h.1, ?_⟩
      intro u hu
      cases hu
      exact ih (h.2 _ rfl)

private theorem ending_child {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v v' u' : Value} {e : PathElem} (he : Value.EndLifetimes D Γ v v')
    (hg : v'.childAt e = some u') :
    ∃ u, v.childAt e = some u ∧ Value.EndLifetimes D Γ u u' := by
  cases he with
  | symbolic hv hv' => subst hv'; simp [Value.childAt] at hg
  | ifThenElse hv hv' he ht =>
      subst hv; subst hv'
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hg
          subst u'
          exact ⟨_, rfl, he⟩
      | var | deref | loan | bot | cycle | field => simp [Value.childAt] at hg
  | resBorrow hv hv' hp hlen hs hf | cyclicResBorrow hv hv' hp hlen hs hf =>
      subst hv'; simp [Value.childAt] at hg
  | activatedResBorrow hv hv' hp hf he
  | resLoan hv hv' hp he hf hlen hs
  | activatedResLoan hv hv' hp hc hf he
  | cyclicResLoan hv hv' hf hlen hs he =>
      subst hv; subst hv'
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hg
          subst u'
          exact ⟨_, rfl, he⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hg
  | lit hv hv' => subst hv'; simp [Value.childAt] at hg
  | var hv hv' he =>
      subst hv; subst hv'
      rename_i vi vi' name
      have hh : e = .var ∧ u' = vi' := by unfold Value.childAt at hg; grind
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨vi, rfl, he⟩
  | @tuple vs₀ vs₁ vs vs' hv hv' hlen he =>
      subst hv; subst hv'
      cases e with
      | deref => simp [Value.childAt] at hg
      | loan => simp [Value.childAt] at hg
      | bot => simp [Value.childAt] at hg
      | var => simp [Value.childAt] at hg
      | cycle => simp [Value.childAt] at hg
      | ifThenElse => simp [Value.childAt] at hg
      | field i =>
          simp only [Value.childAt] at hg
          obtain ⟨hi', hget⟩ := List.getElem?_eq_some_iff.mp hg
          have hi : i < vs.length := by omega
          exact ⟨vs[i], List.getElem?_eq_getElem hi, hget ▸ he i hi⟩
  | mutLoan hv hv' he hlen hes => subst hv'; simp [Value.childAt] at hg
  | mutBorrow hv hv' hp he =>
      subst hv; subst hv'
      rename_i vi vi' ℓ α₀ α τ τ'
      have hh : e = .deref ∧ u' = vi' := by unfold Value.childAt at hg; grind
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨vi, rfl, he⟩
  | deadMutBorrowNone hv hv' hp hc => subst hv'; simp [Value.childAt] at hg
  | deadMutBorrowSome hv hv' hp hc he =>
      subst hv; subst hv'
      rename_i vi vi' α τ_p τ'_p τ_c τ'_c
      have hh : e = .bot ∧ u' = vi' := by unfold Value.childAt at hg; grind
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨vi, rfl, he⟩
  | cyclicMutLoan hv hv' he hlen hes => subst hv'; simp [Value.childAt] at hg
  | cyclicMutBorrow hv hv' hp hc he =>
      subst hv; subst hv'
      rename_i vi vi' ℓ β τ_p τ'_p τ_c τ'_c
      have hh : e = .cycle ∧ u' = vi' := by unfold Value.childAt at hg; grind
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨vi, rfl, he⟩
  | virtualMutLoan hv hv' he ht hlen hes =>
      subst hv; subst hv'
      rename_i vi vi' α₀ α τ τ' ts ts'
      have hh : e = .loan ∧ u' = vi' := by unfold Value.childAt at hg; grind
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨vi, rfl, he⟩
  | fakeMutLoan hv hv' he =>
      subst hv; subst hv'
      rename_i vi vi' α
      have hh : e = .loan ∧ u' = vi' := by unfold Value.childAt at hg; grind
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨vi, rfl, he⟩
  | shrLoan hv hv' he =>
      subst hv; subst hv'
      rename_i vi vi' vis ℓ α
      have hh : e = .loan ∧ u' = vi' := by unfold Value.childAt at hg; grind
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨vi, rfl, he⟩
  | shrBorrow hv hv' he₀ he => subst hv'; simp [Value.childAt] at hg
  | deadShrBorrowNone hv hv' he => subst hv'; simp [Value.childAt] at hg
  | deadShrBorrowSome hv hv' ht he =>
      subst hv; subst hv'
      rename_i vi vi' α τ τ'
      have hh : e = .bot ∧ u' = vi' := by unfold Value.childAt at hg; grind
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨vi, rfl, he⟩
  | box hv hv' he =>
      subst hv; subst hv'
      rename_i vi vi'
      have hh : e = .deref ∧ u' = vi' := by unfold Value.childAt at hg; grind
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨vi, rfl, he⟩
  | @adt v₀ v₁ T tag αs ts ts' vs vs' hv hv' hlenτ hts hlenv hvs
  | @cons v₀ v₁ T tag ts ts' vs vs' hv hv' hlenτ hts hlenv hvs =>
      subst hv; subst hv'
      cases e with
      | deref => simp [Value.childAt] at hg
      | loan => simp [Value.childAt] at hg
      | bot => simp [Value.childAt] at hg
      | var => simp [Value.childAt] at hg
      | cycle => simp [Value.childAt] at hg
      | ifThenElse => simp [Value.childAt] at hg
      | field i =>
          simp only [Value.childAt] at hg
          obtain ⟨hi', hget⟩ := List.getElem?_eq_some_iff.mp hg
          have hi : i < vs.length := by omega
          exact ⟨vs[i], List.getElem?_eq_getElem hi, hget ▸ hvs i hi⟩
  | botNone hv hv' hc => subst hv'; simp [Value.childAt] at hg
  | botSome hv hv' he hc =>
      subst hv; subst hv'
      rename_i vi vi' τ τ'
      have hh : e = .bot ∧ u' = vi' := by unfold Value.childAt at hg; grind
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨vi, rfl, he⟩

theorem Value.EndLifetimes.read_inv {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v v' u' : Value} {P : PathElems} (he : Value.EndLifetimes D Γ v v') (hr : Read v' P u') :
    ∃ u, Read v P u ∧ Value.EndLifetimes D Γ u u' := by
  induction P generalizing v v' with
  | nil =>
      have hu := hr.det (.base rfl rfl)
      subst u'
      exact ⟨v, .base rfl rfl, he⟩
  | cons e P ih =>
      obtain ⟨child', hg, hrest⟩ := Read.cons_iff.mp hr
      obtain ⟨child, hg₀, he₀⟩ := ending_child he hg
      obtain ⟨u, hu, he_u⟩ := ih he₀ hrest
      exact ⟨u, Read.cons_iff.mpr ⟨child, hg₀, hu⟩, he_u⟩

theorem Value.EndLifetimes.ctorWf {D : BC.DeclCtx} {δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v') (hD : D.WellFormed)
    (hc : v.CtorWf D δ) (hn : v.noLifetimeFor Γ) : v'.CtorWf D δ := by
  intro T tag cons αs ts vs hvalue
  cases he with
  | symbolic hv hv' | ifThenElse hv hv' => subst hv'; cases hvalue
  | resBorrow hv hv' | activatedResBorrow hv hv' | cyclicResBorrow hv hv'
  | resLoan hv hv' | activatedResLoan hv hv' | cyclicResLoan hv hv' =>
      subst hv'; cases hvalue
  | lit hv hv' => subst hv'; cases hvalue
  | var hv hv' he => subst hv'; cases hvalue
  | tuple hv hv' hlen hes => subst hv'; cases hvalue
  | mutLoan hv hv' he hlen hes => subst hv'; cases hvalue
  | mutBorrow hv hv' hp he => subst hv'; cases hvalue
  | deadMutBorrowNone hv hv' hp hc => subst hv'; cases hvalue
  | deadMutBorrowSome hv hv' hp hc he => subst hv'; cases hvalue
  | cyclicMutLoan hv hv' he hlen hes => subst hv'; cases hvalue
  | cyclicMutBorrow hv hv' hp hc he => subst hv'; cases hvalue
  | virtualMutLoan hv hv' he ht hlen hes => subst hv'; cases hvalue
  | fakeMutLoan hv hv' he => subst hv'; cases hvalue
  | shrLoan hv hv' he => subst hv'; cases hvalue
  | shrBorrow hv hv' he₀ he => subst hv'; cases hvalue
  | deadShrBorrowNone hv hv' he => subst hv'; cases hvalue
  | deadShrBorrowSome hv hv' ht he => subst hv'; cases hvalue
  | box hv hv' he => subst hv'; cases hvalue
  | @adt v₀ v₁ T₀ tag₀ αs₀ ts₀ ts₁ vs₀ vs₁ hv hv' hlenτ hts hlenv hvs =>
      subst hv; subst hv'
      injection hvalue with hT htag hcons hα hts' hvs'
      subst T; subst tag; subst cons; subst αs; subst ts; subst vs
      have hctor := hc rfl
      simp only [Value.noLifetimeFor] at hn
      have hector : (BC.Value.cons T₀ tag₀ ts₀ (vs₀.map Value.toBC)).EndLifetimes D Γ
          (.cons T₀ tag₀ ts₁ (vs₁.map Value.toBC)) := by
        refine .cons rfl rfl hlenτ ?_ (by simpa only [List.length_map] using hlenv) ?_
        · intro i hi
          exact ((hts i hi).wellFormed_compat hD).2
            ((BC.Value.WellFormed.cons_iff.mp hctor).1 _ (List.getElem_mem hi))
        · intro i hi
          have hiv : i < vs₀.length := by simpa only [List.length_map] using hi
          simpa only [List.getElem_map] using (hvs i hiv).toBC (hn _ (List.getElem_mem hiv))
      exact (hector.wellFormed_compat hD).1.mp hctor
  | @cons v₀ v₁ T₀ tag₀ ts₀ ts₁ vs₀ vs₁ hv hv' hlenτ hts hlenv hvs =>
      subst hv; subst hv'
      injection hvalue with hT htag hcons hα hts' hvs'
      subst T; subst tag; subst cons; subst αs; subst ts; subst vs
      have hctor := hc rfl
      simp only [Value.noLifetimeFor] at hn
      have hector : (BC.Value.cons T₀ tag₀ ts₀ (vs₀.map Value.toBC)).EndLifetimes D Γ
          (.cons T₀ tag₀ ts₁ (vs₁.map Value.toBC)) := by
        refine .cons rfl rfl hlenτ hts (by simpa only [List.length_map] using hlenv) ?_
        intro i hi
        have hiv : i < vs₀.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using (hvs i hiv).toBC (hn _ (List.getElem_mem hiv))
      exact (hector.wellFormed_compat hD).1.mp hctor
  | botNone hv hv' hc => subst hv'; cases hvalue
  | botSome hv hv' he hc => subst hv'; cases hvalue

private theorem ending_copyView {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v') (hD : D.WellFormed)
    (h : MemoryFacts D Δ v) :
    ∀ {ℓ P α₀ τ₀ α τ}, v' = .shrBorrow ℓ P α₀ τ₀ α τ →
      τ₀.WellFormed D Δ.toBC ∧ BC.Compat D τ₀ τ := by
  intro ℓ P α₀ τ₀ α τ hvalue
  cases he with
  | symbolic hv hv' | ifThenElse hv hv' => subst hv'; cases hvalue
  | resBorrow hv hv' | activatedResBorrow hv hv' | cyclicResBorrow hv hv'
  | resLoan hv hv' | activatedResLoan hv hv' | cyclicResLoan hv hv' =>
      subst hv'; cases hvalue
  | lit hv hv' => subst hv'; cases hvalue
  | var hv hv' he => subst hv'; cases hvalue
  | tuple hv hv' hlen hes => subst hv'; cases hvalue
  | mutLoan hv hv' he hlen hes => subst hv'; cases hvalue
  | mutBorrow hv hv' hp he => subst hv'; cases hvalue
  | deadMutBorrowNone hv hv' hp hc => subst hv'; cases hvalue
  | deadMutBorrowSome hv hv' hp hc he => subst hv'; cases hvalue
  | cyclicMutLoan hv hv' he hlen hes => subst hv'; cases hvalue
  | cyclicMutBorrow hv hv' hp hc he => subst hv'; cases hvalue
  | virtualMutLoan hv hv' he ht hlen hes => subst hv'; cases hvalue
  | fakeMutLoan hv hv' he => subst hv'; cases hvalue
  | shrLoan hv hv' he => subst hv'; cases hvalue
  | shrBorrow hv hv' he₀ he =>
      subst hv; subst hv'
      cases hvalue
      obtain ⟨hτ₀, hc⟩ := h.layout.copyView rfl
      have ha := h.annotations
      simp only [Value.AnnotationsWf] at ha
      have hc₀ := (he₀.wellFormed_compat hD).2 hτ₀
      have hc₁ := (he.wellFormed_compat hD).2 ha.2
      exact ⟨(he₀.wellFormed_compat hD).1.mp hτ₀, hc₀.symm.trans (hc.trans hc₁)⟩
  | deadShrBorrowNone hv hv' he => subst hv'; cases hvalue
  | deadShrBorrowSome hv hv' ht he => subst hv'; cases hvalue
  | box hv hv' he => subst hv'; cases hvalue
  | adt hv hv' hlenτ hts hlenv hvs => subst hv'; cases hvalue
  | cons hv hv' hlenτ hts hlenv hvs => subst hv'; cases hvalue
  | botNone hv hv' hc => subst hv'; cases hvalue
  | botSome hv hv' he hc => subst hv'; cases hvalue

theorem Value.EndLifetimes.ctorDeclared {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v')
    (hd : v.CtorDeclared D) : v'.CtorDeclared D := by
  intro T tag cons αs ts vs hvalue
  cases he with
  | symbolic hv hv' | ifThenElse hv hv' => subst hv'; cases hvalue
  | resBorrow hv hv' | activatedResBorrow hv hv' | cyclicResBorrow hv hv'
  | resLoan hv hv' | activatedResLoan hv hv' | cyclicResLoan hv hv' =>
      subst hv'; cases hvalue
  | lit hv hv' => subst hv'; cases hvalue
  | var hv hv' he => subst hv'; cases hvalue
  | tuple hv hv' hlen hes => subst hv'; cases hvalue
  | mutLoan hv hv' he hlen hes => subst hv'; cases hvalue
  | mutBorrow hv hv' hp he => subst hv'; cases hvalue
  | deadMutBorrowNone hv hv' hp hc => subst hv'; cases hvalue
  | deadMutBorrowSome hv hv' hp hc he => subst hv'; cases hvalue
  | cyclicMutLoan hv hv' he hlen hes => subst hv'; cases hvalue
  | cyclicMutBorrow hv hv' hp hc he => subst hv'; cases hvalue
  | virtualMutLoan hv hv' he ht hlen hes => subst hv'; cases hvalue
  | fakeMutLoan hv hv' he => subst hv'; cases hvalue
  | shrLoan hv hv' he => subst hv'; cases hvalue
  | shrBorrow hv hv' he₀ he => subst hv'; cases hvalue
  | deadShrBorrowNone hv hv' he => subst hv'; cases hvalue
  | deadShrBorrowSome hv hv' ht he => subst hv'; cases hvalue
  | box hv hv' he => subst hv'; cases hvalue
  | adt hv hv' hlenτ hts hlenv hvs =>
      subst hv; subst hv'
      cases hvalue
      obtain ⟨Td, hTd, ha⟩ := hd rfl
      refine ⟨Td, hTd, ?_⟩
      simpa only [Value.operandLifetimes, Option.getD_some, BC.endLftArgs, List.length_map] using ha
  | cons hv hv' hlenτ hts hlenv hvs =>
      subst hv; subst hv'
      cases hvalue
      exact hd rfl
  | botNone hv hv' hc => subst hv'; cases hvalue
  | botSome hv hv' he hc => subst hv'; cases hvalue

theorem Value.EndLifetimes.declared {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v')
    (hd : OperandPreservation.Declared D v) : OperandPreservation.Declared D v' := by
  intro P T tag cons αs ts vs hr
  obtain ⟨u, hu, he_u⟩ := he.read_inv hr
  have huDecl : u.CtorDeclared D := by
    intro T tag cons αs ts vs hvalue
    exact hd (hu.append (.base rfl hvalue.symm))
  exact he_u.ctorDeclared huDecl rfl

theorem Value.EndLifetimes.memoryWf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v') (hD : D.WellFormed)
    (hm : v.MemoryWf D Δ) (hn : v.noLifetimeFor Γ) : v'.MemoryWf D Δ := by
  constructor
  intro P u' hr
  obtain ⟨u, hu, he_u⟩ := he.read_inv hr
  have hmu := hm.read hu
  have hnu := hn.read hu
  have hbc := he_u.toBC hnu
  have hnewBC : ∀ {Q x}, Read u' Q x → x.toBC.WellFormed D Δ.toBC := by
    intro Q x hx
    obtain ⟨x₀, hx₀, he_x⟩ := he_u.read_inv hx
    exact ((he_x.toBC (hnu.read hx₀)).wellFormed_compat hD).1.mp (hmu.atRead hx₀).layout.bcWf
  obtain ⟨w, hrel⟩ := ToLLBC.exists D Δ u
  have hrel' := he_u.toLLBC hD hmu.root.annotations hrel
  apply MemoryFacts.of_shape_layout hD
    (he_u.declared (OperandPreservation.LayoutTree.declared hmu.layout))
    hbc.shape.symm hmu hrel hrel' rfl hnewBC
    (he_u.annotationsWf hD hmu.root.annotations) (he_u.ctorWf hD hmu.root.ctor hnu)
    (ending_copyView he_u hD hmu.root)
  intros; rename_i heq
  subst u'
  cases he_u with
  | resLoan hs ht hp hc hf hlen hts =>
      subst u
      cases ht
      have hcurrent := (hc.toBC (hnu.read (.resLoan rfl rfl (.base rfl rfl)))).wellFormed_compat
        (Δ := Δ.toBC) hD
      have hcurrentWf := (hmu.read (.resLoan rfl rfl (.base rfl rfl))).root.layout.bcWf
      have hannotations := hmu.root.annotations
      simp only [Value.AnnotationsWf] at hannotations
      have hfutureWf := hannotations.2.1
      exact (hcurrent.2 hcurrentWf).symm.trans
        ((hmu.root.layout.reservedCopyView rfl).trans
          ((hf.wellFormed_compat hD).2 hfutureWf))
  | lit hs ht | symbolic hs ht | ifThenElse hs ht
  | var hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrowNone hs ht | deadMutBorrowSome hs ht | cyclicMutLoan hs ht
  | cyclicMutBorrow hs ht | virtualMutLoan hs ht | fakeMutLoan hs ht | shrLoan hs ht
  | shrBorrow hs ht | deadShrBorrowNone hs ht | deadShrBorrowSome hs ht | box hs ht
  | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | resBorrow hs ht
  | cyclicResBorrow hs ht | cyclicResLoan hs ht | activatedResLoan hs ht
  | activatedResBorrow hs ht => cases ht

theorem Env.EndLifetimes.memory {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (he : Env.EndLifetimes D Γ Ω Ω') (hm : ReorgMemory D Δ Ω)
    (hn : Ω.noLifetimeFor Γ) : ReorgMemory D Δ Ω' := by
  apply ReorgMemory.of_bindings hm.declsWf
  intro b v hv
  obtain ⟨i, hi', hget⟩ := List.getElem_of_mem hv
  have hi : i < Ω.bindings.length := by simpa only [he.2.length_eq] using hi'
  obtain ⟨hbind, hend⟩ := he.2.get hi hi'
  have hmem : Ω.bindings[i].2.MemoryWf D Δ := hm.binding (List.getElem_mem hi)
  have hno := hn Ω.bindings[i] (List.getElem_mem hi)
  simpa only [List.get_eq_getElem, hget] using hend.memoryWf hm.declsWf hmem hno

theorem bc_lifetime_compat {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {τ : BC.Value}
    (hw : τ.WellFormed D δ) : BC.Compat D τ (τ.substLifetimes σ) := by
  induction τ using BC.Value.induct with
  | lit l => exact .refl (by simp [BC.Value.substLifetimes])
  | symbolic s l => exact .refl (by simp [BC.Value.substLifetimes])
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      have hw := BC.Value.WellFormed.ifThenElse_iff.mp hw
      have h₀ := ih₀ hw.2.1
      have h₁ := ih₁ hw.2.2
      simp only [BC.Value.substLifetimes]
      exact (BC.Compat.ifThenElse rfl h₀ (hw.1.symm.trans h₀)).trans
        (BC.Compat.ifThenElse rfl (.refl rfl)
          (h₁.symm.trans (hw.1.symm.trans h₀))).symm
  | var a => exact .refl (by simp [BC.Value.substLifetimes])
  | tuple ts ih =>
      simp only [BC.Value.WellFormed] at hw
      simp only [BC.Value.substLifetimes]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
  | mutBorrow α p c ihp ihc =>
      obtain ⟨hpc, hp, hc⟩ := BC.Value.WellFormed.mutBorrow_iff.mp hw
      simp only [BC.Value.substLifetimes]
      exact .mutBorrow rfl rfl (ihp hp) (ihc hc)
  | resBorrow α p β f ihp ihf =>
      obtain ⟨hpf, hp, hf⟩ := BC.Value.WellFormed.resBorrow_iff.mp hw
      simp only [BC.Value.substLifetimes]
      exact (BC.Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hf) (ihp hp))).trans
        (BC.Compat.resBorrow rfl (.refl rfl)).symm
  | resLoan α p c β f ihp ihc ihf =>
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := BC.Value.WellFormed.resLoan_iff.mp hw
      have hpc' := (ihp hp).symm.trans (hpc.trans (ihc hc))
      have hcf := hpc.symm.trans hpf
      have hcf' := (ihc hc).symm.trans (hcf.trans (ihf hf))
      simp only [BC.Value.substLifetimes]
      exact (BC.Compat.resLoan rfl hpc hcf (ihc hc)).trans
        (BC.Compat.resLoan rfl hpc' hcf' (.refl rfl)).symm
  | shrBorrow α τ ih =>
      simp only [BC.Value.WellFormed] at hw
      simp only [BC.Value.substLifetimes]
      exact .shrBorrow rfl rfl (ih hw)
  | mutLoan α τ ih =>
      simp only [BC.Value.WellFormed] at hw
      simp only [BC.Value.substLifetimes]
      exact (BC.Compat.mutLoan rfl (ih hw)).trans (BC.Compat.mutLoan rfl (.refl rfl)).symm
  | shrLoan α τ ih =>
      simp only [BC.Value.WellFormed] at hw
      simp only [BC.Value.substLifetimes]
      exact (BC.Compat.shrLoan rfl (ih hw)).trans (BC.Compat.shrLoan rfl (.refl rfl)).symm
  | box τ ih =>
      simp only [BC.Value.WellFormed] at hw
      simp only [BC.Value.substLifetimes]
      exact .box rfl rfl (ih hw)
  | adt T αs ts ih =>
      have hargs := (BC.Value.WellFormed.adt_iff.mp hw).2
      simp only [BC.Value.substLifetimes]
      refine .adt rfl rfl (by simp) (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi) (hargs _ (List.getElem_mem hi))
  | cons T n ts vs iht ihv =>
      obtain ⟨hargs, hfields, hvalues⟩ := BC.Value.WellFormed.cons_iff.mp hw
      have hheader : List.Forall₂ (BC.Compat D) ts (ts.map (BC.Value.substLifetimes σ)) := by
        apply List.forall₂_of_length_eq_of_get (by simp)
        intro i hi hi'
        simpa only [List.get_eq_getElem, List.getElem_map] using
          iht _ (List.getElem_mem hi) (hargs _ (List.getElem_mem hi))
      have hv : List.Forall₂ (BC.Compat D) vs (vs.map (BC.Value.substLifetimes σ)) := by
        apply List.forall₂_of_length_eq_of_get (by simp)
        intro i hi hi'
        simpa only [List.get_eq_getElem, List.getElem_map] using
          ihv _ (List.getElem_mem hi) (hvalues _ (List.getElem_mem hi))
      have hw' := cons_wf_transport hD hw hheader hv
      have hshape : (BC.Value.cons T n ts vs).shape =
          (BC.Value.cons T n
            (ts.map (BC.Value.substLifetimes σ)) (vs.map (BC.Value.substLifetimes σ))).shape := by
        simp only [BC.Value.shape]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i hi hi'
          have hit : i < ts.length := by simpa only [List.length_map] using hi
          simpa only [List.getElem_map] using
            (iht _ (List.getElem_mem hit) (hargs _ (List.getElem_mem hit))).toShape
      simpa only [BC.Value.substLifetimes] using BC.Compat.ofShape hw hw' hshape
  | bot τ ih =>
      simp only [BC.Value.WellFormed] at hw
      simp only [BC.Value.substLifetimes]
      exact (BC.Compat.bot rfl (ih hw)).trans (BC.Compat.bot rfl (.refl rfl)).symm

private theorem latest_subst (σ : Lifetime → Lifetime) (τ : BC.Value) (ts : List BC.Value) :
    (latestFuture τ ts).substLifetimes σ =
      latestFuture (τ.substLifetimes σ) (ts.map (BC.Value.substLifetimes σ)) := by
  induction ts generalizing τ with
  | nil => rfl
  | cons t ts ih => exact ih t

theorem Value.toBC_substLifetimes_eq (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).toBC = v.toBC.substLifetimes σ := by
  cases v with
  | resBorrow res =>
      cases res with
      | false => simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, latest_subst]
      | true => simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, latest_subst]
  | cyclicResBorrow =>
      simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, latest_subst]
  | activatedResBorrow | activatedResLoan =>
      simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes]
  | resLoan res ℓ α₀ α p vc vis β₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false => simp [Value.substLifetimes, Value.toBC, latest_subst]
          | true => simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, latest_subst]
      | true =>
          simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, latest_subst,
            Value.toBC_substLifetimes_eq σ vc]
  | cyclicResLoan vis ℓ β₀ β f ts vc =>
      cases vis with
      | false => simp [Value.substLifetimes, Value.toBC, latest_subst]
      | true => simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, latest_subst]
  | lit l =>
      simp only [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes]
  | symbolic s l =>
      simp only [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes]
  | ifThenElse s b v τ =>
      cases b with
      | false =>
          simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes,
            Value.toBC_substLifetimes_eq σ v]
      | true =>
          simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes,
            Value.toBC_substLifetimes_eq σ v]
  | var a v => simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes]
  | tuple vs =>
      simp only [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, List.map_map, Function.comp_def]
      apply congrArg BC.Value.tuple
      apply List.map_congr_left
      intro u hu
      exact Value.toBC_substLifetimes_eq σ u
  | mutLoan vis ℓ α₀ α τ ts =>
      cases vis with
      | false => simp [Value.substLifetimes, Value.toBC, latest_subst]
      | true => simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, latest_subst]
  | mutBorrow ℓ α₀ α τ v =>
      simp only [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, Value.toBC_substLifetimes_eq σ v]
  | deadMutBorrow α p c ov =>
      cases ov with
      | none => simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes]
      | some v => simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes]
  | cyclicMutLoan vis ℓ α τ ts =>
      cases vis with
      | false => simp [Value.substLifetimes, Value.toBC, latest_subst]
      | true => simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, latest_subst]
  | cyclicMutBorrow ℓ β p c v =>
      simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes]
  | virtualMutLoan α₀ α v τ ts =>
      simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, latest_subst]
  | fakeMutLoan α v =>
      simp only [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, Value.toBC_substLifetimes_eq σ v]
  | shrLoan vis ℓ α v =>
      cases vis with
      | false => simpa only [Value.substLifetimes, Value.toBC] using Value.toBC_substLifetimes_eq σ v
      | true =>
          simp only [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, Value.toBC_substLifetimes_eq σ v]
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes]
  | deadShrBorrow α τ ov =>
      cases ov with
      | none => simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes]
      | some v => simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes]
  | box v =>
      simp only [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, Value.toBC_substLifetimes_eq σ v]
  | adt T tag cons αs ts vs =>
      cases cons with
      | false =>
          cases αs with
          | none => simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes]
          | some as => simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes]
      | true =>
          simp only [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes, List.map_map, Function.comp_def]
          apply congrArg (BC.Value.cons T tag (ts.map (BC.Value.substLifetimes σ)))
          apply List.map_congr_left
          intro u hu
          exact Value.toBC_substLifetimes_eq σ u
  | bot ov τ =>
      cases ov with
      | none => simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes]
      | some v => simp [Value.substLifetimes, Value.toBC, BC.Value.substLifetimes]
termination_by sizeOf v

theorem Value.childAt_substLifetimes (σ : Lifetime → Lifetime) (v : Value) (e : PathElem) :
    (v.substLifetimes σ).childAt e = (v.childAt e).map (Value.substLifetimes σ) := by
  cases v with
  | symbolic => simp [Value.substLifetimes, Value.childAt]
  | ifThenElse =>
      cases e with
      | var | deref | bot | cycle | field | loan | ifThenElse =>
          simp [Value.substLifetimes, Value.childAt]
  | resBorrow | cyclicResBorrow =>
      simp [Value.substLifetimes, Value.childAt]
  | activatedResBorrow | activatedResLoan | resLoan | cyclicResLoan =>
      cases e with
      | var | deref | bot | cycle | field | loan | ifThenElse =>
          simp [Value.substLifetimes, Value.childAt]
  | lit l => simp [Value.substLifetimes, Value.childAt]
  | mutLoan vis ℓ α₀ α τ ts => simp [Value.substLifetimes, Value.childAt]
  | cyclicMutLoan vis ℓ α τ ts => simp [Value.substLifetimes, Value.childAt]
  | shrBorrow ℓ P α₀ τ₀ α τ => simp [Value.substLifetimes, Value.childAt]
  | var a v =>
      simp only [Value.substLifetimes]
      cases e with
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | var => rfl
      | cycle | ifThenElse => rfl
      | field i => rfl
  | mutBorrow ℓ α₀ α τ v =>
      simp only [Value.substLifetimes]
      cases e with
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | var => rfl
      | cycle | ifThenElse => rfl
      | field i => rfl
  | deadMutBorrow α p c ov =>
      cases ov with
      | none => simp [Value.substLifetimes, Value.childAt]
      | some v =>
          simp only [Value.substLifetimes]
          cases e with
          | deref => rfl
          | loan => rfl
          | bot => rfl
          | var => rfl
          | cycle | ifThenElse => rfl
          | field i => rfl
  | cyclicMutBorrow ℓ β p c v =>
      simp only [Value.substLifetimes]
      cases e with
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | var => rfl
      | cycle | ifThenElse => rfl
      | field i => rfl
  | virtualMutLoan α₀ α v τ ts =>
      simp only [Value.substLifetimes]
      cases e with
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | var => rfl
      | cycle | ifThenElse => rfl
      | field i => rfl
  | fakeMutLoan α v =>
      simp only [Value.substLifetimes]
      cases e with
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | var => rfl
      | cycle | ifThenElse => rfl
      | field i => rfl
  | shrLoan vis ℓ α v =>
      simp only [Value.substLifetimes]
      cases e with
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | var => rfl
      | cycle | ifThenElse => rfl
      | field i => rfl
  | deadShrBorrow α τ ov =>
      cases ov with
      | none => simp [Value.substLifetimes, Value.childAt]
      | some v =>
          simp only [Value.substLifetimes]
          cases e with
          | deref => rfl
          | loan => rfl
          | bot => rfl
          | var => rfl
          | cycle | ifThenElse => rfl
          | field i => rfl
  | box v =>
      simp only [Value.substLifetimes]
      cases e with
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | var => rfl
      | cycle | ifThenElse => rfl
      | field i => rfl
  | bot ov τ =>
      cases ov with
      | none => simp [Value.substLifetimes, Value.childAt]
      | some v =>
          simp only [Value.substLifetimes]
          cases e with
          | deref => rfl
          | loan => rfl
          | bot => rfl
          | var => rfl
          | cycle | ifThenElse => rfl
          | field i => rfl
  | tuple vs =>
      simp only [Value.substLifetimes]
      cases e with
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | var => rfl
      | cycle | ifThenElse => rfl
      | field i => simp [Value.childAt, List.getElem?_map]
  | adt T tag cons αs ts vs =>
      simp only [Value.substLifetimes]
      cases e with
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | var => rfl
      | cycle | ifThenElse => rfl
      | field i => simp [Value.childAt, List.getElem?_map]

theorem Value.substLifetimes_read_inv (σ : Lifetime → Lifetime)
    {v u' : Value} {P : PathElems} (hr : Read (v.substLifetimes σ) P u') :
    ∃ u, Read v P u ∧ u.substLifetimes σ = u' := by
  induction P generalizing v with
  | nil =>
      have he := hr.det (.base rfl rfl)
      exact ⟨v, .base rfl rfl, he.symm⟩
  | cons e P ih =>
      obtain ⟨child', hg, hrest⟩ := Read.cons_iff.mp hr
      rw [Value.childAt_substLifetimes] at hg
      obtain ⟨child, hchild, he⟩ := Option.map_eq_some_iff.mp hg
      subst child'
      obtain ⟨u, hu, he_u⟩ := ih hrest
      exact ⟨u, Read.cons_iff.mpr ⟨child, hchild, hu⟩, he_u⟩

private theorem lifetime_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {τ : BC.Value} (hw : τ.WellFormed D Δ.toBC) :
    BC.Compat D (τ.subst Δ.layoutSubst) ((τ.substLifetimes σ).subst Δ.layoutSubst) :=
  Call.compat_subst hD hw.arityOk (bc_lifetime_compat hD σ hw)

theorem ToLLBC.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value} {w : LLBC.Value}
    (hr : ToLLBC D Δ v w) (hD : D.WellFormed) (hm : v.MemoryWf D Δ) (σ : Lifetime → Lifetime) :
    ToLLBC D Δ (v.substLifetimes σ) w := by
  induction hr with
  | symbolic hv hw =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      exact .symbolic rfl rfl
  | ifThenElse hv hr ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .ifThenElse rfl (ih (hm.read (.ifThenElse rfl rfl (.base rfl rfl))))
  | resBorrow hv hc hw =>
      subst hv; subst hw
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      simp only [Value.substLifetimes]
      exact .resBorrow rfl ((lifetime_compat hD σ ha.1).symm.trans hc) rfl
  | cyclicResBorrow hv hc hw =>
      subst hv; subst hw
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      simp only [Value.substLifetimes]
      exact .cyclicResBorrow rfl ((lifetime_compat hD σ ha.1).symm.trans hc) rfl
  | activatedResBorrow hv hr ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .activatedResBorrow rfl (ih (hm.read (.activatedResBorrow rfl rfl (.base rfl rfl))))
  | activatedResLoan hv hr ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .activatedResLoan rfl (ih (hm.read (.activatedResLoan rfl rfl (.base rfl rfl))))
  | resLoan hv hr hc hw ih =>
      subst hv; subst hw
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      simp only [Value.substLifetimes]
      exact .resLoan rfl (ih (hm.read (.resLoan rfl rfl (.base rfl rfl))))
        ((lifetime_compat hD σ ha.2.1).symm.trans hc) rfl
  | cyclicResLoan hv hr hc hw ih =>
      subst hv; subst hw
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      simp only [Value.substLifetimes]
      exact .cyclicResLoan rfl (ih (hm.read (.cyclicResLoan rfl rfl (.base rfl rfl))))
        ((lifetime_compat hD σ ha.1).symm.trans hc) rfl
  | lit hv hw =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      exact .lit rfl rfl
  | var hv hr ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .var rfl (ih (hm.read (.var rfl rfl (.base rfl rfl))))
  | @tuple v w vs ws hv hw hlen hrs ih =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      rw [ToLLBC.cases_iff]
      refine ⟨ws, rfl, ?_⟩
      apply List.forall₂_of_length_eq_of_get (by simpa only [List.length_map] using hlen)
      intro i hi hiw
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      have hmi := hm.read (.fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl))
      simpa only [List.get_eq_getElem, List.getElem_map] using ih i hiv hmi
  | mutLoan hv hc hw =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      exact .mutLoan rfl ((lifetime_compat hD σ ha.1).symm.trans hc) rfl
  | mutBorrow hv hr hw ih =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      exact .mutBorrow rfl (ih (hm.read (.derefMutBorrow rfl rfl (.base rfl rfl)))) rfl
  | deadMutBorrowNone hv hc hw =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      have ht := hm.root.layout.bcWf
      simp only [Value.toBC] at ht
      refine .deadMutBorrowNone rfl ?_ rfl
      simpa only [BC.Value.substLifetimes] using (lifetime_compat hD σ ht).symm.trans hc
  | deadMutBorrowSome hv hr ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .deadMutBorrowSome rfl (ih (hm.read (.deadMutBorrow rfl rfl (.base rfl rfl))))
  | cyclicMutLoan hv hc hw =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      exact .cyclicMutLoan rfl ((lifetime_compat hD σ ha.1).symm.trans hc) rfl
  | cyclicMutBorrow hv hc hr hw ih =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      have ht := hm.root.layout.bcWf
      simp only [Value.toBC] at ht
      refine .cyclicMutBorrow rfl ?_ (ih (hm.read (.cyclicMutBorrow rfl rfl (.base rfl rfl)))) rfl
      simpa only [BC.Value.substLifetimes] using (lifetime_compat hD σ ht).symm.trans hc
  | virtualMutLoan hv hr ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .virtualMutLoan rfl (ih (hm.read (.virtualMutLoan rfl rfl (.base rfl rfl))))
  | fakeMutLoan hv hr ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .fakeMutLoan rfl (ih (hm.read (.fakeMutLoan rfl rfl (.base rfl rfl))))
  | shrLoan hv hr hw ih =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      exact .shrLoan rfl (ih (hm.read (.shrLoan rfl rfl (.base rfl rfl)))) rfl
  | shrBorrow hv hc hw =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      exact .shrBorrow rfl ((lifetime_compat hD σ ha.2).symm.trans hc) rfl
  | deadShrBorrowNone hv hc hw =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      have ht := hm.root.layout.bcWf
      simp only [Value.toBC] at ht
      refine .deadShrBorrowNone rfl ?_ rfl
      simpa only [BC.Value.substLifetimes] using (lifetime_compat hD σ ht).symm.trans hc
  | deadShrBorrowSome hv hr ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .deadShrBorrowSome rfl (ih (hm.read (.deadShrBorrow rfl rfl (.base rfl rfl))))
  | box hv hr hw ih =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      exact .box rfl (ih (hm.read (.derefBox rfl rfl (.base rfl rfl)))) rfl
  | @adt v w T tag cons αs ts ts_l vs ws hv hlent hlenv hts hvs hw ih =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      refine .adt rfl (by simpa only [List.length_map] using hlent)
        (by simpa only [List.length_map] using hlenv) ?_ ?_ rfl
      · intro i hi
        have hit : i < ts.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using
          (lifetime_compat hD σ (ha.1 _ (List.getElem_mem hit))).symm.trans (hts i hit)
      · intro i hi
        have hiv : i < vs.length := by simpa only [List.length_map] using hi
        have hmi := hm.read (.fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl))
        simpa only [List.getElem_map] using ih i hiv hmi
  | botNone hv hc hw =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      exact .botNone rfl ((lifetime_compat hD σ ha.1).symm.trans hc) rfl
  | botSome hv hr ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .botSome rfl (ih (hm.read (.bot rfl rfl (.base rfl rfl))))

private theorem bc_lifetime_wf {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {τ : BC.Value} (hw : τ.WellFormed D δ) :
    (τ.substLifetimes σ).WellFormed D δ :=
  (BC.Compat.wellFormed_iff hD (bc_lifetime_compat hD σ hw)).mp hw

private theorem annotations_map {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {ts : List BC.Value}
    (h : ∀ τ ∈ ts, τ.WellFormed D δ) :
    ∀ τ ∈ ts.map (BC.Value.substLifetimes σ), τ.WellFormed D δ := by
  intro τ hτ
  obtain ⟨τ₀, hmem, rfl⟩ := List.mem_map.mp hτ
  exact bc_lifetime_wf hD σ (h τ₀ hmem)

theorem Value.AnnotationsWf.substLifetimes {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {v : Value}
    (h : v.AnnotationsWf D δ) : (v.substLifetimes σ).AnnotationsWf D δ := by
  cases v with
  | symbolic => simp only [Value.substLifetimes, Value.AnnotationsWf]
  | ifThenElse =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨h.1.substLifetimes hD σ, bc_lifetime_wf hD σ h.2⟩
  | resBorrow | cyclicResBorrow =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wf hD σ h.1, bc_lifetime_wf hD σ h.2.1, annotations_map hD σ h.2.2⟩
  | activatedResBorrow =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wf hD σ h.1, bc_lifetime_wf hD σ h.2.1, h.2.2.substLifetimes hD σ⟩
  | resLoan =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wf hD σ h.1, bc_lifetime_wf hD σ h.2.1,
        annotations_map hD σ h.2.2.1, h.2.2.2.substLifetimes hD σ⟩
  | activatedResLoan =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wf hD σ h.1, bc_lifetime_wf hD σ h.2.1,
        bc_lifetime_wf hD σ h.2.2.1, h.2.2.2.substLifetimes hD σ⟩
  | cyclicResLoan =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wf hD σ h.1, annotations_map hD σ h.2.1, h.2.2.substLifetimes hD σ⟩
  | lit l => simp [Value.substLifetimes, Value.AnnotationsWf]
  | var a v =>
      simp only [Value.AnnotationsWf] at h
      simpa only [Value.substLifetimes, Value.AnnotationsWf] using h.substLifetimes hD σ
  | tuple vs =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact (h v hv).substLifetimes hD σ
  | mutLoan vis ℓ α₀ α τ ts =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wf hD σ h.1, annotations_map hD σ h.2⟩
  | mutBorrow ℓ α₀ α τ v =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wf hD σ h.1, h.2.substLifetimes hD σ⟩
  | deadMutBorrow α p c ov =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf] at h
          simp only [Value.substLifetimes, Value.AnnotationsWf]
          exact ⟨bc_lifetime_wf hD σ h.1, bc_lifetime_wf hD σ h.2.1, fun u he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf] at h
          simp only [Value.substLifetimes, Value.AnnotationsWf]
          refine ⟨bc_lifetime_wf hD σ h.1, bc_lifetime_wf hD σ h.2.1, ?_⟩
          intro u he
          cases he
          exact (h.2.2 v rfl).substLifetimes hD σ
  | cyclicMutLoan vis ℓ α τ ts =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wf hD σ h.1, annotations_map hD σ h.2⟩
  | cyclicMutBorrow ℓ β p c v =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wf hD σ h.1, bc_lifetime_wf hD σ h.2.1, h.2.2.substLifetimes hD σ⟩
  | virtualMutLoan α₀ α v τ ts =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨h.1.substLifetimes hD σ, bc_lifetime_wf hD σ h.2.1, annotations_map hD σ h.2.2⟩
  | fakeMutLoan α v =>
      simp only [Value.AnnotationsWf] at h
      simpa only [Value.substLifetimes, Value.AnnotationsWf] using h.substLifetimes hD σ
  | shrLoan vis ℓ α v =>
      simp only [Value.AnnotationsWf] at h
      simpa only [Value.substLifetimes, Value.AnnotationsWf] using h.substLifetimes hD σ
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wf hD σ h.1, bc_lifetime_wf hD σ h.2⟩
  | deadShrBorrow α τ ov =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf] at h
          simp only [Value.substLifetimes, Value.AnnotationsWf]
          exact ⟨bc_lifetime_wf hD σ h.1, fun u he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf] at h
          simp only [Value.substLifetimes, Value.AnnotationsWf]
          refine ⟨bc_lifetime_wf hD σ h.1, ?_⟩
          intro u he
          cases he
          exact (h.2 v rfl).substLifetimes hD σ
  | box v =>
      simp only [Value.AnnotationsWf] at h
      simpa only [Value.substLifetimes, Value.AnnotationsWf] using h.substLifetimes hD σ
  | adt T tag cons αs ts vs =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      refine ⟨annotations_map hD σ h.1, ?_⟩
      intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact (h.2 v hv).substLifetimes hD σ
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf] at h
          simp only [Value.substLifetimes, Value.AnnotationsWf]
          exact ⟨bc_lifetime_wf hD σ h.1, fun u he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf] at h
          simp only [Value.substLifetimes, Value.AnnotationsWf]
          refine ⟨bc_lifetime_wf hD σ h.1, ?_⟩
          intro u he
          cases he
          exact (h.2 v rfl).substLifetimes hD σ
termination_by sizeOf v

theorem Value.CtorWf.substLifetimes {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {v : Value}
    (h : v.CtorWf D δ) : (v.substLifetimes σ).CtorWf D δ := by
  intro T tag cons αs ts vs he
  cases v with
  | symbolic | ifThenElse => simp [Value.substLifetimes] at he
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan =>
      simp [Value.substLifetimes] at he
  | lit l => simp [Value.substLifetimes] at he
  | var a v => simp [Value.substLifetimes] at he
  | tuple vs => simp [Value.substLifetimes] at he
  | mutLoan vis ℓ α₀ α τ ts => simp [Value.substLifetimes] at he
  | mutBorrow ℓ α₀ α τ v => simp [Value.substLifetimes] at he
  | deadMutBorrow α p c ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he
  | cyclicMutLoan vis ℓ α τ ts => simp [Value.substLifetimes] at he
  | cyclicMutBorrow ℓ β p c v => simp [Value.substLifetimes] at he
  | virtualMutLoan α₀ α v τ ts => simp [Value.substLifetimes] at he
  | fakeMutLoan α v => simp [Value.substLifetimes] at he
  | shrLoan vis ℓ α v => simp [Value.substLifetimes] at he
  | shrBorrow ℓ P α₀ τ₀ α τ => simp [Value.substLifetimes] at he
  | deadShrBorrow α τ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he
  | box v => simp [Value.substLifetimes] at he
  | adt T₀ tag₀ cons₀ αs₀ ts₀ vs₀ =>
      simp only [Value.substLifetimes] at he
      injection he with hT htag hcons hα hts hvs
      subst T; subst tag; subst cons; subst αs; subst ts; subst vs
      have hw := h rfl
      simpa only [BC.Value.substLifetimes, List.map_map, Function.comp_def, Value.toBC_substLifetimes_eq] using
        bc_lifetime_wf hD σ hw
  | bot ov τ =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he

private theorem renamed_copyView {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {v : Value} (h : MemoryFacts D Δ v) :
    ∀ {ℓ P α₀ τ₀ α τ}, v.substLifetimes σ = .shrBorrow ℓ P α₀ τ₀ α τ →
      τ₀.WellFormed D Δ.toBC ∧ BC.Compat D τ₀ τ := by
  intro ℓ P α₀ τ₀ α τ he
  cases v with
  | symbolic | ifThenElse => simp [Value.substLifetimes] at he
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan =>
      simp [Value.substLifetimes] at he
  | lit l => simp [Value.substLifetimes] at he
  | var a v => simp [Value.substLifetimes] at he
  | tuple vs => simp [Value.substLifetimes] at he
  | mutLoan vis ℓ α₀ α τ ts => simp [Value.substLifetimes] at he
  | mutBorrow ℓ α₀ α τ v => simp [Value.substLifetimes] at he
  | deadMutBorrow α p c ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he
  | cyclicMutLoan vis ℓ α τ ts => simp [Value.substLifetimes] at he
  | cyclicMutBorrow ℓ β p c v => simp [Value.substLifetimes] at he
  | virtualMutLoan α₀ α v τ ts => simp [Value.substLifetimes] at he
  | fakeMutLoan α v => simp [Value.substLifetimes] at he
  | shrLoan vis ℓ α v => simp [Value.substLifetimes] at he
  | shrBorrow k Q β₀ υ₀ β υ =>
      simp only [Value.substLifetimes] at he
      injection he with hk hQ hβ₀ hυ₀ hβ hυ
      subst ℓ; subst P; subst α₀; subst τ₀; subst α; subst τ
      obtain ⟨hw₀, hc⟩ := h.layout.copyView rfl
      have ha := h.annotations
      simp only [Value.AnnotationsWf] at ha
      exact ⟨bc_lifetime_wf hD σ hw₀,
        (bc_lifetime_compat hD σ hw₀).symm.trans (hc.trans (bc_lifetime_compat hD σ ha.2))⟩
  | deadShrBorrow α τ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he
  | box v => simp [Value.substLifetimes] at he
  | adt T tag cons αs ts vs => simp [Value.substLifetimes] at he
  | bot ov τ =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he

theorem Value.CtorDeclared.substLifetimes {D : BC.DeclCtx} {v : Value}
    (σ : Lifetime → Lifetime) (hd : v.CtorDeclared D) :
    (v.substLifetimes σ).CtorDeclared D := by
  intro T tag cons αs ts vs he
  cases v with
  | symbolic | ifThenElse => simp [Value.substLifetimes] at he
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan =>
      simp [Value.substLifetimes] at he
  | lit l => simp [Value.substLifetimes] at he
  | var a v => simp [Value.substLifetimes] at he
  | tuple vs => simp [Value.substLifetimes] at he
  | mutLoan vis ℓ α₀ α tf ts => simp [Value.substLifetimes] at he
  | mutBorrow ℓ α₀ α tp v => simp [Value.substLifetimes] at he
  | deadMutBorrow α tp tc ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he
  | cyclicMutLoan vis ℓ α tf ts => simp [Value.substLifetimes] at he
  | cyclicMutBorrow ℓ α tp tc v => simp [Value.substLifetimes] at he
  | virtualMutLoan α₀ α v tf ts => simp [Value.substLifetimes] at he
  | fakeMutLoan α v => simp [Value.substLifetimes] at he
  | shrLoan vis ℓ α v => simp [Value.substLifetimes] at he
  | shrBorrow ℓ P α₀ τ₀ α τ => simp [Value.substLifetimes] at he
  | deadShrBorrow α τ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he
  | box v => simp [Value.substLifetimes] at he
  | adt T₀ tag₀ cons₀ αs₀ ts₀ vs₀ =>
      simp only [Value.substLifetimes] at he
      injection he with hT htag hcons hα hts hvs
      subst T; subst tag; subst cons; subst αs; subst ts; subst vs
      obtain ⟨Td, hTd, ha⟩ := hd rfl
      refine ⟨Td, hTd, ?_⟩
      cases αs₀ with
      | none => exact ha
      | some as =>
          simpa only [Value.operandLifetimes, Option.map_some, Option.getD_some, List.length_map] using ha
  | bot ov τ =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he

theorem OperandPreservation.Declared.substLifetimes {D : BC.DeclCtx} {v : Value}
    (σ : Lifetime → Lifetime) (hd : OperandPreservation.Declared D v) :
    OperandPreservation.Declared D (v.substLifetimes σ) := by
  intro P T tag cons αs ts vs hr
  obtain ⟨u, hu, he⟩ := Value.substLifetimes_read_inv σ hr
  have huDecl : u.CtorDeclared D := by
    intro T tag cons αs ts vs hvalue
    exact hd (hu.append (.base rfl hvalue.symm))
  exact huDecl.substLifetimes σ he

theorem Value.MemoryWf.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {v : Value}
    (hm : v.MemoryWf D Δ) : (v.substLifetimes σ).MemoryWf D Δ := by
  constructor
  intro P u' hr
  obtain ⟨u, hu, he⟩ := Value.substLifetimes_read_inv σ hr
  subst u'
  have hmu := hm.read hu
  have hshape : u.toBC.shape = (u.substLifetimes σ).toBC.shape := by
    simpa only [Value.toBC_substLifetimes_eq] using (bc_lifetime_compat hD σ hmu.root.layout.bcWf).toShape
  have hnewBC : ∀ {Q x}, Read (u.substLifetimes σ) Q x → x.toBC.WellFormed D Δ.toBC := by
    intro Q x hx
    obtain ⟨x₀, hx₀, he⟩ := Value.substLifetimes_read_inv σ hx
    subst x
    simpa only [Value.toBC_substLifetimes_eq] using bc_lifetime_wf hD σ (hmu.atRead hx₀).layout.bcWf
  obtain ⟨w, hrel⟩ := ToLLBC.exists D Δ u
  have hrel' := hrel.substLifetimes hD hmu σ
  apply MemoryFacts.of_shape_layout hD
    (OperandPreservation.Declared.substLifetimes σ
      (OperandPreservation.LayoutTree.declared hmu.layout))
    hshape hmu hrel hrel' rfl hnewBC
    (hmu.root.annotations.substLifetimes hD σ) (Value.CtorWf.substLifetimes hD σ hmu.root.ctor)
    (renamed_copyView hD σ hmu.root)
  intros; rename_i heq
  cases u with
  | resLoan res ℓ a₀ a p c vis b₀ b f ts =>
      simp only [Value.substLifetimes, Value.resLoan.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
      rw [Value.toBC_substLifetimes_eq]
      have hcurrentWf := (hmu.read (.resLoan rfl rfl (.base rfl rfl))).root.layout.bcWf
      have hannotations := hmu.root.annotations
      simp only [Value.AnnotationsWf] at hannotations
      exact (bc_lifetime_compat hD σ hcurrentWf).symm.trans
        ((hmu.root.layout.reservedCopyView rfl).trans
          (bc_lifetime_compat hD σ hannotations.2.1))
  | deadMutBorrow a p c ov | deadShrBorrow a p ov | bot ov p =>
      cases ov with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at heq
      | some u => simp only [Value.substLifetimes, reduceCtorEq] at heq
  | lit | symbolic | ifThenElse | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | activatedResBorrow
  | cyclicResBorrow | resBorrow | activatedResLoan | cyclicResLoan | box | adt =>
      simp only [Value.substLifetimes, reduceCtorEq] at heq

theorem Env.bindings_substLifetimes_eq (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).bindings = Ω.bindings.map (fun p => (p.1, p.2.substLifetimes σ)) := by
  obtain ⟨es⟩ := Ω
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | frame => simpa [Env.substLifetimes, Env.bindings] using ih
      | binding b v => simpa [Env.substLifetimes, Env.bindings] using congrArg (List.cons (b, v.substLifetimes σ)) ih

theorem Env.frames_substLifetimes_eq (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).frames = Ω.frames := by
  obtain ⟨es⟩ := Ω
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | frame => simpa [Env.substLifetimes, Env.frames] using congrArg (List.cons true) ih
      | binding b v => simpa [Env.substLifetimes, Env.frames] using congrArg (List.cons false) ih

theorem ReorgMemory.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env}
    (h : ReorgMemory D Δ Ω) (σ : Lifetime → Lifetime) : ReorgMemory D Δ (Ω.substLifetimes σ) := by
  apply ReorgMemory.of_bindings h.declsWf
  intro b v hv
  rw [Env.bindings_substLifetimes_eq] at hv
  obtain ⟨⟨b₀, v₀⟩, hmem, he⟩ := List.mem_map.mp hv
  cases he
  exact (h.binding hmem).substLifetimes h.declsWf σ

theorem EnvToLLBC.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (hr : EnvToLLBC D Δ Ω_r Ω_l)
    (hm : ReorgMemory D Δ Ω_r) (σ : Lifetime → Lifetime) :
    EnvToLLBC D Δ (Ω_r.substLifetimes σ) Ω_l := by
  apply EnvToLLBC.of_frames_bindings
  · rw [Env.frames_substLifetimes_eq]
    exact hr.frames
  · have hb := hr.bindings
    rw [Env.bindings_substLifetimes_eq]
    apply List.forall₂_of_length_eq_of_get (by simpa only [List.length_map] using hb.length_eq)
    intro i hi hi'
    have hiv : i < Ω_r.bindings.length := by simpa only [List.length_map] using hi
    obtain ⟨hbind, hvalue⟩ := hb.get hiv hi'
    have hmem : Ω_r.bindings[i].2.MemoryWf D Δ := hm.binding (List.getElem_mem hiv)
    simpa only [List.get_eq_getElem, List.getElem_map] using
      And.intro hbind (hvalue.substLifetimes hm.declsWf hmem σ)

end BorrowCheck.LLBCA

end
