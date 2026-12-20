module

public import BorrowCheck.LLBC.Proofs.Sim.Translation.Erasure
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Preservation
@[expose] public section

namespace BorrowCheck.LLBCA

private theorem erase_ofOpt_subst (σ : BC.Subst) (o : Option Lifetime) :
    BC.LftVar.mapFree (fun _ => none) (BC.LftVar.subst σ (BC.LftVar.ofOpt o)) = none := by
  cases o with
  | none => rfl
  | some x =>
      cases h : σ.lftVars x with
      | none => simp [BC.LftVar.subst, BC.LftVar.mapFree, BC.LftVar.ofOpt, h]
      | some y => simp [BC.LftVar.subst, BC.LftVar.mapFree, BC.LftVar.ofOpt, h]

private theorem erase_mapFree_rename (ρ : Option Lifetime → Option Lifetime)
    (σ : BC.Subst) (α : Option BC.LftVar) :
    BC.LftVar.mapFree (fun _ => none) (BC.LftVar.subst σ (BC.LftVar.mapFree ρ α)) =
      BC.LftVar.mapFree (fun _ => none) (BC.LftVar.subst σ α) := by
  rcases α with _ | (a | b)
  · rw [show BC.LftVar.mapFree ρ none = BC.LftVar.ofOpt (ρ none) from rfl, erase_ofOpt_subst]
    rfl
  · rw [show BC.LftVar.mapFree ρ (some (.free a)) = BC.LftVar.ofOpt (ρ (some a)) from rfl,
      erase_ofOpt_subst, show (some (BC.LftVar.free a)) = BC.LftVar.ofOpt (some a) from rfl,
      erase_ofOpt_subst]
  · rfl

/-- Erasing lifetimes forgets any prior lifetime map. -/
theorem BC.Ty.eraseLifetimes_subst_mapOpt (ρ : Option Lifetime → Option Lifetime)
    (σ : BC.Subst) (τ : BC.Ty) :
    ((τ.mapOptLifetimes ρ).subst σ).eraseLifetimes = (τ.subst σ).eraseLifetimes := by
  induction τ using BC.Ty.induct generalizing σ with
  | lit l => simp only [BC.Ty.mapOptLifetimes]
  | symbolic s l => simp only [BC.Ty.mapOptLifetimes]
  | var a => simp only [BC.Ty.mapOptLifetimes]
  | tuple τs ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.subst, BC.Ty.eraseLifetimes,
        List.map_map, Function.comp_def, BC.Ty.tuple.injEq]
      exact List.map_congr_left (fun τ hτ => by
        simpa only [BC.Ty.eraseLifetimes] using ih τ hτ σ)
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.eraseLifetimes] at ihp ihc ⊢
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.subst, BC.Ty.mapOptLifetimes,
          erase_mapFree_rename,
        ihp, ihc]
  | shrBorrow α t ih =>
      simp only [BC.Ty.eraseLifetimes] at ih ⊢
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.subst, BC.Ty.mapOptLifetimes,
          erase_mapFree_rename, ih]
  | mutLoan α t ih =>
      simp only [BC.Ty.eraseLifetimes] at ih ⊢
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.subst, BC.Ty.mapOptLifetimes,
          erase_mapFree_rename, ih]
  | shrLoan α t ih =>
      simp only [BC.Ty.eraseLifetimes] at ih ⊢
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.subst, BC.Ty.mapOptLifetimes,
          erase_mapFree_rename, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.eraseLifetimes] at ihp ihc ihf ⊢
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.subst, BC.Ty.mapOptLifetimes,
          erase_mapFree_rename,
        ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.eraseLifetimes] at ihp ihf ⊢
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.subst, BC.Ty.mapOptLifetimes,
          erase_mapFree_rename,
        ihp, ihf]
  | box t ih =>
      simp only [BC.Ty.eraseLifetimes] at ih ⊢
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.subst, BC.Ty.mapOptLifetimes, ih]
  | adt T αs τs ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.subst, BC.Ty.eraseLifetimes,
          BC.Ty.mapOptLifetimes,
        List.map_map, Function.comp_def, erase_mapFree_rename, BC.Ty.adt.injEq, true_and]
      exact List.map_congr_left (fun τ hτ => by
        simpa only [BC.Ty.eraseLifetimes] using ih τ hτ σ)
  | fnPtr n C τs t ihs ih =>
      simp only [BC.Ty.eraseLifetimes] at ih
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.subst, BC.Ty.eraseLifetimes,
          BC.Ty.mapOptLifetimes,
        List.map_map, Function.comp_def, BC.LftVarConstraint.mapFree, erase_mapFree_rename,
        BC.Ty.fnPtr.injEq, true_and, and_true, ih]
      exact List.map_congr_left (fun τ hτ => by
        simpa only [BC.Ty.eraseLifetimes] using ihs τ hτ σ.shift)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.eraseLifetimes] at ih₀ ih₁ ⊢
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.subst, BC.Ty.mapOptLifetimes, ih₀, ih₁]
  | bot t ih =>
      simp only [BC.Ty.eraseLifetimes] at ih ⊢
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.subst, ih]
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.subst, BC.Ty.eraseLifetimes,
        List.map_map, Function.comp_def, BC.Ty.cons.injEq, true_and]
      exact ⟨List.map_congr_left (fun τ hτ => by
          simpa only [BC.Ty.eraseLifetimes] using ihτ τ hτ σ),
        List.map_congr_left (fun υ hυ => by
          simpa only [BC.Ty.eraseLifetimes] using ihυ υ hυ σ)⟩
  | variants T τs V ihτ ihV =>
      simp only [BC.Ty.eraseLifetimes] at ihτ ihV ⊢
      simp only [BC.Ty.mapOptLifetimes_variants, BC.Ty.subst_variants,
        BC.Variants.map_optMap_map]
      simp only [List.map_map]
      congr 1
      · exact List.map_congr_left fun τ hτ => ihτ τ hτ σ
      · exact BC.Variants.map_optMap_congr fun υs h =>
          List.map_congr_left fun υ hυ => ihV υs h υ hυ σ

/-- Erasing lifetimes forgets any prior layout-preserving lifetime map. -/
theorem BC.Ty.eraseLifetimes_subst_mapOptNoLayout (ρ : Option Lifetime → Option Lifetime)
    (σ : BC.Subst) (τ : BC.Ty) :
    ((τ.mapOptLifetimesNoLayout ρ).subst σ).eraseLifetimes = (τ.subst σ).eraseLifetimes := by
  induction τ using BC.Ty.induct generalizing σ with
  | lit l => simp only [BC.Ty.mapOptLifetimesNoLayout]
  | symbolic s l => simp only [BC.Ty.mapOptLifetimesNoLayout]
  | var a => simp only [BC.Ty.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.subst, BC.Ty.eraseLifetimes,
        BC.Ty.mapOptLifetimes, List.map_map, Function.comp_def, BC.Ty.tuple.injEq]
      exact List.map_congr_left (fun τ hτ => by
        simpa only [BC.Ty.eraseLifetimes] using ih τ hτ σ)
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.eraseLifetimes] at ihp ihc ⊢
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.subst, BC.Ty.mapOptLifetimes,
          erase_mapFree_rename,
        ihp, ihc]
  | shrBorrow α t ih =>
      simp only [BC.Ty.eraseLifetimes] at ih ⊢
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.subst, BC.Ty.mapOptLifetimes,
          erase_mapFree_rename, ih]
  | mutLoan α t ih =>
      simp only [BC.Ty.eraseLifetimes] at ih ⊢
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.subst, BC.Ty.mapOptLifetimes,
          erase_mapFree_rename, ih]
  | shrLoan α t ih =>
      simp only [BC.Ty.eraseLifetimes] at ih ⊢
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.subst, BC.Ty.mapOptLifetimes,
          erase_mapFree_rename, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.eraseLifetimes] at ihp ihc ihf ⊢
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.subst, BC.Ty.mapOptLifetimes,
          erase_mapFree_rename,
        ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.eraseLifetimes] at ihp ihf ⊢
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.subst, BC.Ty.mapOptLifetimes,
          erase_mapFree_rename,
        ihp, ihf]
  | box t ih =>
      simp only [BC.Ty.eraseLifetimes] at ih ⊢
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.subst, BC.Ty.mapOptLifetimes, ih]
  | adt T αs τs ih =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.subst, BC.Ty.eraseLifetimes,
          BC.Ty.mapOptLifetimes,
        List.map_map, Function.comp_def, erase_mapFree_rename, BC.Ty.adt.injEq, true_and]
      exact List.map_congr_left (fun τ hτ => by
        simpa only [BC.Ty.eraseLifetimes] using ih τ hτ σ)
  | fnPtr n C τs t ihs ih =>
      simp only [BC.Ty.eraseLifetimes] at ih
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.subst, BC.Ty.eraseLifetimes,
          BC.Ty.mapOptLifetimes,
        List.map_map, Function.comp_def, BC.LftVarConstraint.mapFree, erase_mapFree_rename,
        BC.Ty.fnPtr.injEq, true_and, and_true, ih]
      exact List.map_congr_left (fun τ hτ => by
        simpa only [BC.Ty.eraseLifetimes] using ihs τ hτ σ.shift)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.eraseLifetimes] at ih₀ ih₁ ⊢
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.subst, BC.Ty.mapOptLifetimes, ih₀, ih₁]
  | bot t _ =>
      simp only [BC.Ty.mapOptLifetimesNoLayout]
  | cons T n τs υs _ ihυ =>
      simp only [BC.Ty.mapOptLifetimesNoLayout, BC.Ty.subst, BC.Ty.eraseLifetimes,
        BC.Ty.mapOptLifetimes, List.map_map, Function.comp_def, BC.Ty.cons.injEq,
        true_and]
      exact List.map_congr_left (fun υ hυ => by
        simpa only [BC.Ty.eraseLifetimes] using ihυ υ hυ σ)
  | variants T τs V _ ihV =>
      simp only [BC.Ty.eraseLifetimes] at ihV ⊢
      simp only [BC.Ty.mapOptLifetimesNoLayout_variants, BC.Ty.subst_variants,
        BC.Ty.mapOptLifetimes_variants, BC.Variants.map_optMap_map]
      congr 1
      exact BC.Variants.map_optMap_congr fun υs h =>
        List.map_congr_left fun υ hυ => ihV υs h υ hυ σ

/-- Replacing dead lifetimes by `∅` preserves recursive well-formedness. -/
theorem BC.Ty.WellFormedL.endDeadLifetimes {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Γ : BC.LftCtx} {τ : BC.Ty} (hw : τ.WellFormedL D δ)
    (hc : τ.Closed := by lcv_close) :
    (τ.endDeadLifetimes Γ).WellFormedL D δ :=
  (BC.Ty.WellFormedL.mapOptLifetimesNoLayout_iff hD _ τ hc).mpr hw

/-- Replacing dead lifetimes by `∅` preserves well-formedness. -/
theorem BC.Ty.WellFormed.endDeadLifetimes {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Γ : BC.LftCtx} {τ : BC.Ty} (hw : τ.WellFormed D δ) :
    (τ.endDeadLifetimes Γ).WellFormed D δ :=
  BC.Ty.wellFormed_mapOptLifetimesNoLayout hD _ hw

private theorem end_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {τ τ' : BC.Ty} (hD : D.WellFormed) (hw : τ.WellFormed D Δ.toBC)
    (he : τ.EndLifetimes D Γ τ')
    (hΔc : Δ.TypesClosed := by types_closed) :
    BC.Compat D (τ.subst Δ.layoutSubst) (τ'.subst Δ.layoutSubst) :=
  Call.compat_layout hD hw.toL.arityOk ((he.wellFormedL_compat hD).2 hw.toL)

/-- BC lifetime ending preserves well-formedness, closedness included
    (`wellFormedL_compat`, `BC.Ty.EndLifetimes.closed`). -/
theorem endLifetimes_wellFormedBC {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {τ τ' : BC.Ty} (hD : D.WellFormed) (h : τ.EndLifetimes D Γ τ')
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  h.wf_fwd hD hw

/-- The full set of a set-of-variants value (the other variants plus the actual constructor
    `n` at its declared fields) stays well formed when the other variants and the type
    arguments end. -/
theorem endLifetimes_wellFormed_fullSet {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {T : String} {T_d : BC.TypeDecl} {n : Nat} {τs τs' : List BC.Ty}
    {V V' : List (Option (List BC.Ty))} (hD : D.WellFormed)
    (hw : (BC.Ty.variants T τs (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs)))).WellFormed
      D Δ)
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hnone : BC.Variants.lookup V n = none)
    (h : (BC.Ty.variants T τs V).EndLifetimes D Γ (.variants T τs' V')) :
    (BC.Ty.variants T τs' (V'.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs')))).WellFormed
      D Δ := by
  obtain ⟨τs₁, V₁, heq, hlenτ, hcompatτ, hlenVV, hnoneIff, hlensVV, hendsVV⟩ :=
    BC.Ty.EndLifetimes.variants_inv h
  injection heq with _ hτ hV
  subst hτ hV
  have hset : ∀ m μs, BC.Variants.lookup V m = some μs →
      BC.Variants.lookup (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs))) m =
        some μs := by
    intro m μs hm
    have hmn : m ≠ n := by
      rintro rfl
      rw [hnone] at hm
      cases hm
    rw [BC.Variants.lookup_set_ne hmn]
    exact hm
  exact BC.Ty.WellFormed.variants_retarget_set hD hw hd hn hlenτ
    (fun j hj => hcompatτ j hj (by omega)) hlenVV
    (fun m μs μs' hm => hlensVV m μs μs' hm.1 hm.2)
    (fun m μs μs' hm l hl hl' => by
      have hwl := hw.variants_inv.2 m μs (hset m μs hm.1) l hl
      exact (BC.Ty.EndLifetimes.wellFormedL_compat hD (hendsVV m μs μs' hm.1 hm.2 l hl hl')
        hwl.closed).2 hwl.toL)
    (fun m μs' hm => absurd ((hnoneIff m).mp hm.1) (by simp [hm.2]))
    (fun m μs' hm => absurd ((hnoneIff m).mp hm.1) (by simp [hm.2]))

private theorem mut_type_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {α : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Ty}
    (hp : BC.Compat D (τ_p.subst Δ.layoutSubst) (τ'_p.subst Δ.layoutSubst))
    (hc : BC.Compat D (τ_c.subst Δ.layoutSubst) (τ'_c.subst Δ.layoutSubst)) :
    BC.Compat D ((BC.Ty.mutBorrow α τ_p τ_c).subst Δ.layoutSubst)
      ((BC.Ty.mutBorrow α τ'_p τ'_c).subst Δ.layoutSubst) := by
  simp only [BC.Ty.subst, layout_rename]
  exact .mutBorrow rfl rfl hp hc

private theorem variants_args_of_end {D : BC.DeclCtx} {Ξ : BC.LftCtx} {T : String}
    {τs ρs : List BC.Ty} {V V' : List (Option (List BC.Ty))}
    (h : BC.Ty.EndLifetimes D Ξ (.variants T τs V) (.variants T ρs V')) :
    ∃ hlen : τs.length = ρs.length,
      ∀ j (hj : j < τs.length), BC.Compat D τs[j] (ρs[j]'(hlen ▸ hj)) := by
  obtain ⟨τs', V'', he, hlen, hτ, -⟩ := BC.Ty.EndLifetimes.variants_inv h
  obtain ⟨-, rfl, rfl⟩ := BC.Ty.variants.inj he
  exact ⟨hlen, fun j hj => hτ j hj _⟩

/-- Metadata lifetime ending retains every supplied target value and its actual annotations. -/
theorem Value.EndLifetimes.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v') (hD : D.WellFormed)
    (hΔc : Δ.TypesClosed) :
    ∀ {w : LLBC.Value}, v.AnnotationsWf D Δ.toBC → ToLLBC D Δ v w → ToLLBC D Δ v' w := by
  induction he with
  | ifThenElse hv hv' he hi₀ ht ih =>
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
  | fnPtr hv hv' hlen hτs hτ =>
      intro w ha hr
      subst hv; subst hv'
      obtain rfl := list_eq_map_of_getElem hlen hτs
      cases hr with
      | fnPtr hv₀ hargs hw₀ =>
          cases hv₀
          refine .fnPtr rfl ?_ hw₀
          rw [hargs, List.map_map]
          exact List.map_congr_left (fun τ _ =>
            (BC.Ty.eraseLifetimes_subst_mapOptNoLayout _ _ τ).symm)
      | _ => simp only [reduceCtorEq] at *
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
  | mutBorrow hv hv' hpin he hc ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨wc, rfl, hr⟩ := hr
      exact .mutBorrow rfl (ih ha.2 hr) rfl
  | deadMutBorrowNone hv hv' hp₀ hp hc₀ hc =>
      rename_i α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_w, rfl, hAnn⟩ := hr
      have htype := mut_type_compat (α := α) (end_compat hD ha.1 hp) (end_compat hD ha.2.1 hc)
      exact .deadMutBorrowNone rfl (htype.symm.trans hAnn) rfl
  | deadMutBorrowSome hv hv' hp₀ hp hc₀ hc he ih =>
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
  | cyclicMutBorrow hv hv' hp₀ hp hc₀ hc he ih =>
      rename_i v_c v'_c ℓ Α_c β τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_w, wc, rfl, hAnn, hr⟩ := hr
      have htype := mut_type_compat (α := β) (end_compat hD ha.1 hp) (end_compat hD ha.2.1 hc)
      exact .cyclicMutBorrow rfl (htype.symm.trans hAnn) (ih ha.2.2 hr) rfl
  | pinnedMutBorrow hv hv' hp₀ hp hc he ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨wc, rfl, hr⟩ := hr
      exact .pinnedMutBorrow rfl (ih ha.2.2 hr) rfl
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
  | deadShrBorrowSome hv hv' he₀ he hi ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      exact .deadShrBorrowSome rfl (ih (ha.2 _ rfl) hr)
  | deadShrBorrowNone hv hv' he₀ he =>
      rename_i α τ₀ τ'₀ τ τ'
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_w, rfl, hAnn⟩ := hr
      have htype := end_compat hD ha.1 he
      have hfull : BC.Compat D ((BC.Ty.shrBorrow α τ).subst Δ.layoutSubst)
          ((BC.Ty.shrBorrow α τ').subst Δ.layoutSubst) := by
        simp only [BC.Ty.subst, layout_rename]
        exact .shrBorrow rfl rfl htype
      exact .deadShrBorrowNone rfl (hfull.symm.trans hAnn) rfl
  | box hv hv' he ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨id_box, wc, rfl, hr⟩ := hr
      exact .box rfl (ih ha hr) rfl
  | @adt v v' T tag αs αs' θ₀ θ'₀ ts ts' vs vs' _ _ _ _ hv hv' hlenα hαs hlenτ hts hθ hlenv hvs hζ ih =>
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
        exact (Call.compat_layout hD (ha.1 _ (List.getElem_mem hi)).arityOk
          (hts i hi)).symm.trans (hAnn.get hi hil)
      · apply List.forall₂_of_length_eq_of_get (hlenv.symm.trans hvals.length_eq)
        intro i hi' hil
        have hi : i < vs.length := by omega
        exact ih i hi (ha.2 _ (List.getElem_mem hi)) (hvals.get hi hil)
  | @variants v v' T tag ts ts' vs vs' V V' hv hv' hlenv hvs hbc ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      obtain ⟨hlenτ, hts⟩ := variants_args_of_end hbc
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨ts_l, ws, rfl, hAnn, hvals⟩ := hr
      rw [ToLLBC.cases_iff]
      refine ⟨ts_l, ws, rfl, ?_, ?_⟩
      · apply List.forall₂_of_length_eq_of_get (hlenτ.symm.trans hAnn.length_eq)
        intro i hi' hil
        have hi : i < ts.length := by omega
        obtain ⟨T_dF, -, -, -, hVF⟩ := ha.1
        exact (Call.compat_layout hD
          ((BC.Ty.WellFormed.variants_inv hVF).1 _ (List.getElem_mem hi)).toL.arityOk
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
      exact .botNone rfl ((Call.compat_layout hD ha.1.arityOk hc).symm.trans hAnn) rfl
  | botSome hv hv' he hc ih =>
      intro w ha hr
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at ha
      rw [ToLLBC.cases_iff] at hr
      exact .botSome rfl (ih (ha.2 _ rfl) hr)

theorem Env.EndLifetimes.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env} (hD : D.WellFormed)
    (ha : Ω_r.AnnotationsWf D Δ.toBC) (he : Env.EndLifetimes D Γ Ω_r Ω'_r)
    (hr : EnvToLLBC D Δ Ω_r Ω_l)
    (hΔc : Δ.TypesClosed := by types_closed) : EnvToLLBC D Δ Ω'_r Ω_l := by
  obtain ⟨hf, he, -⟩ := he
  have hb := hr.bindings
  apply EnvToLLBC.of_frames_bindings (hf.symm.trans hr.frames)
  apply List.forall₂_of_length_eq_of_get (he.length_eq.symm.trans hb.length_eq)
  intro i hi' hil
  have hi : i < Ω_r.bindings.length := by simpa only [he.length_eq] using hi'
  obtain ⟨hbind, hend⟩ := he.get hi hi'
  obtain ⟨hbind_l, hrel⟩ := hb.get hi hil
  refine ⟨hbind.symm.trans hbind_l, ?_⟩
  have hann := Env.AnnotationsWf.binding ha (List.getElem_mem hi)
  exact hend.toLLBC hD (by types_closed) hann hrel

private theorem liveOpt_end_stable {Γ : BC.LftCtx} {α : Option Lifetime}
    (h : BC.LftValid Γ α) :
    α = (if BC.LftDead Γ α then none else α) := by
  classical
  by_cases hd : BC.LftDead Γ α
  · rw [if_pos hd]
    cases α with
    | none => rfl
    | some a => exact absurd (BC.LftValid_some.mp h) (BC.LftDead.not_live hd)
  · rw [if_neg hd]

private theorem live_end_stable {Γ : BC.LftCtx} {α : Lifetime} (h : BC.LftLive Γ α) :
    (some α : Option Lifetime) = (if BC.LftDead Γ (some α) then none else some α) :=
  liveOpt_end_stable (α := some α) (BC.LftValid_some.mpr (h))

private theorem end_mutBorrow_stable {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {p p' c c' : BC.Ty} (h : BC.LftValid Γ α)
    (hp : p.EndLifetimes D Γ p') (hc : c.EndLifetimes D Γ c') :
    (BC.Ty.mutBorrow α p c).EndLifetimes D Γ (.mutBorrow α p' c') := by
  cases α with
  | none => exact .mutBorrowDead rfl rfl (.emptyDead rfl) hp hc
  | some α => exact .mutBorrowLive rfl rfl (BC.LftValid_some.mp h) hp hc

private theorem end_shrBorrow_stable {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {τ τ' : BC.Ty} (h : BC.LftValid Γ α)
    (ht : τ.EndLifetimes D Γ τ') :
    (BC.Ty.shrBorrow α τ).EndLifetimes D Γ (.shrBorrow α τ') := by
  cases α with
  | none => exact .shrBorrowDead rfl rfl (.emptyDead rfl) ht
  | some α => exact .shrBorrowLive rfl rfl (BC.LftValid_some.mp h) ht

private theorem end_mutLoan_stable {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {τ τ' : BC.Ty} (h : BC.LftValid Γ α)
    (ht : τ.EndLifetimes D Γ τ') :
    (BC.Ty.mutLoan α τ).EndLifetimes D Γ (.mutLoan α τ') := by
  cases α with
  | none => exact .mutLoanDead rfl rfl (.emptyDead rfl) ht
  | some α => exact .mutLoanLive rfl rfl (BC.LftValid_some.mp h) ht

private theorem end_shrLoan_stable {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {τ τ' : BC.Ty} (h : BC.LftValid Γ α)
    (ht : τ.EndLifetimes D Γ τ') :
    (BC.Ty.shrLoan α τ).EndLifetimes D Γ (.shrLoan α τ') := by
  cases α with
  | none => exact .shrLoanDead rfl rfl (.emptyDead rfl) ht
  | some α => exact .shrLoanLive rfl rfl (BC.LftValid_some.mp h) ht

private theorem latest_end {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {τ τ' : BC.Ty} {ts ts' : List BC.Ty}
    (ht : τ.EndLifetimes D Γ τ') (hs : List.Forall₂ (BC.Ty.EndLifetimes D Γ) ts ts') :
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
  | cyclicMutBorrow hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2
  | pinnedMutBorrow hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2.2
  | virtualMutLoan hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2.2
  | fakeMutLoan hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2
  | activatedResBorrow hv hp hr ih | activatedResLoan hv hp hr ih | cyclicResLoan hv hp hr ih =>
      subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2.2
  | resLoan hv hp hr ih =>
      subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2.2.2.2
  | bot hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h
  | deadMutBorrow hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2
  | deadShrBorrow hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2
  | shrLoan hv hp hr ih => subst hv; simp only [Value.noLifetimeFor] at h; exact ih h.2
  | fieldTuple hv hg hp hr ih =>
      subst hv
      simp only [Value.noLifetimeFor] at h
      exact ih (h _ (List.mem_of_getElem? hg))
  | fieldAdt hv hg hp hr ih =>
      subst hv
      simp only [Value.noLifetimeFor] at h
      exact ih (h _ (List.mem_of_getElem? hg))
  | fieldVariants hv hg hp hr ih =>
      subst hv
      simp only [Value.noLifetimeFor] at h
      exact ih (h _ (List.mem_of_getElem? hg))

theorem Env.noLifetimeFor.read {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (h : Ω.noLifetimeFor Γ) (hr : EnvRead Ω π v) : v.noLifetimeFor (Γ.extend Ω.hidden []) := by
  cases hr with
  | @base root hl hp =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact (Value.noLifetimeFor.hctx_iff.mp (h (b, root) hb)).read hp

theorem Value.EndLifetimes.toBC {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v') :
    v.noLifetimeFor Γ → v.toBC.EndLifetimes D Γ v'.toBC := by
  induction he with
  | @ifThenElse source target v v' s b τ_i_0 τ'_i_0 τ τ' hv hv' he hi₀ ht ih =>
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
  | resBorrow hv hv' hp hlen hs hf₀ hf =>
      intro h
      subst hv; subst hv'
      rename_i res ℓ α₀ α β₀ β p p' f₀ f₀' f f' ts ts'
      simp only [Value.noLifetimeFor] at h
      have hp' := latest_end hp
        (List.forall₂_of_length_eq_of_get hlen (fun i hi hj => hs i hi))
      cases res with
      | false =>
          simp only [Value.toBC]
          exact .mutBorrow_valid h.2.2.2 hf hp'
      | true =>
          simp only [Value.toBC]
          exact .resBorrow rfl rfl (live_end_stable h.2.1) (liveOpt_end_stable h.2.2.2) hp' hf
  | cyclicResBorrow hv hv' hp hlen hs hf₀ hf =>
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
  | @cyclicResLoan v v' vc vc' vis ℓ A β₀ β f f' ts ts' hv hv' hf hlen hs he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      have hf' := latest_end hf
        (List.forall₂_of_length_eq_of_get hlen (fun i hi hj => hs i hi))
      cases vis with
      | false => simpa only [Value.toBC] using hf'
      | true => simp only [Value.toBC]; exact .mutLoanLive (α := some _) rfl rfl h.2.1 hf'
  | fnPtr hv hv' _ _ hτ =>
      intro h
      subst hv; subst hv'
      simpa only [Value.toBC] using hτ
  | lit hv hv' =>
      intro h
      subst hv; subst hv'
      rename_i tag l
      cases tag with
      | none =>
          simp only [Value.toBC]
          exact .lit rfl rfl
      | some tag =>
          obtain ⟨s, b⟩ := tag
          cases b with
          | false =>
              simp only [Value.toBC]
              exact .lit rfl rfl
          | true =>
              simp only [Value.toBC]
              exact .symbolic rfl rfl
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
  | @variants v v' T tag ts ts' vs vs' V V' hv hv' hlenv hvs hbc ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simp only [Value.toBC]
      refine hbc.variants_set (by simpa only [List.length_map] using hlenv) fun i hi hi' => ?_
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using ih i hiv (h _ (List.getElem_mem hiv))
  | @mutLoan v v' vis ℓ α₀ α τ τ' ts ts' hv hv' he hlen hes =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      have hs : List.Forall₂ (BC.Ty.EndLifetimes D Γ) ts ts' :=
        List.forall₂_of_length_eq_of_get hlen (fun i hi hi' => hes i hi)
      have ht := latest_end he hs
      cases vis with
      | false => simpa only [Value.toBC] using ht
      | true =>
          simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some] using
            BC.Ty.EndLifetimes.mutLoanLive (α := some α) rfl rfl h.2 ht
  | mutBorrow hv hv' hpin hp hc ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using end_mutBorrow_stable h.2.1 hp (ih h.2.2)
  | deadMutBorrowNone hv hv' hp₀ hp hc₀ hc =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using end_mutBorrow_stable h hp hc
  | deadMutBorrowSome hv hv' hp₀ hp hc₀ hc he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using end_mutBorrow_stable h.1 hp hc
  | @cyclicMutLoan v v' vis ℓ A α τ τ' ts ts' hv hv' he hlen hes =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      have hs : List.Forall₂ (BC.Ty.EndLifetimes D Γ) ts ts' :=
        List.forall₂_of_length_eq_of_get hlen (fun i hi hi' => hes i hi)
      have ht := latest_end he hs
      cases vis with
      | false => simpa only [Value.toBC] using ht
      | true => simpa only [Value.toBC] using end_mutLoan_stable h ht
  | cyclicMutBorrow hv hv' hp₀ hp hc₀ hc he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using end_mutBorrow_stable h.1 hp hc
  | pinnedMutBorrow hv hv' hp₀ hp hc he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using end_mutBorrow_stable h.2.1 hp hc
  | virtualMutLoan hv hv' he ht hlen hes ih =>
      intro h
      subst hv; subst hv'
      rename_i v₀ v'₀ α₀ α τ_f τ'_f ts ts'
      simp only [Value.noLifetimeFor] at h
      have hs : List.Forall₂ (BC.Ty.EndLifetimes D Γ) _ _ :=
        List.forall₂_of_length_eq_of_get hlen (fun i hi hi' => hes i hi)
      simp only [Value.toBC]
      exact BC.Ty.EndLifetimes.mutLoanLive (α := some α) rfl rfl h.2.1 (latest_end ht hs)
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
  | deadShrBorrowNone hv hv' he₀ he =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using end_shrBorrow_stable h he
  | deadShrBorrowSome hv hv' he₀ he hi ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using end_shrBorrow_stable h.1 he
  | box hv hv' he ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.noLifetimeFor] at h
      simpa only [Value.toBC] using BC.Ty.EndLifetimes.box rfl rfl (ih h)
  | adt hv hv' hlenα hαs hlenτ hts hθ hlenv hvs hζ ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.toBC, coeLft_eq_map]
      refine .adt rfl rfl hlenα ?_ hlenτ hts
      intro i hi
      exact hαs i hi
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

private theorem annotation_list_end {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {ts ts' : List BC.Ty} (hD : D.WellFormed) (hlen : ts.length = ts'.length)
    (he : ∀ i (hi : i < ts.length), ts[i].EndLifetimes D Γ ts'[i])
    (hw : ∀ τ ∈ ts, τ.WellFormed D Δ) : ∀ τ ∈ ts', τ.WellFormed D Δ := by
  intro τ hτ
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hτ
  have hi : i < ts.length := by omega
  exact endLifetimes_wellFormedBC hD (he i hi) (hw _ (List.getElem_mem hi))

theorem Value.EndLifetimes.annotationsWf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v') (hD : D.WellFormed) :
    v.AnnotationsWf D Δ.toBC → v'.AnnotationsWf D Δ.toBC := by
  induction he with
  | ifThenElse hv hv' he hi₀ ht ih =>
      intro h
      subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨ih h.1, endLifetimes_wellFormedBC hD ht h.2⟩
  | resBorrow hv hv' hp hlen hs hf₀ hf | cyclicResBorrow hv hv' hp hlen hs hf₀ hf =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨endLifetimes_wellFormedBC hD hp h.1, endLifetimes_wellFormedBC hD hf h.2.1,
        annotation_list_end hD hlen hs h.2.2⟩
  | activatedResBorrow hv hv' hp hf he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨endLifetimes_wellFormedBC hD hp h.1, endLifetimes_wellFormedBC hD hf h.2.1,
        ih h.2.2⟩
  | resLoan hv hv' hp he hf hlen hs ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨endLifetimes_wellFormedBC hD hp h.1, endLifetimes_wellFormedBC hD hf h.2.1,
        annotation_list_end hD hlen hs h.2.2.1, ih h.2.2.2⟩
  | activatedResLoan hv hv' hp hc hf he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨endLifetimes_wellFormedBC hD hp h.1, endLifetimes_wellFormedBC hD hc h.2.1,
        endLifetimes_wellFormedBC hD hf h.2.2.1, ih h.2.2.2⟩
  | cyclicResLoan hv hv' hf hlen hs he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨endLifetimes_wellFormedBC hD hf h.1, annotation_list_end hD hlen hs h.2.1,
        ih h.2.2⟩
  | lit hv hv' => intro h; subst hv'; simp [Value.AnnotationsWf]
  | fnPtr hv hv' hlen hτs hτ =>
      intro h
      subst hv; subst hv'
      obtain rfl := list_eq_map_of_getElem hlen hτs
      simp only [Value.AnnotationsWf, List.forall_mem_map] at h ⊢
      exact fun σ hσ => BC.Ty.WellFormed.endDeadLifetimes hD (h σ hσ)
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
      exact ⟨endLifetimes_wellFormedBC hD he h.1, annotation_list_end hD hlen hes h.2⟩
  | mutBorrow hv hv' hpin hp he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨endLifetimes_wellFormedBC hD hp h.1, ih h.2⟩
  | deadMutBorrowNone hv hv' hp₀ hp hc₀ hc =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨endLifetimes_wellFormedBC hD hp h.1, endLifetimes_wellFormedBC hD hc h.2.1,
        fun u he => by cases he⟩
  | deadMutBorrowSome hv hv' hp₀ hp hc₀ hc he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      refine ⟨endLifetimes_wellFormedBC hD hp h.1, endLifetimes_wellFormedBC hD hc h.2.1, ?_⟩
      intro u hu
      cases hu
      exact ih (h.2.2 _ rfl)
  | cyclicMutLoan hv hv' he hlen hes =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨endLifetimes_wellFormedBC hD he h.1, annotation_list_end hD hlen hes h.2⟩
  | cyclicMutBorrow hv hv' hp₀ hp hc₀ hc he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨endLifetimes_wellFormedBC hD hp h.1, endLifetimes_wellFormedBC hD hc h.2.1,
        ih h.2.2⟩
  | pinnedMutBorrow hv hv' hp₀ hp hc he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨endLifetimes_wellFormedBC hD hp h.1, endLifetimes_wellFormedBC hD hc h.2.1,
        ih h.2.2⟩
  | virtualMutLoan hv hv' he ht hlen hes ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨ih h.1, endLifetimes_wellFormedBC hD ht h.2.1,
        annotation_list_end hD hlen hes h.2.2⟩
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
      exact ⟨endLifetimes_wellFormedBC hD he₀ h.1, endLifetimes_wellFormedBC hD he h.2⟩
  | deadShrBorrowNone hv hv' he₀ he =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨endLifetimes_wellFormedBC hD he h.1, fun u he => by cases he⟩
  | deadShrBorrowSome hv hv' he₀ he hi ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      refine ⟨endLifetimes_wellFormedBC hD he h.1, ?_⟩
      intro u hu
      cases hu
      exact ih (h.2 _ rfl)
  | box hv hv' he ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ih h
  | @adt v v' T tag αs αs' θ₀ θ'₀ ts ts' vs vs' _ _ _ _ hv hv' hlenα hαs hlenτ hts hθ hlenv hvs hζ ih =>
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
        exact (hts i hi).wf_fwd hD (h.1 _ (List.getElem_mem hi))
      · intro u hu
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hu
        have hi : i < vs.length := by omega
        exact ih i hi (h.2 _ (List.getElem_mem hi))
  | @variants v v' T tag ts ts' vs vs' V V' hv hv' hlenv hvs hbc ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      refine ⟨?_, ?_⟩
      · obtain ⟨T_dF, hdF, hnF, hnoneV, hVF⟩ := h.1
        have hfull := endLifetimes_wellFormed_fullSet hD hVF hdF hnF hnoneV hbc
        obtain ⟨τs₁, V₁, heq, -, -, -, hnoneIff, -, -⟩ := BC.Ty.EndLifetimes.variants_inv hbc
        injection heq with _ hτ hV
        subst hτ hV
        exact ⟨T_dF, hdF, hnF, (hnoneIff tag).mp hnoneV, hfull⟩
      intro u hu
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hu
      have hi : i < vs.length := by omega
      exact ih i hi (h.2 _ (List.getElem_mem hi))
  | botNone hv hv' hc =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      exact ⟨hc.wf_fwd hD h.1, fun u he => by cases he⟩
  | botSome hv hv' he hc ih =>
      intro h; subst hv; subst hv'
      simp only [Value.AnnotationsWf] at h ⊢
      refine ⟨hc.wf_fwd hD h.1, ?_⟩
      intro u hu
      cases hu
      exact ih (h.2 _ rfl)

private theorem ending_child {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v v' u' : Value} {e : PathElem} (he : Value.EndLifetimes D Γ v v')
    (hg : v'.childAt e = some u') :
    ∃ u, v.childAt e = some u ∧ Value.EndLifetimes D Γ u u' := by
  cases he with
  | ifThenElse hv hv' he hi₀ ht =>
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
  | fnPtr hv hv' _ _ hτ => subst hv'; simp [Value.childAt] at hg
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
  | mutBorrow hv hv' hpin hp he =>
      subst hv; subst hv'
      rename_i vi vi' ℓ α₀ α τ₀ τ₀' τ τ'
      have hh : e = .deref ∧ u' = vi' := by unfold Value.childAt at hg; grind
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨vi, rfl, he⟩
  | deadMutBorrowNone hv hv' hp₀ hp hc₀ hc => subst hv'; simp [Value.childAt] at hg
  | deadMutBorrowSome hv hv' hp₀ hp hc₀ hc he =>
      subst hv; subst hv'
      rename_i vi vi' α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      have hh : e = .bot ∧ u' = vi' := by unfold Value.childAt at hg; grind
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨vi, rfl, he⟩
  | cyclicMutLoan hv hv' he hlen hes => subst hv'; simp [Value.childAt] at hg
  | cyclicMutBorrow hv hv' hp₀ hp hc₀ hc he =>
      subst hv; subst hv'
      rename_i vi vi' ℓ A β τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      have hh : e = .cycle ∧ u' = vi' := by unfold Value.childAt at hg; grind
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨vi, rfl, he⟩
  | pinnedMutBorrow hv hv' hp₀ hp hc he =>
      subst hv; subst hv'
      rename_i vi vi' ℓ α₀ β_c τ_p_0 τ'_p_0 τ_p τ'_p τ_c τ'_c
      have hh : e = .deref ∧ u' = vi' := by unfold Value.childAt at hg; grind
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
  | deadShrBorrowNone hv hv' he₀ he => subst hv'; simp [Value.childAt] at hg
  | deadShrBorrowSome hv hv' he₀ he hi =>
      subst hv; subst hv'
      rename_i vi vi' α τ₀ τ'₀ τ τ'
      have hh : e = .bot ∧ u' = vi' := by unfold Value.childAt at hg; grind
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨vi, rfl, hi⟩
  | box hv hv' he =>
      subst hv; subst hv'
      rename_i vi vi'
      have hh : e = .deref ∧ u' = vi' := by unfold Value.childAt at hg; grind
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨vi, rfl, he⟩
  | @adt v₀ v₁ T tag αs αs' θ₀ θ'₀ ts ts' vs vs' _ _ _ _ hv hv' _ _ hlenτ hts hθ hlenv hvs _ =>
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
  | @variants v₀ v₁ T tag ts ts' vs vs' V V' hv hv' hlenv hvs _ =>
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

theorem Value.EndLifetimes.ctorWf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v') (hD : D.WellFormed)
    (ha : v.AnnotationsWf D Δ.toBC)
    (hc : v.CtorWf D Δ.toBC) (hn : v.noLifetimeFor Γ) : v'.CtorWf D Δ.toBC := by
  intro T tag cons αs ts vs ηs ζ φ hvalue
  cases he with
  | ifThenElse hv hv' => subst hv'; cases hvalue
  | resBorrow hv hv' | activatedResBorrow hv hv' | cyclicResBorrow hv hv'
  | resLoan hv hv' | activatedResLoan hv hv' | cyclicResLoan hv hv' | fnPtr hv hv' =>
      subst hv'; cases hvalue
  | lit hv hv' => subst hv'; cases hvalue
  | var hv hv' he => subst hv'; cases hvalue
  | tuple hv hv' hlen hes => subst hv'; cases hvalue
  | mutLoan hv hv' he hlen hes => subst hv'; cases hvalue
  | mutBorrow hv hv' hp he => subst hv'; cases hvalue
  | deadMutBorrowNone hv hv' hp₀ hp hc₀ hc => subst hv'; cases hvalue
  | deadMutBorrowSome hv hv' hp₀ hp hc₀ hc he => subst hv'; cases hvalue
  | cyclicMutLoan hv hv' he hlen hes => subst hv'; cases hvalue
  | cyclicMutBorrow hv hv' hp₀ hp hc₀ hc he => subst hv'; cases hvalue
  | pinnedMutBorrow hv hv' hp₀ hp hc he => subst hv'; cases hvalue
  | virtualMutLoan hv hv' he ht hlen hes => subst hv'; cases hvalue
  | fakeMutLoan hv hv' he => subst hv'; cases hvalue
  | shrLoan hv hv' he => subst hv'; cases hvalue
  | shrBorrow hv hv' he₀ he => subst hv'; cases hvalue
  | deadShrBorrowNone hv hv' he₀ he => subst hv'; cases hvalue
  | deadShrBorrowSome hv hv' he₀ he hi => subst hv'; cases hvalue
  | box hv hv' he => subst hv'; cases hvalue
  | @adt v₀ v₁ T₀ tag₀ αs₀ αs₁ θ₀ θ'₀ ts₀ ts₁ vs₀ vs₁ _ _ _ _ hv hv' _ _ hlenτ hts hθ hlenv hvs _ =>
      subst hv; subst hv'
      injection hvalue with hT htag hcons hα hts' hvs' hη hζ hφ
      subst T; subst tag; subst cons; subst αs; subst ts; subst vs
      have hctor := hc rfl
      simp only [Value.noLifetimeFor] at hn
      have hector : (BC.Ty.cons T₀ tag₀ ts₀ (vs₀.map Value.toBC)).EndLifetimes D Γ
          (.cons T₀ tag₀ ts₁ (vs₁.map Value.toBC)) := by
        refine .cons rfl rfl hlenτ ?_ (by simpa only [List.length_map] using hlenv) ?_
        · intro i hi
          exact ((hts i hi).wellFormedL_compat hD).2
            ((BC.Ty.WellFormedL.cons_iff.mp hctor.2).1 _ (List.getElem_mem hi))
        · intro i hi
          have hiv : i < vs₀.length := by simpa only [List.length_map] using hi
          simpa only [List.getElem_map] using (hvs i hiv).toBC (hn _ (List.getElem_mem hiv))
      exact ⟨hector.closed hD hctor.1, (hector.wellFormedL_compat hD hctor.1).1.mp hctor.2⟩
  | @cons v₀ v₁ T₀ tag₀ ts₀ ts₁ vs₀ vs₁ hv hv' hlenτ hts hlenv hvs =>
      subst hv; subst hv'
      injection hvalue with hT htag hcons hα hts' hvs' hη hζ hφ
      subst T; subst tag; subst cons; subst αs; subst ts; subst vs
      have hctor := hc rfl
      simp only [Value.noLifetimeFor] at hn
      have hector : (BC.Ty.cons T₀ tag₀ ts₀ (vs₀.map Value.toBC)).EndLifetimes D Γ
          (.cons T₀ tag₀ ts₁ (vs₁.map Value.toBC)) := by
        refine .cons rfl rfl hlenτ hts (by simpa only [List.length_map] using hlenv) ?_
        intro i hi
        have hiv : i < vs₀.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using (hvs i hiv).toBC (hn _ (List.getElem_mem hiv))
      exact ⟨hector.closed hD hctor.1, (hector.wellFormedL_compat hD hctor.1).1.mp hctor.2⟩
  | variants hv hv' hlenv hvs hbc => subst hv'; cases hvalue
  | botNone hv hv' hc => subst hv'; cases hvalue
  | botSome hv hv' he hc => subst hv'; cases hvalue

private theorem ending_copyView {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v') (hD : D.WellFormed)
    (h : MemoryFacts D Δ v) :
    ∀ {ℓ α₀ τ₀ α τ}, v' = .shrBorrow ℓ α₀ τ₀ α τ →
      τ₀.WellFormed D Δ.toBC ∧ BC.Compat D τ₀ τ := by
  intro ℓ α₀ τ₀ α τ hvalue
  cases he with
  | ifThenElse hv hv' => subst hv'; cases hvalue
  | resBorrow hv hv' | activatedResBorrow hv hv' | cyclicResBorrow hv hv'
  | resLoan hv hv' | activatedResLoan hv hv' | cyclicResLoan hv hv' | fnPtr hv hv' =>
      subst hv'; cases hvalue
  | lit hv hv' => subst hv'; cases hvalue
  | var hv hv' he => subst hv'; cases hvalue
  | tuple hv hv' hlen hes => subst hv'; cases hvalue
  | mutLoan hv hv' he hlen hes => subst hv'; cases hvalue
  | mutBorrow hv hv' hp he => subst hv'; cases hvalue
  | deadMutBorrowNone hv hv' hp₀ hp hc₀ hc => subst hv'; cases hvalue
  | deadMutBorrowSome hv hv' hp₀ hp hc₀ hc he => subst hv'; cases hvalue
  | cyclicMutLoan hv hv' he hlen hes => subst hv'; cases hvalue
  | cyclicMutBorrow hv hv' hp₀ hp hc₀ hc he => subst hv'; cases hvalue
  | pinnedMutBorrow hv hv' hp₀ hp hc he => subst hv'; cases hvalue
  | virtualMutLoan hv hv' he ht hlen hes => subst hv'; cases hvalue
  | fakeMutLoan hv hv' he => subst hv'; cases hvalue
  | shrLoan hv hv' he => subst hv'; cases hvalue
  | shrBorrow hv hv' he₀ he =>
      subst hv; subst hv'
      cases hvalue
      obtain ⟨hτ₀, hc⟩ := h.layout.copyView rfl
      have ha := h.annotations
      simp only [Value.AnnotationsWf] at ha
      have hc₀ := (he₀.wellFormedL_compat hD).2 hτ₀.toL
      have hc₁ := (he.wellFormedL_compat hD).2 ha.2.toL
      exact ⟨endLifetimes_wellFormedBC hD he₀ hτ₀, hc₀.symm.trans (hc.trans hc₁)⟩
  | deadShrBorrowNone hv hv' he₀ he => subst hv'; cases hvalue
  | deadShrBorrowSome hv hv' he₀ he hi => subst hv'; cases hvalue
  | box hv hv' he => subst hv'; cases hvalue
  | adt hv hv' hlenα hαs hlenτ hts hθ hlenv hvs _ => subst hv'; cases hvalue
  | cons hv hv' hlenτ hts hlenv hvs => subst hv'; cases hvalue
  | variants hv hv' hlenv hvs hbc => subst hv'; cases hvalue
  | botNone hv hv' hc => subst hv'; cases hvalue
  | botSome hv hv' he hc => subst hv'; cases hvalue

theorem Value.EndLifetimes.ctorDeclared {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v')
    (hd : v.CtorDeclared D) : v'.CtorDeclared D := by
  intro T tag cons αs ts vs ηs ζ φ hvalue
  cases he with
  | ifThenElse hv hv' => subst hv'; cases hvalue
  | resBorrow hv hv' | activatedResBorrow hv hv' | cyclicResBorrow hv hv'
  | resLoan hv hv' | activatedResLoan hv hv' | cyclicResLoan hv hv' | fnPtr hv hv' =>
      subst hv'; cases hvalue
  | lit hv hv' => subst hv'; cases hvalue
  | var hv hv' he => subst hv'; cases hvalue
  | tuple hv hv' hlen hes => subst hv'; cases hvalue
  | mutLoan hv hv' he hlen hes => subst hv'; cases hvalue
  | mutBorrow hv hv' hp he => subst hv'; cases hvalue
  | deadMutBorrowNone hv hv' hp₀ hp hc₀ hc => subst hv'; cases hvalue
  | deadMutBorrowSome hv hv' hp₀ hp hc₀ hc he => subst hv'; cases hvalue
  | cyclicMutLoan hv hv' he hlen hes => subst hv'; cases hvalue
  | cyclicMutBorrow hv hv' hp₀ hp hc₀ hc he => subst hv'; cases hvalue
  | pinnedMutBorrow hv hv' hp₀ hp hc he => subst hv'; cases hvalue
  | virtualMutLoan hv hv' he ht hlen hes => subst hv'; cases hvalue
  | fakeMutLoan hv hv' he => subst hv'; cases hvalue
  | shrLoan hv hv' he => subst hv'; cases hvalue
  | shrBorrow hv hv' he₀ he => subst hv'; cases hvalue
  | deadShrBorrowNone hv hv' he₀ he => subst hv'; cases hvalue
  | deadShrBorrowSome hv hv' he₀ he hi => subst hv'; cases hvalue
  | box hv hv' he => subst hv'; cases hvalue
  | adt hv hv' hlenα hαs hlenτ hts hθ hlenv hvs _ =>
      subst hv; subst hv'
      cases hvalue
      obtain ⟨Td, hTd, ha⟩ := hd rfl
      refine ⟨Td, hTd, ?_⟩
      simpa only [Value.operandLifetimes, Option.map_some, Option.getD_some, ← hlenα] using ha
  | cons hv hv' hlenτ hts hlenv hvs =>
      subst hv; subst hv'
      cases hvalue
      exact hd rfl
  | variants hv hv' hlenv hvs hbc => subst hv'; cases hvalue
  | botNone hv hv' hc => subst hv'; cases hvalue
  | botSome hv hv' he hc => subst hv'; cases hvalue

/-- A value ending into a set of variants is a set of variants. -/
theorem Value.EndLifetimes.variants_target {D : BC.DeclCtx} {Γ : BC.LftCtx} {u : Value}
    {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))}
    (he : Value.EndLifetimes D Γ u (.variants T n τs vs V)) :
    ∃ τs₀ vs₀ V₀, u = .variants T n τs₀ vs₀ V₀ := by
  cases he with
  | variants hv hv' =>
      injection hv' with hT hn
      subst hv hT hn
      exact ⟨_, _, _, rfl⟩
  | ifThenElse hv hv' => cases hv'
  | resBorrow hv hv' | activatedResBorrow hv hv' | cyclicResBorrow hv hv'
  | resLoan hv hv' | activatedResLoan hv hv' | cyclicResLoan hv hv' | fnPtr hv hv' => cases hv'
  | lit hv hv' | var hv hv' | tuple hv hv' | mutLoan hv hv' | mutBorrow hv hv'
  | deadMutBorrowNone hv hv' | deadMutBorrowSome hv hv' | cyclicMutLoan hv hv'
  | cyclicMutBorrow hv hv' | pinnedMutBorrow hv hv'
  | virtualMutLoan hv hv' | fakeMutLoan hv hv' | shrLoan hv hv' | shrBorrow hv hv'
  | deadShrBorrowNone hv hv' | deadShrBorrowSome hv hv' | box hv hv' | adt hv hv' | cons hv hv'
  | botNone hv hv'
  | botSome hv hv' => cases hv'

theorem Value.EndLifetimes.declared {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v')
    (hd : OperandPreservation.Declared D v) : OperandPreservation.Declared D v' := by
  refine ⟨fun {P T tag cons αs ts vs ηs ζ φ} hr => ?_, fun {P T tag ts vs V} hr => ?_⟩
  · obtain ⟨u, hu, he_u⟩ := he.read_inv hr
    have huDecl : u.CtorDeclared D := by
      intro T tag cons αs ts vs ηs ζ φ hvalue
      exact hd.1 (hu.append (.base rfl hvalue.symm))
    exact he_u.ctorDeclared huDecl rfl
  · obtain ⟨u, hu, he_u⟩ := he.read_inv hr
    obtain ⟨ts₀, vs₀, V₀, rfl⟩ := he_u.variants_target
    exact hd.2 hu

/-- A value ending into a function pointer is a function pointer. -/
theorem Value.EndLifetimes.fnPtr_target {D : BC.DeclCtx} {Γ : BC.LftCtx} {u : Value}
    {f : String} {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (he : Value.EndLifetimes D Γ u (.fnPtr f τs τ_fn τ_fn_0)) :
    ∃ τs₀ τ_fn₀ τ_fn_00, u = .fnPtr f τs₀ τ_fn₀ τ_fn_00 ∧
      τs = τs₀.map (BC.Ty.endDeadLifetimes Γ) ∧ BC.Ty.EndLifetimes D Γ τ_fn₀ τ_fn ∧
      BC.Ty.EndLifetimes D Γ τ_fn_00 τ_fn_0 := by
  cases he with
  | fnPtr hv hv' hlen hτs hτ hτ₀ =>
      injection hv' with hf hτs' hτ' hτ₀'
      subst hv hf hτs' hτ' hτ₀'
      exact ⟨_, _, _, rfl, list_eq_map_of_getElem hlen hτs, hτ, hτ₀⟩
  | ifThenElse hv hv' => cases hv'
  | resBorrow hv hv' | activatedResBorrow hv hv' | cyclicResBorrow hv hv'
  | resLoan hv hv' | activatedResLoan hv hv' | cyclicResLoan hv hv' => cases hv'
  | lit hv hv' | var hv hv' | tuple hv hv' | mutLoan hv hv' | mutBorrow hv hv'
  | deadMutBorrowNone hv hv' | deadMutBorrowSome hv hv' | cyclicMutLoan hv hv'
  | cyclicMutBorrow hv hv' | pinnedMutBorrow hv hv'
  | virtualMutLoan hv hv' | fakeMutLoan hv hv' | shrLoan hv hv' | shrBorrow hv hv'
  | deadShrBorrowNone hv hv' | deadShrBorrowSome hv hv' | box hv hv' | adt hv hv' | cons hv hv'
  | botNone hv hv' | variants hv hv'
  | botSome hv hv' => cases hv'


/-- Ending lifetimes keeps a function pointer weakly well formed. -/
theorem Value.WeakWellFormed.fnPtr_endLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} (hD : D.WellFormed) {f : String}
    {τs : List BC.Ty} {τ_fn τ'_fn τ_fn_0 τ'_fn_0 : BC.Ty}
    (hweak : (Value.fnPtr f τs τ_fn τ_fn_0).WeakWellFormed D Δ)
    (hτ : BC.Ty.EndLifetimes D Γ τ_fn τ'_fn)
    (hτ₀ : BC.Ty.EndLifetimes D Γ τ_fn_0 τ'_fn_0) :
    (Value.fnPtr f (τs.map (BC.Ty.endDeadLifetimes Γ)) τ'_fn τ'_fn_0).WeakWellFormed D Δ := by
  simp only [Value.WeakWellFormed] at hweak ⊢
  obtain ⟨hwτs, hwfn, f_d, hf, ⟨βs, κs, hκ, hsig⟩, hlτ, hfn₀, hwfn₀⟩ := hweak
  have hend : ∀ {a b : BC.Ty}, BC.Ty.EndLifetimes D Γ a b →
      BC.Ty.WellFormed D Δ.toBC a → BC.Ty.WellFormed D Δ.toBC b := fun h hw =>
    h.wf_fwd hD hw
  have hwτs' : ∀ τ ∈ τs.map (BC.Ty.endDeadLifetimes Γ), BC.Ty.WellFormed D Δ.toBC τ := by
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact BC.Ty.WellFormed.endDeadLifetimes hD (hwτs τ₀ hτ₀)
  have hshape : (τs.map (BC.Ty.endDeadLifetimes Γ)).map BC.Ty.shape =
      τs.map BC.Ty.shape := by
    simp only [List.map_map, Function.comp_def, BC.Ty.endDeadLifetimes,
      BC.Ty.shape_mapOptLifetimesNoLayout]
  have hwfn' := hend hτ hwfn
  refine ⟨hwτs', hwfn', f_d, hf, ⟨βs, κs, hκ, ?_⟩,
    by simpa only [List.length_map] using hlτ, ?_, hend hτ₀ hwfn₀⟩
  · refine BC.FunDecl.sig_compat_of_shape hD hf βs κs
      (by simpa only [List.length_map] using hlτ) (fun τ hτ => (hwτs' τ hτ).toLayout) hwfn' ?_
    rw [f_d.sig_shape βs βs κs κs hshape, BC.Compat.toShape hsig, hτ.shape]
  · exact BC.Compat.ofShape (hend hτ₀ hwfn₀) hwfn'
      (by rw [hτ₀.shape, hτ.shape, BC.Compat.toShape hfn₀])

theorem Value.EndLifetimes.fnDeclared {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v') (hD : D.WellFormed)
    (hfn : OperandPreservation.FnDeclared D Δ v) : OperandPreservation.FnDeclared D Δ v' := by
  intro P f τs τ_fn τ_fn_0 hr
  obtain ⟨u, hu, he_u⟩ := he.read_inv hr
  obtain ⟨τs₀, τ_fn₀, τ_fn_00, rfl, rfl, hτ, hτ₀⟩ := he_u.fnPtr_target
  obtain ⟨hw, hΓ⟩ := hfn hu
  exact ⟨hw.fnPtr_endLifetimes hD hτ hτ₀, hΓ⟩

theorem Value.EndLifetimes.memoryWf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (he : Value.EndLifetimes D Γ v v') (hD : D.WellFormed)
    (hm : v.MemoryWf D Δ) (hn : v.noLifetimeFor Γ)
    (hΔc : Δ.TypesClosed := by types_closed) : v'.MemoryWf D Δ := by
  constructor
  intro P u' hr
  obtain ⟨u, hu, he_u⟩ := he.read_inv hr
  have hmu := hm.read hu
  have hnu := hn.read hu
  have hbc := he_u.toBC hnu
  have hnewBC : ∀ {Q x}, Read u' Q x → x.toBC.WellFormed D Δ.toBC := by
    intro Q x hx
    obtain ⟨x₀, hx₀, he_x⟩ := he_u.read_inv hx
    exact endLifetimes_wellFormedBC hD (he_x.toBC (hnu.read hx₀)) (hmu.atRead hx₀).layout.bcWf
  obtain ⟨w, hrel⟩ := ToLLBC.exists D Δ u
  have hrel' := he_u.toLLBC hD (by types_closed) hmu.root.annotations hrel
  apply MemoryFacts.of_shape_layout hD
    (he_u.declared (OperandPreservation.LayoutTree.declared hmu.layout))
    (he_u.fnDeclared hD (OperandPreservation.LayoutTree.fnDeclared hmu.layout))
    hbc.shape.symm hmu hrel hrel' rfl hnewBC
    (he_u.annotationsWf hD hmu.root.annotations) (he_u.ctorWf hD hmu.root.annotations hmu.root.ctor hnu)
    (ending_copyView he_u hD hmu.root)
  intros; rename_i heq
  subst u'
  cases he_u with
  | resLoan hs ht hp hc hf hlen hts =>
      subst u
      cases ht
      have hcurrentBC := (hmu.read (.resLoan rfl rfl (.base rfl rfl))).root.layout.bcWf
      have hcurrent := (hc.toBC (hnu.read (.resLoan rfl rfl (.base rfl rfl)))).wellFormedL_compat
        (Δ := Δ.toBC) hD hcurrentBC.closed
      have hcurrentWf := hcurrentBC.toL
      have hannotations := hmu.root.annotations
      simp only [Value.AnnotationsWf] at hannotations
      have hfutureWf := hannotations.2.1
      exact (hcurrent.2 hcurrentWf).symm.trans
        ((hmu.root.layout.reservedCopyView rfl).trans
          ((hf.wellFormedL_compat hD).2 hfutureWf.toL))
  | lit hs ht | ifThenElse hs ht
  | var hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrowNone hs ht | deadMutBorrowSome hs ht | cyclicMutLoan hs ht
  | cyclicMutBorrow hs ht | pinnedMutBorrow hs ht | virtualMutLoan hs ht | fakeMutLoan hs ht
  | shrLoan hs ht
  | shrBorrow hs ht | deadShrBorrowNone hs ht | deadShrBorrowSome hs ht | box hs ht
  | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | resBorrow hs ht
  | cyclicResBorrow hs ht | cyclicResLoan hs ht | activatedResLoan hs ht
  | activatedResBorrow hs ht | fnPtr hs ht | variants hs ht => cases ht

theorem Env.EndLifetimes.memory {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (he : Env.EndLifetimes D Γ Ω Ω') (hm : ReorgMemory D Δ Ω)
    (hn : Ω.noLifetimeFor Γ)
    (hΔc : Δ.TypesClosed := by types_closed) : ReorgMemory D Δ Ω' := by
  have he := Env.EndLifetimes.iff_extend.mp he
  apply ReorgMemory.of_bindings hm.declsWf
  intro b v hv
  obtain ⟨i, hi', hget⟩ := List.getElem_of_mem hv
  have hi : i < Ω.bindings.length := by simpa only [he.2.1.length_eq] using hi'
  obtain ⟨hbind, hend⟩ := he.2.1.get hi hi'
  have hmem : Ω.bindings[i].2.MemoryWf D Δ := hm.binding (List.getElem_mem hi)
  have hno := Value.noLifetimeFor.hctx_iff.mp (hn Ω.bindings[i] (List.getElem_mem hi))
  simpa only [List.get_eq_getElem, hget] using hend.memoryWf hm.declsWf hmem hno

theorem bc_lifetime_compat {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {τ : BC.Ty}
    (hw : τ.WellFormed D δ) : BC.Compat D τ (τ.substLifetimes σ) := by
  rw [BC.Ty.substLifetimes_eq_mapOpt]
  exact BC.Ty.compat_mapOptLifetimesRec hD _ hw.toL hw.closed
    (BC.Ty.LC_mapOptLifetimes _ τ hw.closed)

private theorem latest_subst (σ : Lifetime → Lifetime) (τ : BC.Ty) (ts : List BC.Ty) :
    (latestFuture τ ts).substLifetimes σ =
      latestFuture (τ.substLifetimes σ) (ts.map (BC.Ty.substLifetimes σ)) := by
  induction ts generalizing τ with
  | nil => rfl
  | cons t ts ih => exact ih t

private theorem rename_free (σ : Lifetime → Lifetime) (a : Lifetime) :
    BC.LftVar.rename σ (.free a) = .free (σ a) := rfl

private theorem ofOpt_map_rename (σ : Lifetime → Lifetime) (a : Option Lifetime) :
    (BC.LftVar.ofOpt a).map (BC.LftVar.rename σ) = BC.LftVar.ofOpt (a.map σ) := by
  cases a with
  | none => rfl
  | some a => rfl

private theorem coe_map_rename (σ : Lifetime → Lifetime) (a : Option Lifetime) :
    (do let x ← a.map σ; pure (BC.LftVar.free x) : Option BC.LftVar) =
      (do let x ← a; pure (BC.LftVar.free x) : Option BC.LftVar).map (BC.LftVar.rename σ) := by
  cases a with
  | none => rfl
  | some a => rfl

private theorem coe_list_map_rename (σ : Lifetime → Lifetime) (as : List (Option Lifetime)) :
    (do let a ← as.map (Option.map σ); pure (BC.LftVar.ofOpt a) : List (Option BC.LftVar)) =
      (do let a ← as; pure (BC.LftVar.ofOpt a) : List (Option BC.LftVar)).map
        (Option.map (BC.LftVar.rename σ)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons, List.bind_eq_flatMap, List.pure_def, List.flatMap_cons,
        List.singleton_append] at ih ⊢
      rw [ih, ofOpt_map_rename]

theorem Value.substLifetimes_variants_eq (σ : Lifetime → Lifetime) (T : String) (n : Nat)
    (τs : List BC.Ty) (vs : List Value) (V : List (Option (List BC.Ty))) :
    (Value.variants T n τs vs V).substLifetimes σ =
      .variants T n (τs.map (BC.Ty.substLifetimes σ)) (vs.map (Value.substLifetimes σ))
        (V.map (Option.map (List.map (BC.Ty.substLifetimes σ)))) := by
  simp only [Value.substLifetimes]
  congr 1
  apply List.map_congr_left
  intro x hx
  cases x with
  | none => rfl
  | some υs => rfl

theorem Value.toBC_substLifetimes_eq (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).toBC = v.toBC.substLifetimes σ := by
  cases v with
  | resBorrow res =>
      cases res with
      | false => simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes,
          latest_subst]
      | true => simp [rename_free, Value.substLifetimes, Value.toBC,
          BC.Ty.substLifetimes, latest_subst]
  | cyclicResBorrow =>
      simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes,
          latest_subst]
  | activatedResBorrow | activatedResLoan =>
      simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes]
  | resLoan res ℓ α₀ α p vc vis β₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false => simp [Value.substLifetimes, Value.toBC, latest_subst]
          | true => simp [Value.substLifetimes, Value.toBC,
              BC.Ty.substLifetimes, latest_subst]
      | true =>
          simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes,
              latest_subst, Value.toBC_substLifetimes_eq σ vc]
  | cyclicResLoan vis ℓ Α_c β₀ β f ts vc =>
      cases vis with
      | false => simp [Value.substLifetimes, Value.toBC, latest_subst]
      | true => simp [rename_free, Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes,
          latest_subst]
  | fnPtr f τs τ_fn τ_fn_0 => simp only [Value.substLifetimes, Value.toBC]
  | lit tag l =>
      cases tag with
      | none => simp only [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes]
      | some tag =>
          obtain ⟨s, b⟩ := tag
          cases b with
          | false => simp only [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes]
          | true => simp only [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes]
  | ifThenElse s b v τ_i_0 τ =>
      cases b with
      | false =>
          simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes,
              Value.toBC_substLifetimes_eq σ v]
      | true =>
          simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes,
              Value.toBC_substLifetimes_eq σ v]
  | var a v => simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes]
  | tuple vs =>
      simp only [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes, List.map_map, Function.comp_def]
      apply congrArg BC.Ty.tuple
      apply List.map_congr_left
      intro u hu
      exact Value.toBC_substLifetimes_eq σ u
  | mutLoan vis ℓ α₀ α τ ts =>
      cases vis with
      | false => simp [Value.substLifetimes, Value.toBC, latest_subst]
      | true => simp [rename_free, Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes,
          latest_subst]
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      simp only [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes,
            Value.toBC_substLifetimes_eq σ v, coe_map_rename]
  | deadMutBorrow α τ_p_0 p τ_c_0 c ov =>
      cases ov with
      | none => simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes]
      | some v => simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes]
  | cyclicMutLoan vis ℓ Α_c α τ ts =>
      cases vis with
      | false => simp [Value.substLifetimes, Value.toBC, latest_subst]
      | true => simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes,
          latest_subst]
  | cyclicMutBorrow ℓ Α_c β τ_p_0 p τ_c_0 c v =>
      simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes]
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 p c v =>
      simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes]
  | virtualMutLoan α₀ α v τ ts =>
      simp [rename_free, Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes, latest_subst]
  | fakeMutLoan α v =>
      simp only [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes,
            Value.toBC_substLifetimes_eq σ v, coe_map_rename]
  | shrLoan vis ℓ α v =>
      cases vis with
      | false => simpa only [Value.substLifetimes, Value.toBC] using Value.toBC_substLifetimes_eq σ v
      | true =>
          simp only [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes,
            Value.toBC_substLifetimes_eq σ v, coe_map_rename]
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes]
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes]
      | some v => simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes]
  | box v =>
      simp only [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes,
            Value.toBC_substLifetimes_eq σ v]
  | adt T tag cons αs ts vs =>
      cases cons with
      | false =>
          cases αs with
          | none => simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes]
          | some as =>
              obtain ⟨as, θ₀⟩ := as
              simp only [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes,
                Option.map_some]
              exact congrArg₂ _ (coe_list_map_rename σ as) rfl
      | true =>
          simp only [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes, List.map_map, Function.comp_def]
          apply congrArg (BC.Ty.cons T tag (ts.map (BC.Ty.substLifetimes σ)))
          apply List.map_congr_left
          intro u hu
          exact Value.toBC_substLifetimes_eq σ u
  | variants T tag ts vs V =>
      have hX : vs.map (fun u => (Value.substLifetimes σ u).toBC) =
          vs.map (fun u => BC.Ty.substLifetimes σ u.toBC) := by
        apply List.map_congr_left
        intro u hu
        exact Value.toBC_substLifetimes_eq σ u
      rw [Value.substLifetimes_variants_eq]
      simp only [Value.toBC, BC.Ty.substLifetimes_variants, List.map_set, Option.map_some,
        List.map_map, Function.comp_def, hX]
  | bot ov τ =>
      cases ov with
      | none => simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes]
      | some v => simp [Value.substLifetimes, Value.toBC, BC.Ty.substLifetimes]
termination_by sizeOf v

theorem Value.childAt_substLifetimes (σ : Lifetime → Lifetime) (v : Value) (e : PathElem) :
    (v.substLifetimes σ).childAt e = (v.childAt e).map (Value.substLifetimes σ) := by
  cases v with
  | ifThenElse =>
      cases e with
      | var | deref | bot | cycle | field | loan | ifThenElse =>
          simp [Value.substLifetimes, Value.childAt]
  | resBorrow | cyclicResBorrow =>
      simp [Value.substLifetimes, Value.childAt]
  | activatedResBorrow | activatedResLoan | resLoan | cyclicResLoan | fnPtr =>
      cases e with
      | var | deref | bot | cycle | field | loan | ifThenElse =>
          simp [Value.substLifetimes, Value.childAt]
  | lit tag l => simp [Value.substLifetimes, Value.childAt]
  | mutLoan vis ℓ α₀ α τ ts => simp [Value.substLifetimes, Value.childAt]
  | cyclicMutLoan vis ℓ Α_c α τ ts => simp [Value.substLifetimes, Value.childAt]
  | shrBorrow ℓ α₀ τ₀ α τ => simp [Value.substLifetimes, Value.childAt]
  | var a v =>
      simp only [Value.substLifetimes]
      cases e with
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | var => rfl
      | cycle | ifThenElse => rfl
      | field i => rfl
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      simp only [Value.substLifetimes]
      cases e with
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | var => rfl
      | cycle | ifThenElse => rfl
      | field i => rfl
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      simp only [Value.substLifetimes]
      cases e with
      | deref => rfl
      | loan => rfl
      | bot => rfl
      | var => rfl
      | cycle | ifThenElse => rfl
      | field i => rfl
  | deadMutBorrow α τ_p_0 p τ_c_0 c ov =>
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
  | cyclicMutBorrow ℓ Α_c β τ_p_0 p τ_c_0 c v =>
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
  | deadShrBorrow α τ₀ τ ov =>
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
  | variants T tag ts vs V =>
      rw [Value.substLifetimes_variants_eq]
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
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {τ : BC.Ty}
    (hw : τ.WellFormed D Δ.toBC)
    (hΔc : Δ.TypesClosed := by types_closed) :
    BC.Compat D (τ.subst Δ.layoutSubst) ((τ.substLifetimes σ).subst Δ.layoutSubst) :=
  Call.compat_layout hD hw.toL.arityOk (bc_lifetime_compat hD σ hw)

/-- Erasing lifetimes forgets a prior lifetime renaming, also under a type
    substitution. -/
theorem BC.Ty.eraseLifetimes_subst_substLifetimes (ρ : Lifetime → Lifetime)
    (σ : BC.Subst) (τ : BC.Ty) :
    ((τ.substLifetimes ρ).subst σ).eraseLifetimes = (τ.subst σ).eraseLifetimes := by
  rw [BC.Ty.substLifetimes_eq_mapOpt]
  exact BC.Ty.eraseLifetimes_subst_mapOpt _ σ τ

theorem ToLLBC.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value} {w : LLBC.Value}
    (hr : ToLLBC D Δ v w) (hD : D.WellFormed) (hm : v.MemoryWf D Δ) (σ : Lifetime → Lifetime)
    (hΔc : Δ.TypesClosed := by types_closed) :
    ToLLBC D Δ (v.substLifetimes σ) w := by
  induction hr with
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
  | fnPtr hv hτs hw =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      refine .fnPtr rfl ?_ rfl
      rw [hτs, List.map_map]
      apply List.map_congr_left
      intro τ _
      exact (BC.Ty.eraseLifetimes_subst_substLifetimes _ _ τ).symm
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
  | pinnedMutBorrow hv hr hw ih =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      exact .pinnedMutBorrow rfl (ih (hm.read (.pinnedMutBorrow rfl rfl (.base rfl rfl)))) rfl
  | deadMutBorrowNone hv hc hw =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      have ht := hm.root.layout.bcWf
      simp only [Value.toBC] at ht
      refine .deadMutBorrowNone rfl ?_ rfl
      simpa only [BC.Ty.substLifetimes, ← coe_map_rename] using
        (lifetime_compat hD σ ht).symm.trans hc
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
      simpa only [BC.Ty.substLifetimes, ← coe_map_rename] using
        (lifetime_compat hD σ ht).symm.trans hc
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
      simpa only [BC.Ty.substLifetimes, ← coe_map_rename] using
        (lifetime_compat hD σ ht).symm.trans hc
  | deadShrBorrowSome hv hr ih =>
      subst hv
      simp only [Value.substLifetimes]
      exact .deadShrBorrowSome rfl (ih (hm.read (.deadShrBorrow rfl rfl (.base rfl rfl))))
  | box hv hr hw ih =>
      subst hv; subst hw
      simp only [Value.substLifetimes]
      exact .box rfl (ih (hm.read (.derefBox rfl rfl (.base rfl rfl)))) rfl
  | @adt v w T tag cons αs ts ts_l vs ws _ _ _ hv hlent hlenv hts hvs hw ih =>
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
  | @variants v w T tag ts ts_l vs ws V hv hlent hlenv hts hvs hw ih =>
      subst hv; subst hw
      rw [Value.substLifetimes_variants_eq]
      have ha := hm.root.annotations
      simp only [Value.AnnotationsWf] at ha
      refine .variants rfl (by simpa only [List.length_map] using hlent)
        (by simpa only [List.length_map] using hlenv) ?_ ?_ rfl
      · intro i hi
        have hit : i < ts.length := by simpa only [List.length_map] using hi
        simpa only [List.getElem_map] using
          (lifetime_compat hD σ ((BC.Ty.WellFormed.variants_inv
            (ha.1.choose_spec.2.2.2)).1 _ (List.getElem_mem hit))).symm.trans (hts i hit)
      · intro i hi
        have hiv : i < vs.length := by simpa only [List.length_map] using hi
        have hmi := hm.read (.fieldVariants rfl (List.getElem?_eq_getElem hiv) rfl (.base rfl rfl))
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
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {τ : BC.Ty} (hw : τ.WellFormedL D δ)
    (hc : τ.Closed := by lcv_close) :
    (τ.substLifetimes σ).WellFormedL D δ := by
  rw [BC.Ty.substLifetimes_eq_mapOpt]
  exact (BC.Ty.WellFormedL.mapOptLifetimes_iff hD τ _ hc).mpr hw

private theorem bc_lifetime_wfFull {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : BC.Ty} (hw : τ.WellFormed D δ) :
    (τ.substLifetimes σ).WellFormed D δ :=
  BC.Ty.WellFormed.substLifetimes σ hw

private theorem annotations_map {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {ts : List BC.Ty}
    (h : ∀ τ ∈ ts, τ.WellFormed D δ) :
    ∀ τ ∈ ts.map (BC.Ty.substLifetimes σ), τ.WellFormed D δ := by
  intro τ hτ
  obtain ⟨τ₀, hmem, rfl⟩ := List.mem_map.mp hτ
  exact bc_lifetime_wfFull σ (h τ₀ hmem)

theorem Value.AnnotationsWf.substLifetimes {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {v : Value}
    (h : v.AnnotationsWf D δ) : (v.substLifetimes σ).AnnotationsWf D δ := by
  cases v with
  | ifThenElse =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨h.1.substLifetimes hD σ, bc_lifetime_wfFull σ h.2⟩
  | resBorrow | cyclicResBorrow =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wfFull σ h.1, bc_lifetime_wfFull σ h.2.1, annotations_map σ h.2.2⟩
  | activatedResBorrow =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wfFull σ h.1, bc_lifetime_wfFull σ h.2.1, h.2.2.substLifetimes hD σ⟩
  | resLoan =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wfFull σ h.1, bc_lifetime_wfFull σ h.2.1,
        annotations_map σ h.2.2.1, h.2.2.2.substLifetimes hD σ⟩
  | activatedResLoan =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wfFull σ h.1, bc_lifetime_wfFull σ h.2.1,
        bc_lifetime_wfFull σ h.2.2.1, h.2.2.2.substLifetimes hD σ⟩
  | cyclicResLoan =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wfFull σ h.1, annotations_map σ h.2.1, h.2.2.substLifetimes hD σ⟩
  | fnPtr f τs τ_fn τ_fn_0 =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact annotations_map σ h
  | lit tag l => simp [Value.substLifetimes, Value.AnnotationsWf]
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
      exact ⟨bc_lifetime_wfFull σ h.1, annotations_map σ h.2⟩
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wfFull σ h.1, h.2.substLifetimes hD σ⟩
  | deadMutBorrow α τ_p_0 p τ_c_0 c ov =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf] at h
          simp only [Value.substLifetimes, Value.AnnotationsWf]
          exact ⟨bc_lifetime_wfFull σ h.1, bc_lifetime_wfFull σ h.2.1, fun u he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf] at h
          simp only [Value.substLifetimes, Value.AnnotationsWf]
          refine ⟨bc_lifetime_wfFull σ h.1, bc_lifetime_wfFull σ h.2.1, ?_⟩
          intro u he
          cases he
          exact (h.2.2 v rfl).substLifetimes hD σ
  | cyclicMutLoan vis ℓ Α_c α τ ts =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wfFull σ h.1, annotations_map σ h.2⟩
  | cyclicMutBorrow ℓ Α_c β τ_p_0 p τ_c_0 c v =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wfFull σ h.1, bc_lifetime_wfFull σ h.2.1, h.2.2.substLifetimes hD σ⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 p c v =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wfFull σ h.1, bc_lifetime_wfFull σ h.2.1, h.2.2.substLifetimes hD σ⟩
  | virtualMutLoan α₀ α v τ ts =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨h.1.substLifetimes hD σ, bc_lifetime_wfFull σ h.2.1, annotations_map σ h.2.2⟩
  | fakeMutLoan α v =>
      simp only [Value.AnnotationsWf] at h
      simpa only [Value.substLifetimes, Value.AnnotationsWf] using h.substLifetimes hD σ
  | shrLoan vis ℓ α v =>
      simp only [Value.AnnotationsWf] at h
      simpa only [Value.substLifetimes, Value.AnnotationsWf] using h.substLifetimes hD σ
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      exact ⟨bc_lifetime_wfFull σ h.1, bc_lifetime_wfFull σ h.2⟩
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf] at h
          simp only [Value.substLifetimes, Value.AnnotationsWf]
          exact ⟨bc_lifetime_wfFull σ h.1, fun u he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf] at h
          simp only [Value.substLifetimes, Value.AnnotationsWf]
          refine ⟨bc_lifetime_wfFull σ h.1, ?_⟩
          intro u he
          cases he
          exact (h.2 v rfl).substLifetimes hD σ
  | box v =>
      simp only [Value.AnnotationsWf] at h
      simpa only [Value.substLifetimes, Value.AnnotationsWf] using h.substLifetimes hD σ
  | adt T tag cons αs ts vs =>
      simp only [Value.AnnotationsWf] at h
      simp only [Value.substLifetimes, Value.AnnotationsWf]
      refine ⟨annotations_map σ h.1, ?_⟩
      intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact (h.2 v hv).substLifetimes hD σ
  | variants T tag ts vs V =>
      simp only [Value.AnnotationsWf] at h
      rw [Value.substLifetimes_variants_eq]
      simp only [Value.AnnotationsWf]
      refine ⟨?_, ?_⟩
      · obtain ⟨T_dF, hdF, hnF, hnoneF, hVF⟩ := h.1
        have hcomm := BC.TypeDecl.fieldTypes_substLifetimes
          (T_d := T_dF) (n := tag) (αs := T_dF.emptyLftArgs) (τs := ts) (σ := σ) rfl
        have hemp : T_dF.emptyLftArgs.map (Option.map σ) = T_dF.emptyLftArgs := by
          simp [BC.TypeDecl.emptyLftArgs]
        rw [hemp] at hcomm
        refine ⟨T_dF, hdF, hnF, by rw [BC.Variants.lookup_map_optMap_eq_none]; exact hnoneF, ?_⟩
        have hw := bc_lifetime_wfFull σ hVF
        rw [hcomm]
        simpa only [BC.Ty.substLifetimes_variants, List.map_set, Option.map_some] using hw
      · intro u hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        exact (h.2 v hv).substLifetimes hD σ
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.AnnotationsWf] at h
          simp only [Value.substLifetimes, Value.AnnotationsWf]
          exact ⟨bc_lifetime_wfFull σ h.1, fun u he => by cases he⟩
      | some v =>
          simp only [Value.AnnotationsWf] at h
          simp only [Value.substLifetimes, Value.AnnotationsWf]
          refine ⟨bc_lifetime_wfFull σ h.1, ?_⟩
          intro u he
          cases he
          exact (h.2 v rfl).substLifetimes hD σ
termination_by sizeOf v

theorem Value.CtorWf.substLifetimes {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {v : Value}
    (h : v.CtorWf D δ) : (v.substLifetimes σ).CtorWf D δ := by
  intro T tag cons αs ts vs ηs ζ φ he
  cases v with
  | ifThenElse => simp [Value.substLifetimes] at he
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | fnPtr =>
      simp [Value.substLifetimes] at he
  | lit tag l => simp [Value.substLifetimes] at he
  | var a v => simp [Value.substLifetimes] at he
  | tuple vs => simp [Value.substLifetimes] at he
  | mutLoan vis ℓ α₀ α τ ts => simp [Value.substLifetimes] at he
  | mutBorrow ℓ α₀ α τ_0 τ v => simp [Value.substLifetimes] at he
  | deadMutBorrow α τ_p_0 p τ_c_0 c ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he
  | cyclicMutLoan vis ℓ Α_c α τ ts => simp [Value.substLifetimes] at he
  | cyclicMutBorrow ℓ Α_c β τ_p_0 p τ_c_0 c v => simp [Value.substLifetimes] at he
  | pinnedMutBorrow => simp [Value.substLifetimes] at he
  | virtualMutLoan α₀ α v τ ts => simp [Value.substLifetimes] at he
  | fakeMutLoan α v => simp [Value.substLifetimes] at he
  | shrLoan vis ℓ α v => simp [Value.substLifetimes] at he
  | shrBorrow ℓ α₀ τ₀ α τ => simp [Value.substLifetimes] at he
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he
  | box v => simp [Value.substLifetimes] at he
  | adt T₀ tag₀ cons₀ αs₀ ts₀ vs₀ =>
      simp only [Value.substLifetimes] at he
      injection he with hT htag hcons hα hts hvs
      subst T; subst tag; subst cons; subst αs; subst ts; subst vs
      have hw := h rfl
      simpa only [BC.Ty.substLifetimes, List.map_map, Function.comp_def, Value.toBC_substLifetimes_eq] using
        (show (BC.Ty.substLifetimes σ (BC.Ty.cons T₀ tag₀ ts₀ (vs₀.map Value.toBC))).Closed ∧
            (BC.Ty.substLifetimes σ (BC.Ty.cons T₀ tag₀ ts₀ (vs₀.map Value.toBC))).WellFormedL D δ
          from ⟨BC.Ty.ClosedIn.substLifetimes σ _ hw.1, bc_lifetime_wf hD σ hw.2 hw.1⟩)
  | variants T₀ tag₀ ts₀ vs₀ V₀ => simp [Value.substLifetimes] at he
  | bot ov τ =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he

private theorem renamed_copyView {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {v : Value} (h : MemoryFacts D Δ v) :
    ∀ {ℓ α₀ τ₀ α τ}, v.substLifetimes σ = .shrBorrow ℓ α₀ τ₀ α τ →
      τ₀.WellFormed D Δ.toBC ∧ BC.Compat D τ₀ τ := by
  intro ℓ α₀ τ₀ α τ he
  cases v with
  | ifThenElse => simp [Value.substLifetimes] at he
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | fnPtr =>
      simp [Value.substLifetimes] at he
  | lit tag l => simp [Value.substLifetimes] at he
  | var a v => simp [Value.substLifetimes] at he
  | tuple vs => simp [Value.substLifetimes] at he
  | mutLoan vis ℓ α₀ α τ ts => simp [Value.substLifetimes] at he
  | mutBorrow ℓ α₀ α τ_0 τ v => simp [Value.substLifetimes] at he
  | deadMutBorrow α τ_p_0 p τ_c_0 c ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he
  | cyclicMutLoan vis ℓ Α_c α τ ts => simp [Value.substLifetimes] at he
  | cyclicMutBorrow ℓ Α_c β τ_p_0 p τ_c_0 c v => simp [Value.substLifetimes] at he
  | pinnedMutBorrow => simp [Value.substLifetimes] at he
  | virtualMutLoan α₀ α v τ ts => simp [Value.substLifetimes] at he
  | fakeMutLoan α v => simp [Value.substLifetimes] at he
  | shrLoan vis ℓ α v => simp [Value.substLifetimes] at he
  | shrBorrow k β₀ υ₀ β υ =>
      simp only [Value.substLifetimes] at he
      injection he with hk hβ₀ hυ₀ hβ hυ
      subst ℓ; subst α₀; subst τ₀; subst α; subst τ
      obtain ⟨hw₀, hc⟩ := h.layout.copyView rfl
      have ha := h.annotations
      simp only [Value.AnnotationsWf] at ha
      exact ⟨bc_lifetime_wfFull σ hw₀,
        (bc_lifetime_compat hD σ hw₀).symm.trans (hc.trans (bc_lifetime_compat hD σ ha.2))⟩
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he
  | box v => simp [Value.substLifetimes] at he
  | adt T tag cons αs ts vs => simp [Value.substLifetimes] at he
  | variants T₀ tag₀ ts₀ vs₀ V₀ => simp [Value.substLifetimes] at he
  | bot ov τ =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he

theorem Value.CtorDeclared.substLifetimes {D : BC.DeclCtx} {v : Value}
    (σ : Lifetime → Lifetime) (hd : v.CtorDeclared D) :
    (v.substLifetimes σ).CtorDeclared D := by
  intro T tag cons αs ts vs ηs ζ φ he
  cases v with
  | ifThenElse => simp [Value.substLifetimes] at he
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | fnPtr =>
      simp [Value.substLifetimes] at he
  | lit tag l => simp [Value.substLifetimes] at he
  | var a v => simp [Value.substLifetimes] at he
  | tuple vs => simp [Value.substLifetimes] at he
  | mutLoan vis ℓ α₀ α tf ts => simp [Value.substLifetimes] at he
  | mutBorrow ℓ α₀ α tp v => simp [Value.substLifetimes] at he
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he
  | cyclicMutLoan vis ℓ Α_c α tf ts => simp [Value.substLifetimes] at he
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v => simp [Value.substLifetimes] at he
  | pinnedMutBorrow => simp [Value.substLifetimes] at he
  | virtualMutLoan α₀ α v tf ts => simp [Value.substLifetimes] at he
  | fakeMutLoan α v => simp [Value.substLifetimes] at he
  | shrLoan vis ℓ α v => simp [Value.substLifetimes] at he
  | shrBorrow ℓ α₀ τ₀ α τ => simp [Value.substLifetimes] at he
  | deadShrBorrow α τ₀ τ ov =>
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
  | variants T₀ tag₀ ts₀ vs₀ V₀ => simp [Value.substLifetimes] at he
  | bot ov τ =>
      cases ov with
      | none => simp [Value.substLifetimes] at he
      | some v => simp [Value.substLifetimes] at he

/-- A value renamed into a set of variants is a set of variants. -/
theorem Value.substLifetimes_eq_variants {σ : Lifetime → Lifetime} {u : Value}
    {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))}
    (h : u.substLifetimes σ = .variants T n τs vs V) :
    ∃ τs₀ vs₀ V₀, u = .variants T n τs₀ vs₀ V₀ := by
  cases u with
  | variants T₀ n₀ τs₀ vs₀ V₀ =>
      rw [Value.substLifetimes_variants_eq, Value.variants.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨_, _, _, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
  | adt | ifThenElse | fnPtr =>
      simp [Value.substLifetimes] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some v => simp [Value.substLifetimes] at h
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some v => simp [Value.substLifetimes] at h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some v => simp [Value.substLifetimes] at h

theorem OperandPreservation.Declared.substLifetimes {D : BC.DeclCtx} {v : Value}
    (σ : Lifetime → Lifetime) (hd : OperandPreservation.Declared D v) :
    OperandPreservation.Declared D (v.substLifetimes σ) := by
  refine ⟨fun {P T tag cons αs ts vs ηs ζ φ} hr => ?_, fun {P T tag ts vs V} hr => ?_⟩
  · obtain ⟨u, hu, he⟩ := Value.substLifetimes_read_inv σ hr
    have huDecl : u.CtorDeclared D := by
      intro T tag cons αs ts vs ηs ζ φ hvalue
      exact hd.1 (hu.append (.base rfl hvalue.symm))
    exact huDecl.substLifetimes σ he
  · obtain ⟨u, hu, he⟩ := Value.substLifetimes_read_inv σ hr
    obtain ⟨ts₀, vs₀, V₀, rfl⟩ := Value.substLifetimes_eq_variants he
    exact hd.2 hu

/-- A value renamed into a function pointer is a function pointer. -/
theorem Value.substLifetimes_eq_fnPtr {σ : Lifetime → Lifetime} {u : Value}
    {f : String} {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : u.substLifetimes σ = .fnPtr f τs τ_fn τ_fn_0) :
    ∃ τs₀ τ_fn₀ τ_fn_00, u = .fnPtr f τs₀ τ_fn₀ τ_fn_00 := by
  cases u with
  | fnPtr f₀ τs₀ τ_fn₀ τ_fn_00 =>
      simp only [Value.substLifetimes, Value.fnPtr.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨_, _, _, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
  | adt | ifThenElse | variants =>
      simp [Value.substLifetimes] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some v => simp [Value.substLifetimes] at h
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some v => simp [Value.substLifetimes] at h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.substLifetimes] at h
      | some v => simp [Value.substLifetimes] at h

/-- Renaming lifetimes keeps a function pointer weakly well formed. -/
theorem Value.WeakWellFormed.fnPtr_substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (hw : (Value.fnPtr f τs τ_fn τ_fn_0).WeakWellFormed D Δ) :
    ((Value.fnPtr f τs τ_fn τ_fn_0).substLifetimes σ).WeakWellFormed D Δ := by
  simp only [Value.substLifetimes, Value.WeakWellFormed] at hw ⊢
  obtain ⟨hwτs, hwfn, f_d, hf, ⟨βs, κs, hκ, hsig⟩, hlτ, hfn₀, hwfn₀⟩ := hw
  have hwτs' : ∀ τ ∈ τs.map (BC.Ty.substLifetimes σ), BC.Ty.WellFormed D Δ.toBC τ := by
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact bc_lifetime_wfFull σ (hwτs τ₀ hτ₀)
  have hshape : (τs.map (BC.Ty.substLifetimes σ)).map BC.Ty.shape =
      τs.map BC.Ty.shape := by
    simp only [List.map_map, Function.comp_def, BC.Ty.substLifetimes_eq_mapOpt,
      BC.Ty.shape_mapOptLifetimes]
  refine ⟨hwτs', bc_lifetime_wfFull σ hwfn, f_d, hf, ⟨βs, κs, hκ, ?_⟩,
    by simpa only [List.length_map] using hlτ, BC.Compat.substLifetimes σ hfn₀,
    bc_lifetime_wfFull σ hwfn₀⟩
  refine BC.FunDecl.sig_compat_of_shape hD hf βs κs
    (by simpa only [List.length_map] using hlτ) (fun τ hτ => (hwτs' τ hτ).toLayout)
    (bc_lifetime_wfFull σ hwfn) ?_
  rw [f_d.sig_shape βs βs κs κs hshape, BC.Compat.toShape hsig,
    BC.Ty.substLifetimes_eq_mapOpt, BC.Ty.shape_mapOptLifetimes]

theorem OperandPreservation.FnDeclared.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hD : D.WellFormed) (σ : Lifetime → Lifetime)
    (hfn : OperandPreservation.FnDeclared D Δ v) :
    OperandPreservation.FnDeclared D Δ (v.substLifetimes σ) := by
  intro P f τs τ_fn τ_fn_0 hr
  obtain ⟨u, hu, he⟩ := Value.substLifetimes_read_inv σ hr
  obtain ⟨τs₀, τ_fn₀, τ_fn_00, rfl⟩ := Value.substLifetimes_eq_fnPtr he
  obtain ⟨hw, hΓ⟩ := hfn hu
  rw [← he]
  exact ⟨Value.WeakWellFormed.fnPtr_substLifetimes hD σ hw, hΓ⟩

theorem Value.MemoryWf.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {v : Value}
    (hm : v.MemoryWf D Δ)
    (hΔc : Δ.TypesClosed := by types_closed) : (v.substLifetimes σ).MemoryWf D Δ := by
  constructor
  intro P u' hr
  obtain ⟨u, hu, he⟩ := Value.substLifetimes_read_inv σ hr
  subst u'
  have hmu := hm.read hu
  have hshape : u.toBC.shape = (u.substLifetimes σ).toBC.shape := by
    simp only [Value.toBC_substLifetimes_eq, BC.Ty.substLifetimes_eq_mapOpt,
      BC.Ty.shape_mapOptLifetimes]
  have hnewBC : ∀ {Q x}, Read (u.substLifetimes σ) Q x → x.toBC.WellFormed D Δ.toBC := by
    intro Q x hx
    obtain ⟨x₀, hx₀, he⟩ := Value.substLifetimes_read_inv σ hx
    subst x
    simpa only [Value.toBC_substLifetimes_eq] using bc_lifetime_wfFull σ (hmu.atRead hx₀).layout.bcWf
  obtain ⟨w, hrel⟩ := ToLLBC.exists D Δ u
  have hrel' := hrel.substLifetimes hD hmu σ
  apply MemoryFacts.of_shape_layout hD
    (OperandPreservation.Declared.substLifetimes σ
      (OperandPreservation.LayoutTree.declared hmu.layout))
    (OperandPreservation.FnDeclared.substLifetimes hD σ
      (OperandPreservation.LayoutTree.fnDeclared hmu.layout))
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
  | deadMutBorrow a p₀ p c₀ c ov =>
      cases ov with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at heq
      | some u => simp only [Value.substLifetimes, reduceCtorEq] at heq
  | deadShrBorrow a p₀ p ov =>
      cases ov with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at heq
      | some u => simp only [Value.substLifetimes, reduceCtorEq] at heq
  | bot ov p =>
      cases ov with
      | none => simp only [Value.substLifetimes, reduceCtorEq] at heq
      | some u => simp only [Value.substLifetimes, reduceCtorEq] at heq
  | lit | ifThenElse | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | activatedResBorrow
  | cyclicResBorrow | resBorrow | activatedResLoan | cyclicResLoan | box | adt | fnPtr
  | variants =>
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
    (h : ReorgMemory D Δ Ω) (σ : Lifetime → Lifetime)
    (hΔc : Δ.TypesClosed := by types_closed) : ReorgMemory D Δ (Ω.substLifetimes σ) := by
  apply ReorgMemory.of_bindings h.declsWf
  intro b v hv
  rw [Env.bindings_substLifetimes_eq] at hv
  obtain ⟨⟨b₀, v₀⟩, hmem, he⟩ := List.mem_map.mp hv
  cases he
  exact (h.binding hmem).substLifetimes h.declsWf σ

theorem EnvToLLBC.substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (hr : EnvToLLBC D Δ Ω_r Ω_l)
    (hm : ReorgMemory D Δ Ω_r) (σ : Lifetime → Lifetime)
    (hΔc : Δ.TypesClosed := by types_closed) :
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

/-- The shared core of a weakly well-formed value is well formed, closedness included. -/
theorem Value.WeakWellFormed.sharedCoreWF {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.WeakWellFormed D Δ) (hD : D.WellFormed) : (v.sharedCore D).WellFormed D Δ.toBC :=
  h.sharedCore_compat.wf_bwd hD h.toBCWF

end BorrowCheck.LLBCA

end
