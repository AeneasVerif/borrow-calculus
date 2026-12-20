module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.RenamedStatements
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.TotalSubstitution


/-! # Reorganizations under a symbol renaming and a callee instantiation

A BC reorganization of a callee body is replayed on the renamed (`Ω.substSymbols ρ`) and
instantiated (`substEnv σ (Ω.substSymbols θ)`) environments up to layout equivalence:
`Value.substSymbols` does not rename the type arguments of a constructor application, while
Reorg-Unfold builds them from the (renamed) ADT arguments. Proof-only. -/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private exists_value_adapter
  from BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.TotalSubstitution

/-- `fieldTypes_subst` at any instantiation `γ⃗` of the existential lifetimes, which the
    substitution renames. -/
theorem fieldTypes_subst_exists {D : BC.DeclCtx} {σ : BC.RenSubst} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {αs γs : List (Option Lifetime)} {τs : List BC.Ty}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hlen : T_d.typeVars.length ≤ τs.length) :
    (T_d.fieldTypesExists n αs τs γs).map (BC.Ty.subst σ) =
      T_d.fieldTypesExists n (αs.map (Option.map σ.lft)) (τs.map (BC.Ty.subst σ))
        (γs.map (Option.map σ.lft)) := by
  obtain ⟨S, βs, υs, he, hl⟩ :=
    exists_value_adapter σ (T_d.fieldTypesExists n αs τs γs ++ τs)
      ((αs ++ γs).map BC.LftVar.ofOpt)
  have hv : τs.map (BC.Ty.subst σ) =
      τs.map (BC.Ty.substDecl S (βs.map BC.LftVar.ofOpt) υs) :=
    List.map_congr_left (fun v hv => he v (List.mem_append_right _ hv))
  have hf : (T_d.fieldTypesExists n αs τs γs).map (BC.Ty.subst σ) =
      (T_d.fieldTypesExists n αs τs γs).map
        (BC.Ty.substDecl S (βs.map BC.LftVar.ofOpt) υs) :=
    List.map_congr_left (fun v hv => he v (List.mem_append_left _ hv))
  have hlL : (αs ++ γs).map (fun b => b.bind (S.lftArg βs)) =
      (αs ++ γs).map (Option.map σ.lft) := by
    rw [BC.TypeDecl.map_substLftVar_ofOpt] at hl
    have hl' : ((αs ++ γs).map (fun b => b.bind (S.lftArg βs))).map BC.LftVar.ofOpt =
        ((αs ++ γs).map (Option.map σ.lft)).map BC.LftVar.ofOpt := by
      rw [hl, List.map_map, List.map_map]
      exact List.map_congr_left fun a _ => BC.LftVar.map_rename_ofOpt σ.lft a
    exact List.map_injective_iff.mpr (fun _ _ h => BC.LftVar.ofOpt_inj.mp h) hl'
  simp only [List.map_append] at hlL
  obtain ⟨hlα, hlγ⟩ := List.append_inj hlL (by simp only [List.length_map])
  rw [hf, BC.TypeDecl.fieldTypesExists_substDecl hD hd hlen, hlα, hlγ, ← hv]

theorem value_lifetimes_substSymbols (ρ : SymbolicId → SymbolicId) (v : BC.Ty) :
    (v.substSymbolicIds ρ).lifetimes = v.lifetimes :=
  BC.Ty.lifetimes_substSymbolicIds ρ v

theorem env_layoutEquivalent_substSymbols {D : BC.DeclCtx} {Ω Ω' : BC.Env}
    (h : BC.Env.LayoutEquivalent D Ω Ω') (ρ : SymbolicId → SymbolicId) :
    BC.Env.LayoutEquivalent D (Ω.substSymbolicIds ρ) (Ω'.substSymbolicIds ρ) := by
  unfold BC.Env.LayoutEquivalent at h ⊢
  simp only [BC.Env.substSymbolicIds]
  exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (h.imp fun _ _ hpq => ⟨hpq.1, hpq.2.substSymbolicIds ρ⟩))

/-- The folded ADT of Fold-Cons is well formed. -/
theorem fold_target_wellFormedV {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} {τ τ' : BC.Ty} (hD : D.WellFormed) (h : BC.Fold D Δ Γ γs τ τ')
    (hw : τ.WellFormedV D Δ) : τ'.WellFormedV D Δ := by
  have hc := fold_compat hD h hw.toL hw.closed
  have hcl : τ'.Closed := (BC.Compat.closed_iff hD hc).mpr hw.closed
  exact ⟨hcl, (BC.Compat.wellFormedL_iff hD hc hcl).mpr hw.toL⟩

/-- Fold-Cons under a symbol renaming. -/
theorem fold_substSymbols {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} {τ τ' : BC.Ty} (hD : D.WellFormed) (h : BC.Fold D Δ Γ γs τ τ')
    (hw : τ.WellFormedV D Δ) (ρ : SymbolicId → SymbolicId) :
    BC.Fold D Δ Γ γs (τ.substSymbolicIds ρ) (τ'.substSymbolicIds ρ) := by
  have hw' := fold_target_wellFormedV hD h hw
  cases h with
  | @cons T T_d n αs' τs τs' υs τf hv₀ hv₁ hd hn hαs hlenτ hτs hγ hnd hτf hlenυ hsub =>
      subst hv₀; subst hv₁; subst hτf
      obtain ⟨⟨T_d', hd', -, hlenTV⟩, hτs'W, -⟩ := BC.Ty.WellFormedV.adt_iff.mp hw'
      obtain rfl := hd.unique hd'
      obtain ⟨-, -, hυsW⟩ := BC.Ty.WellFormedV.cons_iff.mp hw
      have hτs'WF : ∀ v ∈ τs', v.WellFormed D Δ := fun v hv => (hτs'W v hv).toWF
      have hok := substSymbolicIds_wf_ok ρ hD hlenTV hτs'WF
      have hτs'ρWF : ∀ v ∈ τs'.map (BC.Ty.substSymbolicIds ρ), v.WellFormed D Δ := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact (hτs'WF u hu).substSymbolicIds ρ
      simp only [BC.Ty.substSymbolicIds]
      refine .cons rfl rfl hd hn hαs (by simpa only [List.length_map] using hlenτ) ?_ hγ hnd
        rfl (by simpa only [List.length_map, BC.TypeDecl.length_fieldTypesExists] using hlenυ) ?_
      · intro j hj
        simpa only [List.getElem_map] using
          (hτs j hj).substSymbolicIds_right (hτs'WF _ (List.getElem_mem _)) ρ
      · intro k hk
        simp only [List.length_map] at hk
        have hk' : k < (T_d.fieldTypesExists n αs' τs' (γs.map some)).length := hlenυ ▸ hk
        have hF := BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hd hlenTV hτs'WF k hk'
        have hF' := BC.TypeDecl.fieldTypesExists_wellFormed_of_args (n := n) (αs := αs')
          (γs := γs.map some) hD hd (by simpa only [List.length_map] using hlenTV) hτs'ρWF k
          (by simpa only [BC.TypeDecl.length_fieldTypesExists] using hk')
        have hυ := hυsW _ (List.getElem_mem hk)
        have h₁ := (hsub k hk).substSymbolicIds_of_compatRec hD (compat_substSymbolicIds_cond ρ)
          hυ.toL hυ.closed hF.closed
        have h₂ := (BC.TypeDecl.fieldTypesExists_substSymbolicIds_layoutEquivalent ρ hok hd hn k
          hk').subtype hD Δ Γ ∅ (hF.substSymbolicIds ρ) hF'
        simpa only [List.getElem_map] using BC.Subtype.trans h₁ h₂.1

/-- A borrow-free path under a symbol renaming. -/
theorem noBorrowLoanPath_substSymbols {τ : BC.Ty} {P : BC.PathElems} (h : BC.NoBorrowLoanPath τ P)
    (ρ : SymbolicId → SymbolicId) : BC.NoBorrowLoanPath (τ.substSymbolicIds ρ) P := by
  induction h with
  | empty he => exact .empty he
  | box hv hp _ ih =>
      subst hv
      simp only [BC.Ty.substSymbolicIds]
      exact .box rfl hp ih
  | fieldTuple hv hg hp _ ih =>
      subst hv
      simp only [BC.Ty.substSymbolicIds]
      exact .fieldTuple rfl (by simp only [List.getElem?_map, hg, Option.map_some]) hp ih
  | fieldCons hv hg hp _ ih =>
      subst hv
      simp only [BC.Ty.substSymbolicIds]
      exact .fieldCons rfl (by simp only [List.getElem?_map, hg, Option.map_some]) hp ih

/-- Proof-only: the premises of a BC Reorg-Fold step hiding `γ⃗` (`BC.DirectReorg.fold`),
    kept apart so that a transported step is still known to be a fold. -/
def BCFoldStep (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Ω : BC.Env)
    (γs : List Lifetime) (Γ' : BC.LftCtx) (Ω' : BC.Env) : Prop :=
  ∃ (p : BC.Place) (π : BC.Path) (τ τ' : BC.Ty),
    BC.Env.PlaceProj Γ Ω p .mut τ π ∧ BC.Fold D Δ Γ γs τ τ' ∧ γs.toFinset ⊆ Γ.live ∧
    γs.toFinset ∩ Γ.frozen = ∅ ∧
    (∀ c ∈ Γ.constraints, c.shorter ≠ c.longer →
      c.shorter ∉ γs.toFinset ∧ c.longer ∉ γs.toFinset) ∧
    (γs ≠ [] → BC.Env.Endable D Δ Γ Ω) ∧ BC.Env.Write Ω π τ' Ω' ∧ Γ' = Γ.kill γs.toFinset ∧
    BC.Env.ValidLifetimes Γ' Ω'

theorem BCFoldStep.toDirectReorg {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω Ω' : BC.Env} {γs : List Lifetime} (h : BCFoldStep D Δ Γ Ω γs Γ' Ω') :
    BC.DirectReorg D Δ Γ Ω Γ' Ω' :=
  let ⟨_, _, _, _, ha, hf, hl, hfr, hc, he, hw, hΓ, hv⟩ := h
  .fold ha hf hl hfr hc he hw hΓ hv

/-- A Reorg-Fold step under a symbol renaming. -/
theorem BCFoldStep.renameSymbols {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω Ω' : BC.Env} {γs : List Lifetime} (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) (h : BCFoldStep D Δ Γ Ω γs Γ' Ω') :
    BCFoldStep D Δ Γ (Ω.substSymbolicIds ρ) γs Γ' (Ω'.substSymbolicIds ρ) := by
  obtain ⟨_, _, _, _, ha, hf, hl, hfr, hc, he, hwr, hΓ, hv⟩ := h
  exact ⟨_, _, _, _, ha.substSymbolicIds ρ, fold_substSymbols hD hf (envAccess_wellFormed hw ha) ρ,
    hl, hfr, hc,
    fun hne => (he hne).substSymbolicIdsRec hD (fun p hp => (hw p hp).toL) (fun p hp => (hw p hp).1) ρ,
    hwr.substSymbolicIds ρ, hΓ, env_allValid_substSymbolicIds ρ hv⟩

/-- Proof-only: the premises of a BC Reorg-Forget-MutableBorrow step hiding `H`
    (`BC.DirectReorg.forgetMutBorrow`), kept apart so that a transported step is still known to
    be a forget. -/
inductive BCForgetStep (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Ω : BC.Env)
    (H : Finset Lifetime) (Γ' : BC.LftCtx) (Ω' : BC.Env) : Prop
  | intro {p : BC.Place} {π : BC.Path} {β : Lifetime} {τ_p τ_c : BC.Ty} {n : Nat}
      {Pis : List BC.PathElems} {γss : List (List Lifetime)} {τs υs υs' : List BC.Ty} :
      BC.Env.PlaceProj Γ Ω p .mut (.mutBorrow (some β) τ_p τ_c) π →
      (hlenPi : Pis.length = γss.length) →
      (hlenγ : γss.length = n) →
      (hlenτ : τs.length = n + 1) →
      (hlenυ : υs.length = n) →
      (hlenυ' : υs'.length = n) →
      τs[0] = τ_c →
      H = γss.flatten.toFinset →
      (∀ k (hk : k < n),
        BC.NoBorrowLoanPath τs[k] Pis[k] ∧
        BC.Ty.Read τs[k] Pis[k] υs[k] ∧
        BC.Fold D Δ (Γ.killOpt (some β)) γss[k] υs[k] υs'[k] ∧
        BC.Ty.Write τs[k] Pis[k] υs'[k] τs[k + 1]) →
      γss.flatten.Nodup →
      H ⊆ Γ.live →
      H ∩ Γ.frozen = ∅ →
      β ∉ H →
      (∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H) →
      H ∩ (τs[n].lifetimes ∪ τ_p.lifetimes) = ∅ →
      (H ≠ ∅ → BC.Env.Endable D Δ Γ Ω) →
      BC.Subtype D Δ (Γ.killOpt (some β)) ∅ τs[n] τ_p →
      BC.Forgettable D Δ (Γ.extendConstraints (H.image (fun γ => (⟨β, γ⟩ : BC.LftConstraint))))
        ∅ true τ_c →
      BC.Env.Write Ω π (.bot (.mutBorrow (some β) τ_p τ_c)) Ω' →
      Γ' = Γ.kill H →
      BC.Env.ValidLifetimes Γ' Ω' →
      BCForgetStep D Δ Γ Ω H Γ' Ω'

theorem BCForgetStep.toDirectReorg {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω Ω' : BC.Env} {H : Finset Lifetime} (h : BCForgetStep D Δ Γ Ω H Γ' Ω') :
    BC.DirectReorg D Δ Γ Ω Γ' Ω' := by
  obtain ⟨ha, hlenPi, hlenγ, hlenτ, hlenυ, hlenυ', h0, hH, hsteps, hnd, hl, hfr, hβ, hc, hlif,
    he, hsub, hforg, hw, hΓ, hv⟩ := h
  exact .forgetMutBorrow ha hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hH hsteps hnd hl hfr hβ hc hlif he
    hsub hforg hw hΓ hv

/-- A Reorg-Forget-MutableBorrow step under a symbol renaming, up to layout equivalence:
    renaming does not reach the content of the new bottom. -/
theorem BCForgetStep.renameSymbols {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω Ω' : BC.Env} {H : Finset Lifetime} (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) (h : BCForgetStep D Δ Γ Ω H Γ' Ω') :
    ∃ Ω_r, BCForgetStep D Δ Γ (Ω.substSymbolicIds ρ) H Γ' Ω_r ∧
      BC.Env.LayoutEquivalent D Ω_r (Ω'.substSymbolicIds ρ) := by
  obtain @⟨p, π, β, τ_p, τ_c, n, Pis, γss, τs, υs, υs', ha, hlenPi, hlenγ, hlenτ, hlenυ, hlenυ',
    hτ0, hH, hsteps, hnd, hHlive, hHfr, hβ, hcons, hHlif, hend', hsub, hforg, hwrite, hΓ,
    hvalid⟩ := h
  have hwa := envAccess_wellFormed hw ha
  obtain ⟨-, hwp, hwc, -⟩ := BC.Ty.WellFormedV.mutBorrow_iff.mp hwa
  have hchain : ∀ k (hk : k ≤ n), (τs[k]'(by omega)).WellFormedV D Δ := by
    intro k
    induction k with
    | zero => intro _; simpa only [hτ0] using hwc
    | succ k ih =>
        intro hk
        obtain ⟨-, hrd, hfold, hwr⟩ := hsteps k (by omega)
        have hwk := ih (by omega)
        have hwυ := read_wellFormed hrd hwk
        exact write_wellFormed hD hwr hrd hwk (fold_compat hD hfold hwυ.2 hwυ.1)
  have ha' := ha.substSymbolicIds ρ
  simp only [BC.Ty.substSymbolicIds] at ha'
  have hw' := hwrite.substSymbolicIds ρ
  simp only [BC.Ty.substSymbolicIds] at hw'
  have hcomp : BC.Compat D (.mutBorrow (some β) (τ_p.substSymbolicIds ρ) (τ_c.substSymbolicIds ρ))
      (.mutBorrow (some β) τ_p τ_c) := by
    simpa only [BC.Ty.substSymbolicIds] using (hwa.compat_substSymbolicIds ρ).symm
  obtain ⟨Ω_r, hwrite', hr⟩ :=
    (BC.Env.LayoutEquivalent.refl (Ω.substSymbolicIds ρ)).write (.bot rfl rfl hcomp) hw'
  have hwn := hchain n le_rfl
  refine ⟨Ω_r, .intro (τs := τs.map (BC.Ty.substSymbolicIds ρ))
    (υs := υs.map (BC.Ty.substSymbolicIds ρ)) (υs' := υs'.map (BC.Ty.substSymbolicIds ρ))
    ha' hlenPi hlenγ (by simpa only [List.length_map] using hlenτ)
    (by simpa only [List.length_map] using hlenυ)
    (by simpa only [List.length_map] using hlenυ') ?_ hH ?_ hnd hHlive hHfr hβ hcons ?_
    (fun hne => (hend' hne).substSymbolicIdsRec hD (fun p hp => (hw p hp).toL)
      (fun p hp => (hw p hp).1) ρ) ?_ ?_ hwrite' hΓ (hr.allValidLifetimes
      (env_allValid_substSymbolicIds ρ hvalid)), hr⟩
  · simp only [List.getElem_map, hτ0]
  · intro k hk
    obtain ⟨hfp, hrd, hfold, hwr⟩ := hsteps k hk
    have hwυ := read_wellFormed hrd (hchain k (by omega))
    simp only [List.getElem_map]
    exact ⟨noBorrowLoanPath_substSymbols hfp ρ, hrd.substSymbolicIds ρ,
      fold_substSymbols hD hfold hwυ ρ, hwr.substSymbolicIds ρ⟩
  · simpa only [List.getElem_map, value_lifetimes_substSymbols] using hHlif
  · simpa only [List.getElem_map] using
      hsub.substSymbolicIds_of_compatRec hD (compat_substSymbolicIds_cond ρ) hwn.toL hwn.closed
        hwp.closed
  · exact hforg.substSymbolicIds_of_compatRec hD (compat_substSymbolicIds_cond ρ) hwc.toL hwc.closed

/-- **Reorg-Forget-MutableBorrow along a layout equivalence** (as
    `BC.DirectReorg.layoutEquivalent`, keeping the step a forget): the kill-step chain is replayed
    from the layout-equivalent borrowed content (`BC.forget_chain_layoutEquivalent`), the
    kill-step subtyping and the forgettability are taken along the equivalence, and the result
    is layout-equivalent to the step's result. -/
theorem BCForgetStep.layoutEquivalent {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω Ω' Ω_a : BC.Env} {H : Finset Lifetime} (hD : D.WellFormed)
    (hr : BC.Env.LayoutEquivalent D Ω_a Ω)
    (hwa : ∀ q ∈ Ω_a.bindings, q.2.WellFormedV D Δ) (hw : ∀ q ∈ Ω.bindings, q.2.WellFormedV D Δ)
    (h : BCForgetStep D Δ Γ Ω H Γ' Ω') :
    ∃ Ω_a', BCForgetStep D Δ Γ Ω_a H Γ' Ω_a' ∧ BC.Env.LayoutEquivalent D Ω_a' Ω' := by
  obtain ⟨ha, hlenPi, hlenγ, hlenτ, hlenυ, hlenυ', hτ0, hH, hsteps, hnd, hHlive, hHfr, hβ, hcons,
    hHlif, hend, hsub, hforg, hwrite, hΓ, hvalid⟩ := h
  obtain ⟨v, ha', hv⟩ := hr.access ha
  obtain ⟨τ_p_a, τ_c_a, rfl, hp, hc⟩ := hv.mutBorrow_right'
  have hwv := envAccess_wellFormed hwa ha'
  have hwτ := envAccess_wellFormed hw ha
  obtain ⟨-, hwpa, hwca, -⟩ := BC.Ty.WellFormedV.mutBorrow_iff.mp hwv
  obtain ⟨-, hwp, hwc, -⟩ := BC.Ty.WellFormedV.mutBorrow_iff.mp hwτ
  subst hτ0
  obtain ⟨τs_a, υs_a, hlτa, hlυa, h0, hrel, hsteps'⟩ :=
    BC.forget_chain_layoutEquivalent hD (hlenPi.trans hlenγ) hlenγ hlenτ hlenυ hlenυ' hsteps
      hwc hwca hc _ le_rfl
  obtain ⟨hreln, hwan, hwn⟩ := hrel _ le_rfl
  have hsub' := BC.Subtype.trans (hreln.subtypeV hD Δ _ ∅ hwan hwn).1
    (BC.Subtype.trans hsub (hp.subtypeV hD Δ _ ∅ hwpa hwp).2)
  have hlif := hHlif
  rw [← BC.Ty.LayoutEquivalent.lifetimes_eq hreln,
    ← BC.Ty.LayoutEquivalent.lifetimes_eq hp] at hlif
  have hforg' := hc.symm.forgettableV hD hwc hwca hforg
  obtain ⟨Ω_a', hwrite', hr'⟩ := hr.write (.bot rfl rfl (hv.compatV hD hwv.2 hwτ)) hwrite
  exact ⟨Ω_a', .intro ha' hlenPi hlenγ hlτa hlυa hlenυ' h0 hH hsteps' hnd hHlive
    hHfr hβ hcons hlif (fun h => hr.symm.endable hD hw hwa (hend h)) hsub' hforg' hwrite'
    hΓ (hr'.allValidLifetimes hvalid), hr'⟩

/-- A reorganization step under a symbol renaming, up to layout equivalence: renaming does
    not reach the type arguments of a constructor application (Reorg-Unfold) nor the content
    of a bottom (Reorg-Forget-MutableBorrow). -/
theorem directReorg_renameSymbolicIds
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env}
    {ρ : SymbolicId → SymbolicId} (hρ : Function.Injective ρ) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (h : BC.DirectReorg D Δ Ξ Ω Ξ' Ω') :
    ∃ Ω_r, BC.DirectReorg D Δ Ξ (Ω.substSymbolicIds ρ) Ξ' Ω_r ∧
      BC.Env.LayoutEquivalent D Ω_r (Ω'.substSymbolicIds ρ) := by
  have hexact (h' : BC.DirectReorg D Δ Ξ (Ω.substSymbolicIds ρ) Ξ' (Ω'.substSymbolicIds ρ)) :
      ∃ Ω_r, BC.DirectReorg D Δ Ξ (Ω.substSymbolicIds ρ) Ξ' Ω_r ∧
        BC.Env.LayoutEquivalent D Ω_r (Ω'.substSymbolicIds ρ) :=
    ⟨_, h', .refl _⟩
  have hend {Ξ₀ : BC.LftCtx} (he : BC.Env.Endable D Δ Ξ₀ Ω) :
      BC.Env.Endable D Δ Ξ₀ (Ω.substSymbolicIds ρ) :=
    he.substSymbolicIdsRec hD (fun p hp => (hw p hp).toL) (fun p hp => (hw p hp).1) ρ
  cases h with
  | fold ha hf hlive hfr hc hend' hwrite hΓ hvalid =>
      exact hexact (.fold (ha.substSymbolicIds ρ) (fold_substSymbols hD hf (envAccess_wellFormed hw ha) ρ)
        hlive hfr hc (fun hne => hend (hend' hne)) (hwrite.substSymbolicIds ρ) hΓ
        (env_allValid_substSymbolicIds ρ hvalid))
  | @unfold p π T αs τs T_d γs ha hd hone hfresh hΓ hwrite =>
      have hwa := envAccess_wellFormed hw ha
      have ha' := ha.substSymbolicIds ρ
      simp only [BC.Ty.substSymbolicIds] at ha'
      obtain ⟨Ω_r, hwrite', hr⟩ := (BC.Env.LayoutEquivalent.refl (Ω.substSymbolicIds ρ)).write
        (unfold_cons_rename_layout ρ hD hd (by omega) hwa.toL hwa.closed)
        (hwrite.substSymbolicIds ρ)
      exact ⟨Ω_r, .unfold ha' hd hone hfresh hΓ hwrite', hr⟩
  | forgetMutBorrow ha hlenPi hlenγ hlenτ hlenυ hlenυ' hτ0 hH hsteps hnd hHlive hHfr hβ hcons
      hHlif hend' hsub hforg hwrite hΓ hvalid =>
      obtain ⟨Ω_r, h', hr⟩ := (BCForgetStep.intro ha hlenPi hlenγ hlenτ hlenυ hlenυ' hτ0 hH hsteps
        hnd hHlive hHfr hβ hcons hHlif hend' hsub hforg hwrite hΓ hvalid).renameSymbols ρ hD hw
      exact ⟨Ω_r, h'.toDirectReorg, hr⟩
  | @freshSymbolic s p π l hf ha hwrite hΓ =>
      apply hexact
      refine .freshSymbolic (s := ρ s) (p := p) (π := π) (τ_lit := l) ?_ ?_ ?_ hΓ
      · rw [BC.Env.symbolicIds_substSymbolicIds]
        intro hs
        obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hs
        exact hf (hρ he ▸ hs)
      · simpa only [BC.Ty.substSymbolicIds] using ha.substSymbolicIds ρ
      · simpa only [BC.Ty.substSymbolicIds] using hwrite.substSymbolicIds ρ
  | @addIfThenElseTrue s p p' π π' τ τ' hg ha hc hl hw' hwrite hΓ =>
      apply hexact
      have hva := envAccess_wellFormed hw ha
      refine .addIfThenElseTrue (s := ρ s) (p := p) (π := π) ?_ (ha.substSymbolicIds ρ)
        (hc.substSymbolicIdsRec hva.toL hw'.toL hva.1.toLCv
          (BC.Ty.ClosedIn.toLCv hw'.closed) ρ) ?_ (hw'.substSymbolicIds ρ) ?_ hΓ
      · simpa only [BC.Ty.substSymbolicIds] using hg.substSymbolicIds ρ
      · exact (allValidLifetimes_substSymbolicIds ρ _ _).mpr hl
      · simpa only [BC.Ty.substSymbolicIds] using hwrite.substSymbolicIds ρ
  | @addIfThenElseFalse s p p' π π' τ τ' hg ha hc hl hw' hwrite hΓ =>
      apply hexact
      have hva := envAccess_wellFormed hw ha
      refine .addIfThenElseFalse (s := ρ s) (p := p) (π := π) ?_ (ha.substSymbolicIds ρ)
        (hc.substSymbolicIdsRec hva.toL hw'.toL hva.1.toLCv
          (BC.Ty.ClosedIn.toLCv hw'.closed) ρ) ?_ (hw'.substSymbolicIds ρ) ?_ hΓ
      · simpa only [BC.Ty.substSymbolicIds] using hg.substSymbolicIds ρ
      · exact (allValidLifetimes_substSymbolicIds ρ _ _).mpr hl
      · simpa only [BC.Ty.substSymbolicIds] using hwrite.substSymbolicIds ρ
  | subtype hΓ hs hv =>
      exact hexact (.subtype hΓ (envSubtype_renameSymbolicIds ρ hD hw hs)
        (env_allValid_substSymbolicIds ρ hv))
  | equiv hle hge hΩ => exact hexact (.equiv hle hge (congrArg (BC.Env.substSymbolicIds ρ) hΩ))
  | freshLifetime hn hΓ hΩ =>
      exact hexact (.freshLifetime hn hΓ (congrArg (BC.Env.substSymbolicIds ρ) hΩ))
  | addConstraint ha hb hΓ hΩ =>
      exact hexact (.addConstraint ha hb hΓ (congrArg (BC.Env.substSymbolicIds ρ) hΩ))
  | collapseLifetimes hm he hn hf hΓ hΩ =>
      apply hexact
      refine .collapseLifetimes hm he hn hf hΓ ?_
      rw [hΩ, env_substSymbolicIds_substLifetimes]
  | eliminateLifetime hfr hα hΓ hcons hΩ =>
      exact hexact (.eliminateLifetime hfr (by rwa [BC.Env.lifetimes_substSymbolicIds]) hΓ hcons
        (congrArg (BC.Env.substSymbolicIds ρ) hΩ))
  | substLifetimes hi hf hΓ hΩ =>
      apply hexact
      refine .substLifetimes hi hf hΓ ?_
      rw [← hΩ, env_substSymbolicIds_substLifetimes]
  | endLifetimes hg he hf hΓ =>
      exact hexact (.endLifetimes hg (hend he) (hf.substSymbolicIds ρ) hΓ)

/-- A reorganization under a symbol renaming, up to layout equivalence. -/
theorem reorg_renameSymbolicIds
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env}
    {ρ : SymbolicId → SymbolicId} (hρ : Function.Injective ρ) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (h : BC.Reorg D Δ Ξ Ω Ξ' Ω') :
    (∃ Ω_r, BC.Reorg D Δ Ξ (Ω.substSymbolicIds ρ) Ξ' Ω_r ∧
      BC.Env.LayoutEquivalent D Ω_r (Ω'.substSymbolicIds ρ) ∧
      ∀ p ∈ Ω_r.bindings, p.2.WellFormedV D Δ) ∧
      Ξ'.frozen = Ξ.frozen ∧ (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) := by
  have key : ∀ {s t : BC.LftCtx × BC.Env},
      Relation.ReflTransGen (fun s t : BC.LftCtx × BC.Env =>
        BC.DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
      (∀ p ∈ s.2.bindings, p.2.WellFormedV D Δ) →
      (∃ Ω_r, BC.Reorg D Δ s.1 (s.2.substSymbolicIds ρ) t.1 Ω_r ∧
        BC.Env.LayoutEquivalent D Ω_r (t.2.substSymbolicIds ρ) ∧
        ∀ p ∈ Ω_r.bindings, p.2.WellFormedV D Δ) ∧
        t.1.frozen = s.1.frozen ∧ (∀ p ∈ t.2.bindings, p.2.WellFormedV D Δ) := by
    intro s t hr
    induction hr with
    | refl =>
        intro hw
        exact ⟨⟨_, .refl, .refl _, env_wellFormed_substSymbolicIds ρ hw⟩, rfl, hw⟩
    | @tail t u hpre hstep ih =>
        intro hw
        obtain ⟨⟨Ω_r, hr, hrel, hwr⟩, hf, hw'⟩ := ih hw
        obtain ⟨Ω₁, h₁, hrel₁⟩ := directReorg_renameSymbolicIds hρ hD hw' hstep
        obtain ⟨Ω₂, h₂, hrel₂, hw₂⟩ :=
          h₁.layoutEquivalent hD (env_wellFormed_substSymbolicIds ρ hw') hwr hrel
        exact ⟨⟨Ω₂, hr.tail h₂, hrel₂.trans hrel₁, hw₂⟩,
          (directReorg_frozen_eq hstep).trans hf, directReorg_wellFormed_full hD hstep hw'⟩
  exact key h.toRTG hw

theorem reorg_prepare
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env}
    {F K : Finset SymbolicId} (hD : D.WellFormed)
    (hp : PreparedSourceNamespace F K Ω)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (h : BC.Reorg D Δ Ξ Ω Ξ' Ω') :
    ∃ ρ : SymbolicId → SymbolicId,
      PreparedCheckingMap F (Ω.symbolicIds ∪ K) ρ ∧
      (∃ Ω_r, BC.Reorg D Δ Ξ (Ω.substSymbolicIds ρ) Ξ' Ω_r ∧
        BC.Env.LayoutEquivalent D Ω_r (Ω'.substSymbolicIds ρ) ∧
        ∀ p ∈ Ω_r.bindings, p.2.WellFormedV D Δ) ∧
      Ω.substSymbolicIds ρ = Ω ∧ Ξ'.frozen = Ξ.frozen ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) ∧
      PreparedSourceNamespace F K (Ω'.substSymbolicIds ρ) := by
  have hrefl : BC.Env.Subtype D Δ Ξ Ω Ω := by
    rw [BC.Env.Subtype.iff_forall₂]
    apply List.forall₂_same.mpr
    intro p hp
    exact ⟨rfl, BC.Subtype.refl' p.2⟩
  obtain ⟨ρ, hρ, hr, hfix, hprepared⟩ :=
    envSubtype_prepare hD hp hw hrefl
  obtain ⟨hrenamed, hfrozen, hw'⟩ := reorg_renameSymbolicIds hρ.1 hD hw h
  refine ⟨ρ, hρ, hrenamed, hfix, hfrozen, hw', ?_⟩
  apply Finset.disjoint_left.mpr
  intro s hs hf
  obtain hs | hs := Finset.mem_union.mp hs
  · rw [BC.Env.symbolicIds_substSymbolicIds] at hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact hρ.2.2 t hf
  · exact Finset.disjoint_left.mp hp (Finset.mem_union_right Ω.symbolicIds hs) hf

/-- The constructor application written by Reorg-Unfold is compatible with the unfolded
    ADT (Compat-Cons-Adt). -/
theorem unfold_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {n : Nat}
    {γs : List (Option Lifetime)} (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hn : n < T_d.constructors.length)
    (hwo : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ)
    (hco : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).Closed) :
    BC.Compat D (.cons T n τs (T_d.fieldTypesExists n αs τs γs))
      (.adt T (αs.map BC.LftVar.ofOpt) τs) := by
  obtain ⟨⟨T_d', hd', hlenα, hlenTV⟩, hτsW⟩ := BC.Ty.WellFormedL.adt_iff.mp hwo
  obtain rfl := hd.unique hd'
  have hτsL : ∀ τ ∈ τs, τ.WellFormedLayout D Δ := fun τ hτ =>
    (BC.Ty.WellFormed.iff_closed_L.mpr
      ⟨BC.Tys.LC_iff.mp hco.2 τ hτ, hτsW τ hτ⟩).toLayout
  refine BC.Compat.consAdtOld rfl rfl hd (by simpa using hlenα.symm) rfl
    (fun j _ => .reflOld rfl) hn rfl
    (by simp only [BC.TypeDecl.length_fieldTypesExists, BC.TypeDecl.length_fieldTypes,
      BC.Constructor.types, List.length_map]) (fun k hk => ?_) hlenTV.symm
  exact BC.TypeDecl.fieldTypesExists_compat_fieldTypes hD hd hlenTV hτsL k hk
    (by simpa only [BC.TypeDecl.length_fieldTypes, BC.TypeDecl.length_fieldTypesExists,
      BC.Constructor.types, List.length_map] using hk)

/-- The constructor application written by Reorg-Unfold is well formed. -/
theorem unfold_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {n : Nat}
    {γs : List (Option Lifetime)} (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hn : n < T_d.constructors.length)
    (hw : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedV D Δ) :
    (BC.Ty.cons T n τs (T_d.fieldTypesExists n αs τs γs)).WellFormed D Δ := by
  have hc := unfold_compat (γs := γs) hD hd hn hw.toL hw.closed
  have hcl := (BC.Compat.closed_iff hD hc).mpr hw.closed
  exact BC.Ty.WellFormed.iff_closed_L.mpr ⟨hcl, (BC.Compat.wellFormedL_iff hD hc hcl).mpr hw.toL⟩

theorem liftContext_extend_nil (Γ Ξ : BC.LftCtx) (σ : Lifetime → Lifetime) (γs : List Lifetime) :
    liftContext Γ (Ξ.extend γs []) σ = (liftContext Γ Ξ σ).extend (γs.map σ) [] := by
  apply BC.LftCtx.ext
  · ext a
    simp only [liftContext, BC.LftCtx.substLifetimes, Finset.mem_union, Finset.mem_image,
      BC.LftCtx.extend_nil_live, List.mem_map]
    constructor
    · rintro (h | ⟨b, hb | hb, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨b, hb, rfl⟩)
      · exact Or.inr ⟨b, hb, rfl⟩
    · rintro ((h | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, Or.inl hb, rfl⟩
      · exact Or.inr ⟨b, Or.inr hb, rfl⟩
  · change Γ.live ∪ (Ξ.extend γs []).frozen.image σ =
      ((liftContext Γ Ξ σ).extend (γs.map σ) []).frozen
    rw [BC.LftCtx.extend_nil_frozen, BC.LftCtx.extend_nil_frozen]
    rfl
  · ext c
    rw [BC.LftCtx.mem_extend_nil_constraints]
    change c ∈ Γ.constraints ∪ (Ξ.extend γs []).constraints.image _ ↔
      c ∈ Γ.constraints ∪ Ξ.constraints.image _
    simp only [Finset.mem_union, Finset.mem_image, BC.LftCtx.mem_extend_nil_constraints]

theorem lftCtx_killSet_empty (Γ : BC.LftCtx) : Γ.kill ∅ = Γ := by
  apply BC.LftCtx.ext
  · simp [BC.LftCtx.kill]
  · simp [BC.LftCtx.kill]
  · simp [BC.LftCtx.kill]

/-- A renaming substitution renames the free lifetime arguments. -/
theorem map_ofOpt_subst (σ : BC.RenSubst) (αs : List (Option Lifetime)) :
    (αs.map BC.LftVar.ofOpt).map (BC.LftVar.subst (σ : BC.Subst)) =
      (αs.map (Option.map σ.lft)).map BC.LftVar.ofOpt := by
  simp only [List.map_map]
  exact List.map_congr_left fun a _ => by
    simp only [Function.comp_apply, BC.RenSubst.lftVar_subst]
    exact BC.LftVar.map_rename_ofOpt σ.lft a

/-- Fold-Cons under a total substitution, with the hidden lifetimes renamed. -/
theorem fold_subst {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ' : BC.LftCtx}
    {σ : BC.RenSubst} {γs : List Lifetime} {τ τ' : BC.Ty}
    (hD : D.WellFormed) (B : Finset String)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ')
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hnamesB : ∀ x ∈ Δ_d.names, x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ_d x → BC.Forgettable D Δ Γ' ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (htypes : ∀ x ∈ Δ_d.names, (σ.applyTy x).WellFormed D Δ)
    (hcl : ∀ a, (σ.ty a).ClosedIn [])
    (hnd : (γs.map σ.lft).Nodup)
    (h : BC.Fold D Δ_d Ξ γs τ τ') (hw : τ.WellFormedV D Δ_d) :
    BC.Fold D Δ Γ' (γs.map σ.lft) (τ.subst σ) (τ'.subst σ) := by
  have hw' := fold_target_wellFormedV hD h hw
  cases h with
  | @cons T T_d n αs' τs τs' υs τf hv₀ hv₁ hd hn hαs hlenτ hτs hγ _ hτf hlenυ hsub =>
      subst hv₀; subst hv₁; subst hτf
      obtain ⟨⟨T_d', hd', -, hlenTV⟩, -, -⟩ := BC.Ty.WellFormedV.adt_iff.mp hw'
      obtain rfl := hd.unique hd'
      obtain ⟨hτsW, -, hυsW⟩ := BC.Ty.WellFormedV.cons_iff.mp hw
      have hF := fieldTypes_subst_exists (σ := σ) (n := n) (αs := αs') (γs := γs.map some)
        hD hd (le_of_eq hlenTV)
      rw [List.map_map] at hF
      simp only [BC.Ty.subst, map_ofOpt_subst]
      refine .cons rfl rfl hd hn (by simpa only [List.length_map] using hαs)
        (by simpa only [List.length_map] using hlenτ) ?_ (by simpa only [List.length_map] using hγ)
        hnd rfl ?_ ?_
      · intro j hj
        simp only [List.length_map] at hj
        simpa only [List.getElem_map] using
          compat_subst_of_closed hD hcl (hτsW _ (List.getElem_mem hj)).arityOk (hτs j hj)
      · simpa only [List.length_map, BC.TypeDecl.length_fieldTypesExists] using hlenυ
      · intro k hk
        simp only [List.length_map] at hk
        have hk' : k < ((T_d.fieldTypesExists n αs' τs' (γs.map some)).map (BC.Ty.subst σ)).length := by
          simpa only [List.length_map] using hlenυ ▸ hk
        have hs := subtype_subst hD B hm hbound hnamesB hvars hwf htypes
          (hυsW _ (List.getElem_mem hk)).toWF.toLayout (hsub k hk)
        simp only [Finset.image_empty] at hs
        have he : (T_d.fieldTypesExists n (αs'.map (Option.map σ.lft)) (τs'.map (BC.Ty.subst σ))
            ((γs.map σ.lft).map some)) =
            (T_d.fieldTypesExists n αs' τs' (γs.map some)).map (BC.Ty.subst σ) := by
          rw [hF, List.map_map]
          simp only [Function.comp_def, Option.map_some]
        simp only [List.getElem_map, he]
        exact hs

/-- A borrow-free path under a substitution. -/
theorem noBorrowLoanPath_subst {τ : BC.Ty} {P : BC.PathElems} (h : BC.NoBorrowLoanPath τ P)
    (σ : BC.RenSubst) : BC.NoBorrowLoanPath (τ.subst σ) P := by
  induction h with
  | empty he => exact .empty he
  | box hv hp _ ih =>
      subst hv
      simp only [BC.Ty.subst]
      exact .box rfl hp ih
  | fieldTuple hv hg hp _ ih =>
      subst hv
      simp only [BC.Ty.subst]
      exact .fieldTuple rfl (by simp only [List.getElem?_map, hg, Option.map_some]) hp ih
  | fieldCons hv hg hp _ ih =>
      subst hv
      simp only [BC.Ty.subst]
      exact .fieldCons rfl (by simp only [List.getElem?_map, hg, Option.map_some]) hp ih

/-- A free lifetime of an instantiated closed value is the image of one of its own, or a
    live lifetime of the context of the type arguments. -/
theorem mem_lifetimes_subst {Γ : BC.LftCtx} {σ : BC.RenSubst} (hcl : ∀ a, (σ.ty a).ClosedIn [])
    (hty : ∀ a, (σ.ty a).ValidLifetimes Γ) {v : BC.Ty} {x : Lifetime}
    (hx : x ∈ (v.subst σ).lifetimes) : (∃ y ∈ v.lifetimes, σ.lft y = x) ∨ x ∈ Γ.live := by
  let K : BC.LftCtx :=
    ⟨v.lifetimes, ∅, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  let K' : BC.LftCtx := ⟨v.lifetimes.image σ.lft ∪ Γ.live, ∅, ∅, Finset.empty_subset _,
    fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hK : v.ValidLifetimes K := BC.Ty.allLive_of_lifetimes v (fun _ hα => hα)
  have h := BC.Ty.ValidLifetimes.subst (Γ := K) (Γ' := K') hcl
    (fun _ hα => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hα))
    (fun a => (hty a).mono (fun _ hα => Finset.mem_union_right _ hα)) hK
  rcases Finset.mem_union.mp (BC.Ty.lifetimes_allLive h x hx) with h | h
  · exact Or.inl (Finset.mem_image.mp h)
  · exact Or.inr h

/-- Extending a context with constraints whose longer side is live kills nothing. -/
theorem extendConstraints_eq_extendPre {Γ : BC.LftCtx} {C : Finset BC.LftConstraint}
    (hC : ∀ c ∈ C, c.longer ∈ Γ.live) :
    Γ.extendConstraints C = Γ.extendPre []
      (C.toList.map fun c => (⟨some c.shorter, some c.longer⟩ : BC.LftOptConstraint)) := by
  unfold BC.LftCtx.extendConstraints
  rw [BC.LftCtx.extend_eq_killSet]
  have hk : Γ.extendKilled []
      (C.toList.map fun c => (⟨some c.shorter, some c.longer⟩ : BC.LftOptConstraint)) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨-, c, hc, -, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hc
    exact BC.LftDead.not_live (α := d.longer) hd
      (BC.LftCtx.mem_extendPre_live.mpr (Or.inl (hC d (Finset.mem_toList.mp hd'))))
  rw [hk]
  apply BC.LftCtx.ext
  · simp [BC.LftCtx.kill]
  · simp [BC.LftCtx.kill]
  · simp [BC.LftCtx.kill]

/-- Adding constraints whose longer side is live is a weakening. -/
theorem ctxLe_extendConstraints {Γ : BC.LftCtx} {C : Finset BC.LftConstraint}
    (hC : ∀ c ∈ C, c.longer ∈ Γ.live) : BC.Ctx.Le Γ (Γ.extendConstraints C) := by
  rw [extendConstraints_eq_extendPre hC]
  refine BC.Ctx.Le.of_subset (fun c hc => Finset.mem_union_left _ hc) ?_
  intro x hx
  exact BC.LftDead.dead rfl fun hl =>
    hx ((BC.LftCtx.mem_extendPre_live.mp hl).elim id (fun h => absurd h List.not_mem_nil))

/-- A lifetime morphism extends to the constraints it renames, when their longer sides are
    live and live lifetimes stay live. -/
theorem lftMorphism_extendConstraints {f : Lifetime → Lifetime} {Ξ Γt : BC.LftCtx}
    (hm : FrozenForget.LftMorphism (Option.map f) Ξ Γt)
    (hlive : ∀ α ∈ Ξ.live, f α ∈ Γt.live) {C : Finset BC.LftConstraint}
    (hC : ∀ c ∈ C, c.longer ∈ Ξ.live) :
    FrozenForget.LftMorphism (Option.map f) (Ξ.extendConstraints C)
      (Γt.extendConstraints (C.image fun c => (⟨f c.shorter, f c.longer⟩ : BC.LftConstraint))) := by
  have hC' : ∀ c ∈ C.image (fun c => (⟨f c.shorter, f c.longer⟩ : BC.LftConstraint)),
      c.longer ∈ Γt.live := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    exact hlive _ (hC d hd)
  have hup := ctxLe_extendConstraints hC'
  rw [extendConstraints_eq_extendPre hC'] at hup ⊢
  rw [extendConstraints_eq_extendPre hC]
  have hdead : ∀ {α}, BC.LftDead (Ξ.extendPre []
      (C.toList.map fun c => (⟨some c.shorter, some c.longer⟩ : BC.LftOptConstraint))) α →
      BC.LftDead (Γt.extendPre [] ((C.image fun c => (⟨f c.shorter, f c.longer⟩ :
        BC.LftConstraint)).toList.map fun c =>
          (⟨some c.shorter, some c.longer⟩ : BC.LftOptConstraint))) (Option.map f α) := by
    intro α hd
    cases hd with
    | @dead a hdeq hn =>
        cases hdeq
        have hd₀ : BC.LftDead Ξ (some a) :=
          .dead rfl fun h => hn (BC.LftCtx.mem_extendPre_live.mpr (Or.inl h))
        have hd₁ : BC.LftDead Γt (some (f a)) := hm.dead hd₀
        exact .dead rfl fun h => BC.LftDead.not_live hd₁
          ((BC.LftCtx.mem_extendPre_live.mp h).elim id (fun h => absurd h List.not_mem_nil))
    | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  refine ⟨hm.empty, ?_, hdead⟩
  intro α β h
  generalize hE : Ξ.extendPre []
    (C.toList.map fun c => (⟨some c.shorter, some c.longer⟩ : BC.LftOptConstraint)) = E at h
  induction h with
  | refl heq => exact .reflOld (congrArg _ heq)
  | @assum u v hc =>
      subst hE
      rcases BC.LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨c, hc, hs, hl⟩, hu, hv⟩
      · exact hup.lftLe (hm.le (.assum hc))
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        simp only [Option.some.injEq] at hs hl
        subst hs hl
        have hu' := (BC.LftCtx.mem_extendPre_live.mp hu).elim id (fun h => absurd h List.not_mem_nil)
        have hv' := (BC.LftCtx.mem_extendPre_live.mp hv).elim id (fun h => absurd h List.not_mem_nil)
        exact .assum (BC.LftCtx.mem_extendPre_constraints_of
          (c := ⟨some (f d.shorter), some (f d.longer)⟩)
          (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_image_of_mem _
            (Finset.mem_toList.mp hd)), rfl⟩) rfl rfl
          (BC.LftCtx.mem_extendPre_live.mpr (Or.inl (hlive _ hu')))
          (BC.LftCtx.mem_extendPre_live.mpr (Or.inl (hlive _ hv'))))
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      subst hE
      exact .deadLe (hdead hd)

/-- The fold case of `callee_directReorg`, as a `BCFoldStep`: Reorg-Fold of a callee body
    instantiated at its call, hiding the instantiated `γ⃗`. -/
theorem callee_foldStep
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved : Env} {Ω Ω' : BC.Env} {θ : SymbolicId → SymbolicId}
    {p : BC.Place} {π : BC.Path} {τ τ' : BC.Ty} {γs : List Lifetime}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (ha : BC.Env.PlaceProj Ξ Ω p .mut τ π) (hfold : BC.Fold D f_d.tyVarCtx Ξ γs τ τ')
    (hlive : γs.toFinset ⊆ Ξ.live) (hfr : γs.toFinset ∩ Ξ.frozen = ∅)
    (hcon : ∀ c ∈ Ξ.constraints, c.shorter ≠ c.longer →
      c.shorter ∉ γs.toFinset ∧ c.longer ∉ γs.toFinset)
    (hend' : γs ≠ [] → BC.Env.Endable D f_d.tyVarCtx Ξ Ω) (hwrite : BC.Env.Write Ω π τ' Ω')
    (hvalid : BC.Env.ValidLifetimes (Ξ.kill γs.toFinset) Ω') :
    BCFoldStep D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ω.substSymbolicIds θ))
      (γs.map σ.lft) (liftContext Γ (Ξ.kill γs.toFinset) σ.applyLft)
      (substEnv σ (Ω'.substSymbolicIds θ)) := by
  have hm := liftContext_source_morphism hσlft hfresh
    (fun α ha => Ξ.frozenLive (hsig α ha))
  have htypes : ∀ a ∈ f_d.tyVarCtx.names, (σ.applyTy a).WellFormed D Δ := by
    intro a ha
    change a ∈ f_d.typeVars at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
  have hcl : ∀ a, (σ.ty a).ClosedIn [] := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))).closed
    · have : σ.ty a = .var a := hfallback a ha
      rw [this]
      trivial
  have hfrz := directReorg_frozen_eq (.fold ha hfold hlive hfr hcon hend' hwrite rfl hvalid)
  have hsep : ∀ γ β, γ ∉ f_d.lifetimes → σ.applyLft γ = σ.applyLft β → γ = β := by
    intro γ β hγ he
    by_cases hb : β ∈ f_d.lifetimes
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      have hmem := List.mem_of_getElem?
        (hσlft i f_d.lifetimes[i] (List.getElem?_eq_getElem hi))
      exact absurd (he ▸ hmem) (hfresh.2 γ hγ).2.1
    · exact hfresh.1 γ β hγ hb he
  have hnotsig : ∀ γ ∈ γs, γ ∉ f_d.lifetimes := by
    intro γ hγ hs
    have hm : γ ∈ γs.toFinset ∩ Ξ.frozen :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hsig γ hs⟩
    rw [hfr] at hm
    exact Finset.notMem_empty γ hm
  have hγnd : γs.Nodup := by
    cases hfold with
    | cons _ _ _ _ _ _ _ _ hnd _ _ _ => exact hnd
  have hnd' : (γs.map σ.lft).Nodup :=
    hγnd.map_on (fun x hx y hy he => hsep x y (hnotsig x hx) he)
  have hwτ := envAccess_wellFormed hwΩ ha
  have hfσ := fold_subst (Γ' := liftContext Γ Ξ σ.applyLft) hD f_d.typeVars.toFinset hm
    (type_variable_forget_support f_d) (type_variable_names_support f_d)
    (callee_type_variable_forgettable hD hσty hw hl hf
      (fun _ hc => liftContext_caller_constraint hc))
    (callee_type_variable_wellFormed hσty hw) htypes hcl hnd'
    (fold_substSymbols hD hfold hwτ θ) (hwτ.substSymbolicIds θ)
  have hgroup : BC.NoOutliveFrozen Ξ γs.toFinset := by
    intro α hα
    apply (Ξ.kill γs.toFinset).frozenLive
    rw [hfrz]
    exact hα
  have hctx : liftContext Γ (Ξ.kill γs.toFinset) σ.applyLft =
      (liftContext Γ Ξ σ.applyLft).kill (γs.map σ.lft).toFinset := by
    rw [← liftContext_killSet hσlft hfresh hsig hgroup]
    congr 1
    ext x
    simp [BC.RenSubst.applyLft]
  have ha' := envAccess_subst_lift hm (ha.substSymbolicIds θ)
  simp only [substCapa] at ha'
  refine ⟨_, _, _, _, ha', hfσ, ?_, ?_, ?_, ?_,
    envWrite_subst (σ := σ) (hwrite.substSymbolicIds θ), hctx, ?_⟩
  · intro x hx
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact (liftContext_live _ _ _ _).mpr
      (Or.inr ⟨γ, hlive (List.mem_toFinset.mpr hγ), rfl⟩)
  · apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx₁)
    change σ.applyLft γ ∈ Γ.live ∪ Ξ.frozen.image σ.applyLft at hx₂
    rcases Finset.mem_union.mp hx₂ with hx₂ | hx₂
    · exact (hfresh.2 γ (hnotsig γ hγ)).1 hx₂
    · obtain ⟨β, hβ, he⟩ := Finset.mem_image.mp hx₂
      obtain rfl := hsep γ β (hnotsig γ hγ) he.symm
      have hm : γ ∈ γs.toFinset ∩ Ξ.frozen :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hβ⟩
      rw [hfr] at hm
      exact Finset.notMem_empty γ hm
  · have hnot : ∀ (x : Lifetime), x ∈ Γ.live → x ∉ (γs.map σ.lft).toFinset := by
      intro x hx hm
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact (hfresh.2 γ (hnotsig γ hγ)).1 hx
    have himg : ∀ δ, δ ∉ γs.toFinset → σ.applyLft δ ∉ (γs.map σ.lft).toFinset := by
      intro δ hδ hm
      obtain ⟨γ, hγ, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      obtain rfl := hsep γ δ (hnotsig γ hγ) he
      exact hδ (List.mem_toFinset.mpr hγ)
    intro c hc hne
    change c ∈ Γ.constraints ∪
      Ξ.constraints.image (BC.LftConstraint.substLifetimes σ.applyLft) at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ⟨hnot _ (Γ.liveValid c hc).1, hnot _ (Γ.liveValid c hc).2⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
      have hne' : d.shorter ≠ d.longer := fun he => hne (by
        simp only [BC.LftConstraint.substLifetimes, he])
      obtain ⟨hs, hl'⟩ := hcon d hd hne'
      exact ⟨himg _ hs, himg _ hl'⟩
  · intro hne
    have hne₀ : γs ≠ [] := fun he => hne (by rw [he, List.map_nil])
    have hgroup₀ : BC.NoOutliveFrozen Ξ ∅ := by
      intro α hα
      rw [lftCtx_killSet_empty]
      exact Ξ.frozenLive hα
    intro x τ hq
    obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hre
    have heu := (hend' hne₀ u.1 u.2 hu).substSymbolicIdsRec hD (hwΩ u hu).toL (hwΩ u hu).1 θ
    have he' := callee_endable_subst hD hσlft hσty hfallback hfresh hsig hgroup₀ hw hl
      heargs hf ((hwΩ u hu).substSymbolicIds θ).toWF.toLayout
      (by rw [lftCtx_killSet_empty]; exact heu)
    rw [Finset.image_empty, lftCtx_killSet_empty] at he'
    exact he'
  · intro x τ hq
    obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hre
    exact callee_allValid_subst hσty hfallback hcl hl
      ((allValidLifetimes_substSymbolicIds θ _ _).mpr (hvalid u.1 u.2 hu))

/-- The forget case of `callee_directReorg`, as a `BCForgetStep`: Reorg-Forget-MutableBorrow
    of a callee body instantiated at its call, hiding the instantiated `H`, up to layout
    equivalence (the substitution does not reach the content of the new bottom). -/
theorem callee_forgetStep
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved : Env} {Ω Ω' : BC.Env} {θ : SymbolicId → SymbolicId}
    {p : BC.Place} {π : BC.Path} {β : Lifetime} {τ_p τ_c : BC.Ty} {n : Nat}
    {Pis : List BC.PathElems} {γss : List (List Lifetime)} {κs υs υs' : List BC.Ty}
    {H : Finset Lifetime}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (ha : BC.Env.PlaceProj Ξ Ω p .mut (.mutBorrow (some β) τ_p τ_c) π)
    (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n) (hlenτ : κs.length = n + 1)
    (hlenυ : υs.length = n) (hlenυ' : υs'.length = n) (hτ0 : κs[0] = τ_c)
    (hH : H = γss.flatten.toFinset)
    (hsteps : ∀ k (hk : k < n),
      BC.NoBorrowLoanPath κs[k] Pis[k] ∧
      BC.Ty.Read κs[k] Pis[k] υs[k] ∧
      BC.Fold D f_d.tyVarCtx (Ξ.killOpt (some β)) γss[k] υs[k] υs'[k] ∧
      BC.Ty.Write κs[k] Pis[k] υs'[k] κs[k + 1])
    (hnd : γss.flatten.Nodup) (hHlive : H ⊆ Ξ.live) (hHfr : H ∩ Ξ.frozen = ∅) (hβ : β ∉ H)
    (hcons : ∀ c ∈ Ξ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    (hHlif : H ∩ (κs[n].lifetimes ∪ τ_p.lifetimes) = ∅)
    (hend' : H ≠ ∅ → BC.Env.Endable D f_d.tyVarCtx Ξ Ω)
    (hsub : BC.Subtype D f_d.tyVarCtx (Ξ.killOpt (some β)) ∅ κs[n] τ_p)
    (hforg : BC.Forgettable D f_d.tyVarCtx
      (Ξ.extendConstraints (H.image (fun γ => (⟨β, γ⟩ : BC.LftConstraint)))) ∅ true τ_c)
    (hwrite : BC.Env.Write Ω π (.bot (.mutBorrow (some β) τ_p τ_c)) Ω')
    (hvalid : BC.Env.ValidLifetimes (Ξ.kill H) Ω') :
    ∃ Ω_r, BCForgetStep D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ω.substSymbolicIds θ))
      (γss.map (List.map σ.lft)).flatten.toFinset (liftContext Γ (Ξ.kill H) σ.applyLft) Ω_r ∧
      BC.Env.LayoutEquivalent D Ω_r (substEnv σ (Ω'.substSymbolicIds θ)) := by
  have hm := liftContext_source_morphism hσlft hfresh
    (fun α ha => Ξ.frozenLive (hsig α ha))
  have htypes : ∀ a ∈ f_d.tyVarCtx.names, (σ.applyTy a).WellFormed D Δ := by
    intro a ha
    change a ∈ f_d.typeVars at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
  have hcl : ∀ a, (σ.ty a).ClosedIn [] := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))).closed
    · have : σ.ty a = .var a := hfallback a ha
      rw [this]
      trivial
  have hfrz := directReorg_frozen_eq (.forgetMutBorrow ha hlenPi hlenγ hlenτ hlenυ hlenυ' hτ0 hH
    hsteps hnd hHlive hHfr hβ hcons hHlif hend' hsub hforg hwrite rfl hvalid)
  subst hH
  let S : BC.Ty → BC.Ty := fun v => (v.substSymbolicIds θ).subst σ
  let Γt := liftContext Γ Ξ σ.applyLft
  have hsep : ∀ γ β, γ ∉ f_d.lifetimes → σ.applyLft γ = σ.applyLft β → γ = β := by
    intro γ β hγ he
    by_cases hb : β ∈ f_d.lifetimes
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      have hmem := List.mem_of_getElem?
        (hσlft i f_d.lifetimes[i] (List.getElem?_eq_getElem hi))
      exact absurd (he ▸ hmem) (hfresh.2 γ hγ).2.1
    · exact hfresh.1 γ β hγ hb he
  have hnotsig : ∀ γ ∈ γss.flatten, γ ∉ f_d.lifetimes := by
    intro γ hγ hs
    have hm' : γ ∈ γss.flatten.toFinset ∩ Ξ.frozen :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hsig γ hs⟩
    rw [hHfr] at hm'
    exact Finset.notMem_empty γ hm'
  have hflat : (γss.map (List.map σ.lft)).flatten = γss.flatten.map σ.lft := by
    rw [List.map_flatten]
  have hmemH : ∀ {x}, x ∈ (γss.map (List.map σ.lft)).flatten.toFinset →
      ∃ γ ∈ γss.flatten, σ.applyLft γ = x := by
    intro x hx
    rw [hflat, List.mem_toFinset] at hx
    exact List.mem_map.mp hx
  have hwa := envAccess_wellFormed hwΩ ha
  obtain ⟨-, hwp, hwc, -⟩ := BC.Ty.WellFormedV.mutBorrow_iff.mp hwa
  have hchain : ∀ k (hk : k ≤ n), (κs[k]'(by omega)).WellFormedV D f_d.tyVarCtx := by
    intro k
    induction k with
    | zero => intro _; simpa only [hτ0] using hwc
    | succ k ih =>
        intro hk
        obtain ⟨-, hrd, hfold, hwr⟩ := hsteps k (by omega)
        have hwk := ih (by omega)
        have hwυ := read_wellFormed hrd hwk
        exact write_wellFormed hD hwr hrd hwk (fold_compat hD hfold hwυ.2 hwυ.1)
  have hwn := hchain n le_rfl
  have hlive : ∀ α ∈ Ξ.live, σ.applyLft α ∈ Γt.live :=
    fun α hα => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, hα, rfl⟩)
  have hmk : FrozenForget.LftMorphism (Option.map σ.applyLft) (Ξ.killOpt (some β))
      (Γt.killOpt (some (σ.applyLft β))) := hm.kill (some β)
  have hvarsK := callee_type_variable_forgettable hD hσty hw hl hf
    (fun _ hc => (BC.Ctx.Le.kill_self Γt (some (σ.applyLft β))).lftLe
      (liftContext_caller_constraint hc))
  have hgroup : BC.NoOutliveFrozen Ξ γss.flatten.toFinset := by
    intro α hα
    apply (Ξ.kill γss.flatten.toFinset).frozenLive
    rw [hfrz]
    exact hα
  have hctx : liftContext Γ (Ξ.kill γss.flatten.toFinset) σ.applyLft =
      Γt.kill (γss.map (List.map σ.lft)).flatten.toFinset := by
    rw [← liftContext_killSet hσlft hfresh hsig hgroup]
    congr 1
    ext x
    rw [hflat]
    simp only [BC.RenSubst.applyLft, Finset.mem_image, List.mem_toFinset, List.mem_map,
      List.mem_flatten]
  have ha' := envAccess_subst_lift hm (ha.substSymbolicIds θ)
  simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, substCapa] at ha'
  have hw' := envWrite_subst (σ := σ) (hwrite.substSymbolicIds θ)
  simp only [BC.Ty.substSymbolicIds, BC.Ty.subst] at hw'
  have hcomp : BC.Compat D
      ((BC.Ty.mutBorrow (some β) τ_p τ_c).substSymbolicIds θ |>.subst σ)
      ((BC.Ty.mutBorrow (some β) τ_p τ_c).subst σ) :=
    compat_subst_of_closed hD hcl (hwa.substSymbolicIds θ).toWF.arityOk
      (hwa.compat_substSymbolicIds θ).symm
  simp only [BC.Ty.substSymbolicIds, BC.Ty.subst] at hcomp
  obtain ⟨Ω_r, hwrite', hr⟩ :=
    (BC.Env.LayoutEquivalent.refl _).write (.bot rfl rfl hcomp) hw'
  have hC : ∀ c ∈ γss.flatten.toFinset.image (fun γ => (⟨β, γ⟩ : BC.LftConstraint)),
      c.longer ∈ Ξ.live := by
    intro c hc
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hc
    exact hHlive hγ
  have hmE := lftMorphism_extendConstraints hm hlive hC
  have hCeq : (γss.flatten.toFinset.image (fun γ => (⟨β, γ⟩ : BC.LftConstraint))).image
      (fun c => (⟨σ.applyLft c.shorter, σ.applyLft c.longer⟩ : BC.LftConstraint)) =
      (γss.map (List.map σ.lft)).flatten.toFinset.image
        (fun γ => (⟨σ.applyLft β, γ⟩ : BC.LftConstraint)) := by
    ext c
    simp only [Finset.mem_image, List.mem_toFinset, hflat, List.mem_map]
    constructor
    · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
      exact ⟨σ.lft γ, ⟨γ, hγ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
      exact ⟨⟨β, γ⟩, ⟨γ, hγ, rfl⟩, rfl⟩
  rw [hCeq] at hmE
  have hC' : ∀ c ∈ (γss.map (List.map σ.lft)).flatten.toFinset.image
      (fun γ => (⟨σ.applyLft β, γ⟩ : BC.LftConstraint)), c.longer ∈ Γt.live := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨γ, hγ, rfl⟩ := hmemH hx
    exact hlive γ (hHlive (List.mem_toFinset.mpr hγ))
  have hvarsE := callee_type_variable_forgettable hD hσty hw hl hf
    (fun _ hc => (ctxLe_extendConstraints hC').lftLe (liftContext_caller_constraint hc))
  have hty : ∀ a, (σ.ty a).ValidLifetimes Γ := callee_type_variable_allValid hσty hfallback hl
  have hcase : ∀ {v : BC.Ty} {γ : Lifetime}, v.WellFormedV D f_d.tyVarCtx →
      γ ∈ γss.flatten → σ.applyLft γ ∈ (S v).lifetimes → γ ∈ v.lifetimes := by
    intro v γ hv hγ hm'
    rcases mem_lifetimes_subst hcl hty hm' with ⟨y, hy, he⟩ | hl'
    · rw [value_lifetimes_substSymbols] at hy
      obtain rfl := hsep γ y (hnotsig γ hγ) he.symm
      exact hy
    · exact absurd hl' (hfresh.2 γ (hnotsig γ hγ)).1
  refine ⟨Ω_r, .intro (τs := κs.map S) (υs := υs.map S) (υs' := υs'.map S)
    (γss := γss.map (List.map σ.lft))
    ha' (by simpa only [List.length_map] using hlenPi)
    (by simpa only [List.length_map] using hlenγ) (by simpa only [List.length_map] using hlenτ)
    (by simpa only [List.length_map] using hlenυ)
    (by simpa only [List.length_map] using hlenυ') ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hwrite' hctx ?_, hr⟩
  · simp only [List.getElem_map, hτ0, S]
  · intro k hk
    obtain ⟨hfp, hrd, hfold, hwr⟩ := hsteps k hk
    have hwυ := read_wellFormed hrd (hchain k (by omega))
    have hk' : k < γss.length := by omega
    have hndk : (γss[k].map σ.lft).Nodup := by
      have hn₀ := (List.nodup_flatten.mp hnd).1 _ (List.getElem_mem hk')
      exact hn₀.map_on fun x hx y hy he => hsep x y
        (hnotsig x (List.mem_flatten.mpr ⟨_, List.getElem_mem hk', hx⟩)) he
    have hfσ := fold_subst (Γ' := Γt.killOpt (some (σ.applyLft β))) hD f_d.typeVars.toFinset
      hmk (type_variable_forget_support f_d) (type_variable_names_support f_d) hvarsK
      (callee_type_variable_wellFormed hσty hw) htypes hcl hndk
      (fold_substSymbols hD hfold hwυ θ) (hwυ.substSymbolicIds θ)
    simp only [List.getElem_map]
    exact ⟨noBorrowLoanPath_subst (noBorrowLoanPath_substSymbols hfp θ) σ,
      read_subst (hrd.substSymbolicIds θ), hfσ, write_subst (hwr.substSymbolicIds θ)⟩
  · rw [hflat]
    exact hnd.map_on fun x hx y _ he => hsep x y (hnotsig x hx) he
  · intro x hx
    obtain ⟨γ, hγ, rfl⟩ := hmemH hx
    exact hlive γ (hHlive (List.mem_toFinset.mpr hγ))
  · apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
    obtain ⟨γ, hγ, rfl⟩ := hmemH hx₁
    change σ.applyLft γ ∈ Γ.live ∪ Ξ.frozen.image σ.applyLft at hx₂
    rcases Finset.mem_union.mp hx₂ with hx₂ | hx₂
    · exact (hfresh.2 γ (hnotsig γ hγ)).1 hx₂
    · obtain ⟨β', hβ', he⟩ := Finset.mem_image.mp hx₂
      obtain rfl := hsep γ β' (hnotsig γ hγ) he.symm
      have hm' : γ ∈ γss.flatten.toFinset ∩ Ξ.frozen :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hβ'⟩
      rw [hHfr] at hm'
      exact Finset.notMem_empty γ hm'
  · intro hmem
    obtain ⟨γ, hγ, he⟩ := hmemH hmem
    exact hβ (hsep γ β (hnotsig γ hγ) he ▸ List.mem_toFinset.mpr hγ)
  · have hnot : ∀ (x : Lifetime), x ∈ Γ.live →
        x ∉ (γss.map (List.map σ.lft)).flatten.toFinset := by
      intro x hx hm'
      obtain ⟨γ, hγ, rfl⟩ := hmemH hm'
      exact (hfresh.2 γ (hnotsig γ hγ)).1 hx
    have himg : ∀ δ, δ ∉ γss.flatten.toFinset →
        σ.applyLft δ ∉ (γss.map (List.map σ.lft)).flatten.toFinset := by
      intro δ hδ hm'
      obtain ⟨γ, hγ, he⟩ := hmemH hm'
      obtain rfl := hsep γ δ (hnotsig γ hγ) he
      exact hδ (List.mem_toFinset.mpr hγ)
    intro c hc hne
    change c ∈ Γ.constraints ∪
      Ξ.constraints.image (BC.LftConstraint.substLifetimes σ.applyLft) at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ⟨hnot _ (Γ.liveValid c hc).1, hnot _ (Γ.liveValid c hc).2⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
      have hne' : d.shorter ≠ d.longer := fun he => hne (by
        simp only [BC.LftConstraint.substLifetimes, he])
      obtain ⟨hs, hl'⟩ := hcons d hd hne'
      exact ⟨himg _ hs, himg _ hl'⟩
  · apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
    obtain ⟨γ, hγ, rfl⟩ := hmemH hx₁
    have hγH : γ ∈ γss.flatten.toFinset := List.mem_toFinset.mpr hγ
    rcases Finset.mem_union.mp hx₂ with h | h
    · have h' := hcase hwn hγ (by simpa only [List.getElem_map] using h)
      exact Finset.notMem_empty γ
        (hHlif ▸ Finset.mem_inter.mpr ⟨hγH, Finset.mem_union_left _ h'⟩)
    · have h' := hcase hwp hγ h
      exact Finset.notMem_empty γ
        (hHlif ▸ Finset.mem_inter.mpr ⟨hγH, Finset.mem_union_right _ h'⟩)
  · intro hne
    have hne₀ : γss.flatten.toFinset ≠ ∅ := fun he => hne (by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨γ, hγ, -⟩ := hmemH hx
      exact Finset.notMem_empty γ (he ▸ List.mem_toFinset.mpr hγ))
    have hgroup₀ : BC.NoOutliveFrozen Ξ ∅ := by
      intro α hα
      rw [lftCtx_killSet_empty]
      exact Ξ.frozenLive hα
    intro x τ hq
    obtain ⟨r, hr', hre⟩ := List.mem_map.mp hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hre
    have heu := (hend' hne₀ u.1 u.2 hu).substSymbolicIdsRec hD (hwΩ u hu).toL (hwΩ u hu).1 θ
    have he' := callee_endable_subst hD hσlft hσty hfallback hfresh hsig hgroup₀ hw hl
      heargs hf ((hwΩ u hu).substSymbolicIds θ).toWF.toLayout
      (by rw [lftCtx_killSet_empty]; exact heu)
    rw [Finset.image_empty, lftCtx_killSet_empty] at he'
    exact he'
  · have hs := subtype_subst hD f_d.typeVars.toFinset hmk
      (type_variable_forget_support f_d) (type_variable_names_support f_d) hvarsK
      (callee_type_variable_wellFormed hσty hw) htypes (hwn.substSymbolicIds θ).toWF.toLayout
      (hsub.substSymbolicIds_of_compatRec hD (compat_substSymbolicIds_cond θ) hwn.toL hwn.closed
        hwp.closed)
    simp only [Finset.image_empty] at hs
    simp only [List.getElem_map]
    exact hs
  · have hfo := forgettable_subst hD f_d.typeVars.toFinset hmE
      (type_variable_forget_support f_d) (type_variable_names_support f_d) hvarsE
      (callee_type_variable_wellFormed hσty hw) htypes (hwc.substSymbolicIds θ).toWF.toLayout
      (hforg.substSymbolicIds_of_compatRec hD (compat_substSymbolicIds_cond θ) hwc.toL hwc.closed)
    simp only [Finset.image_empty] at hfo
    exact hfo
  · refine hr.allValidLifetimes ?_
    intro x τ hq
    obtain ⟨r, hr', hre⟩ := List.mem_map.mp hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hre
    exact callee_allValid_subst hσty hfallback hcl hl
      ((allValidLifetimes_substSymbolicIds θ _ _).mpr (hvalid u.1 u.2 hu))

/-- An off-signature lifetime is absent from the lifetimes of a substituted type whenever it
    avoids the source type's lifetimes and every substituted type argument's lifetimes. -/
theorem not_mem_subst_lifetimes {σ : BC.RenSubst} {x : Lifetime}
    (hσty : ∀ a, x ∉ (σ.applyTy a).lifetimes) :
    ∀ {τ : BC.Ty}, (∀ β ∈ τ.lifetimes, σ.applyLft β ≠ x) → x ∉ (τ.subst σ).lifetimes := by
  have hopt : ∀ (σ : BC.RenSubst) (a : Option BC.LftVar),
      (∀ β ∈ BC.LftVar.freeLifetimes a, σ.applyLft β ≠ x) →
      x ∉ BC.LftVar.freeLifetimes (BC.LftVar.subst σ a) := by
    intro σ a ha hmem
    cases a with
    | none => simp [BC.LftVar.subst, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hmem
    | some v =>
        cases v with
        | bound _ => simp [BC.LftVar.subst, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hmem
        | free β =>
            simp [BC.LftVar.subst, BC.RenSubst.toSubst, BC.Subst.ofRenaming,
              BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hmem
            exact ha β (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
              (by simpa only [BC.RenSubst.applyLft] using hmem.symm)
  have hshift : ∀ (σ : BC.RenSubst), (∀ a, x ∉ (σ.applyTy a).lifetimes) →
      ∀ a, x ∉ (σ.shift.applyTy a).lifetimes := by
    intro σ h a hm
    simp only [BC.RenSubst.shift, BC.RenSubst.applyTy] at hm
    rw [BC.Ty.lifetimes_shiftLft] at hm
    exact h a hm
  intro τ
  induction τ using BC.Ty.induct generalizing σ with
  | lit => intro _; simp [BC.Ty.subst, BC.Ty.lifetimes]
  | symbolic => intro _; simp [BC.Ty.subst, BC.Ty.lifetimes]
  | bot => intro _; simp [BC.Ty.subst, BC.Ty.lifetimes]
  | var a =>
      intro _
      simpa only [BC.Ty.subst, BC.RenSubst.toSubst, BC.Subst.ofRenaming, BC.RenSubst.applyTy]
        using hσty a
  | mutBorrow α p c ihp ihc =>
      intro h hm
      simp only [BC.Ty.subst, BC.Ty.lifetimes, Finset.mem_union] at hm
      rcases hm with (h1 | h2) | h3
      · exact hopt σ α (fun β hβ => h β (by simp [BC.Ty.lifetimes, hβ])) h1
      · exact ihp hσty (fun β hβ => h β (by simp [BC.Ty.lifetimes, hβ])) h2
      · exact ihc hσty (fun β hβ => h β (by simp [BC.Ty.lifetimes, hβ])) h3
  | shrBorrow α v ih | mutLoan α v ih | shrLoan α v ih =>
      intro h hm
      simp only [BC.Ty.subst, BC.Ty.lifetimes, Finset.mem_union] at hm
      rcases hm with h1 | h2
      · exact hopt σ α (fun β hβ => h β (by simp [BC.Ty.lifetimes, hβ])) h1
      · exact ih hσty (fun β hβ => h β (by simp [BC.Ty.lifetimes, hβ])) h2
  | resBorrow α p β f ihp ihf =>
      intro h hm
      simp only [BC.Ty.subst, BC.Ty.lifetimes, Finset.mem_union] at hm
      rcases hm with ((h1 | h2) | h3) | h4
      · exact hopt σ α (fun γ hγ => h γ (by simp [BC.Ty.lifetimes, hγ])) h1
      · exact ihp hσty (fun γ hγ => h γ (by simp [BC.Ty.lifetimes, hγ])) h2
      · exact hopt σ β (fun γ hγ => h γ (by simp [BC.Ty.lifetimes, hγ])) h3
      · exact ihf hσty (fun γ hγ => h γ (by simp [BC.Ty.lifetimes, hγ])) h4
  | resLoan α p c β f ihp ihc ihf =>
      intro h hm
      simp only [BC.Ty.subst, BC.Ty.lifetimes, Finset.mem_union] at hm
      rcases hm with (((h1 | h2) | h3) | h4) | h5
      · exact hopt σ α (fun γ hγ => h γ (by simp [BC.Ty.lifetimes, hγ])) h1
      · exact ihp hσty (fun γ hγ => h γ (by simp [BC.Ty.lifetimes, hγ])) h2
      · exact ihc hσty (fun γ hγ => h γ (by simp [BC.Ty.lifetimes, hγ])) h3
      · exact hopt σ β (fun γ hγ => h γ (by simp [BC.Ty.lifetimes, hγ])) h4
      · exact ihf hσty (fun γ hγ => h γ (by simp [BC.Ty.lifetimes, hγ])) h5
  | box v ih =>
      intro h hm
      exact ih hσty (fun β hβ => h β (by simpa [BC.Ty.lifetimes] using hβ))
        (by simpa [BC.Ty.subst, BC.Ty.lifetimes] using hm)
  | ifThenElse s a b iha ihb =>
      intro h hm
      simp only [BC.Ty.subst, BC.Ty.lifetimes, Finset.mem_union] at hm
      rcases hm with h1 | h2
      · exact iha hσty (fun β hβ => h β (by simp [BC.Ty.lifetimes, hβ])) h1
      · exact ihb hσty (fun β hβ => h β (by simp [BC.Ty.lifetimes, hβ])) h2
  | tuple vs ih =>
      intro h hm
      simp only [BC.Ty.subst, BC.Ty.lifetimes] at hm
      obtain hm | ⟨v, hv, hxv⟩ := (mem_foldl_union BC.Ty.lifetimes _ ∅ x).mp hm
      · exact Finset.notMem_empty x hm
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact ih w hw hσty (fun β hβ => h β (by
          simp only [BC.Ty.lifetimes]
          exact (mem_foldl_union BC.Ty.lifetimes vs ∅ β).mpr (.inr ⟨w, hw, hβ⟩))) hxv
  | adt T αs vs ih =>
      intro h hm
      simp only [BC.Ty.subst, BC.Ty.lifetimes, Finset.mem_union] at hm
      rcases hm with h1 | h2
      · rw [List.mem_toFinset, List.mem_flatMap] at h1
        obtain ⟨a, ha, hxa⟩ := h1
        obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
        exact hopt σ a₀ (fun β hβ => h β (by
          simp only [BC.Ty.lifetimes, Finset.mem_union]
          exact .inl (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a₀, ha₀, List.mem_toFinset.mp hβ⟩))))
          (List.mem_toFinset.mpr hxa)
      · obtain h2 | ⟨v, hv, hxv⟩ := (mem_foldl_union BC.Ty.lifetimes _ ∅ x).mp h2
        · exact Finset.notMem_empty x h2
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
          exact ih w hw hσty (fun β hβ => h β (by
            simp only [BC.Ty.lifetimes, Finset.mem_union]
            exact .inr ((mem_foldl_union BC.Ty.lifetimes vs ∅ β).mpr (.inr ⟨w, hw, hβ⟩)))) hxv
  | cons T n ts vs _ ihv =>
      intro h hm
      simp only [BC.Ty.subst, BC.Ty.lifetimes] at hm
      obtain hm | ⟨v, hv, hxv⟩ := (mem_foldl_union BC.Ty.lifetimes _ ∅ x).mp hm
      · exact Finset.notMem_empty x hm
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact ihv w hw hσty (fun β hβ => h β (by
          simp only [BC.Ty.lifetimes]
          exact (mem_foldl_union BC.Ty.lifetimes vs ∅ β).mpr (.inr ⟨w, hw, hβ⟩))) hxv
  | variants T ts V _ ihV =>
      intro h hm
      rw [BC.Ty.subst_variants, BC.Ty.lifetimes_variants] at hm
      obtain ⟨υs', hυs', hx'⟩ := BC.Variants.mem_unionMap.mp hm
      obtain ⟨υs, hυs, rfl⟩ := BC.Variants.some_mem_map_optMap.mp hυs'
      obtain hx' | ⟨v, hv, hxv⟩ := (mem_foldl_union BC.Ty.lifetimes _ ∅ x).mp hx'
      · exact Finset.notMem_empty x hx'
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        exact ihV υs hυs w hw hσty (fun β hβ => h β (by
          rw [BC.Ty.lifetimes_variants]
          exact BC.Variants.mem_unionMap.mpr ⟨υs, hυs,
            (mem_foldl_union BC.Ty.lifetimes υs ∅ β).mpr (.inr ⟨w, hw, hβ⟩)⟩)) hxv
  | fnPtr n C τs τ ihs ih =>
      intro h hm
      simp only [BC.Ty.subst, BC.Ty.lifetimes, Finset.mem_union] at hm
      rcases hm with (h1 | h2) | h3
      · obtain ⟨c, hc, hxc⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp h1
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rcases hxc with hcs | hcl
        · exact hopt σ.shift c₀.shorter (fun β hβ => h β (by
            simp only [BC.Ty.lifetimes, Finset.mem_union]
            exact .inl (.inl (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, .inl hβ⟩)))) hcs
        · exact hopt σ.shift c₀.longer (fun β hβ => h β (by
            simp only [BC.Ty.lifetimes, Finset.mem_union]
            exact .inl (.inl (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, .inr hβ⟩)))) hcl
      · obtain h2 | ⟨v, hv, hxv⟩ := (mem_foldl_union BC.Ty.lifetimes _ ∅ x).mp h2
        · exact Finset.notMem_empty x h2
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
          exact ihs w hw (hshift σ hσty) (fun β hβ => h β (by
            simp only [BC.Ty.lifetimes, Finset.mem_union]
            exact .inl (.inr ((mem_foldl_union BC.Ty.lifetimes τs ∅ β).mpr (.inr ⟨w, hw, hβ⟩))))) hxv
      · exact ih (hshift σ hσty) (fun β hβ => h β (by simp [BC.Ty.lifetimes, hβ])) h3

/-- Removing an off-signature unfrozen lifetime commutes with `liftContext`. -/
theorem liftContext_remove {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.RenSubst}
    {αs : List Lifetime} {τs : List BC.Ty} {saved : Env} {α : Lifetime}
    (hσlft : ∀ (i : Nat) γ, f_d.lifetimes[i]? = some γ → αs[i]? = some (σ.applyLft γ))
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved)
    (hsig : ∀ γ ∈ f_d.lifetimes, γ ∈ Ξ.frozen)
    (hfr : α ∉ Ξ.frozen) :
    liftContext Γ (Ξ.remove α) σ.applyLft =
      (liftContext Γ Ξ σ.applyLft).remove (σ.applyLft α) := by
  have ha : α ∉ f_d.lifetimes := fun hm => hfr (hsig α hm)
  have huniq : ∀ γ, σ.applyLft γ = σ.applyLft α → γ = α :=
    fun γ he => off_signature_subst_unique hσlft hfresh ha he
  have hnotΓ : σ.applyLft α ∉ Γ.live := (hfresh.2 α ha).1
  apply BC.LftCtx.ext
  · ext x
    simp only [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.remove, Finset.mem_union,
      Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro (hx | ⟨γ, ⟨hγα, hγ⟩, rfl⟩)
      · exact ⟨fun he => hnotΓ (he ▸ hx), .inl hx⟩
      · exact ⟨fun he => hγα (huniq γ he), .inr ⟨γ, hγ, rfl⟩⟩
    · rintro ⟨hne, hx | ⟨γ, hγ, rfl⟩⟩
      · exact .inl hx
      · exact .inr ⟨γ, ⟨fun he => hne (congrArg _ he), hγ⟩, rfl⟩
  · ext x
    simp only [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.remove, Finset.mem_union,
      Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro (hx | ⟨γ, ⟨hγα, hγ⟩, rfl⟩)
      · exact ⟨fun he => hnotΓ (he ▸ hx), .inl hx⟩
      · exact ⟨fun he => hγα (huniq γ he), .inr ⟨γ, hγ, rfl⟩⟩
    · rintro ⟨hne, hx | ⟨γ, hγ, rfl⟩⟩
      · exact .inl hx
      · exact .inr ⟨γ, ⟨fun he => hne (congrArg _ he), hγ⟩, rfl⟩
  · ext c
    simp only [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.remove, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (hc | ⟨d, ⟨hd, hds, hdl⟩, rfl⟩)
      · exact ⟨.inl hc, fun he => hnotΓ (he ▸ (Γ.liveValid c hc).1),
          fun he => hnotΓ (he ▸ (Γ.liveValid c hc).2)⟩
      · exact ⟨.inr ⟨d, hd, rfl⟩, fun he => hds (huniq d.shorter he),
          fun he => hdl (huniq d.longer he)⟩
    · rintro ⟨hc | ⟨d, hd, rfl⟩, hcs, hcl⟩
      · exact .inl hc
      · exact .inr ⟨d, ⟨hd, fun he => hcs (congrArg _ he), fun he => hcl (congrArg _ he)⟩, rfl⟩

/-- Lifting the conservative-removal condition of `BC.DirectReorg.eliminateLifetime` through
    `liftContext`, even when actual signature lifetimes in `αs` contain duplicates. -/
theorem liftContext_remove_hcons {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.RenSubst}
    {αs : List Lifetime} {τs : List BC.Ty} {saved : Env} {α : Lifetime}
    (hσlft : ∀ (i : Nat) γ, f_d.lifetimes[i]? = some γ → αs[i]? = some (σ.applyLft γ))
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved)
    (hsig : ∀ γ ∈ f_d.lifetimes, γ ∈ Ξ.frozen)
    (hfr : α ∉ Ξ.frozen)
    (hcons : ∀ β γ : Lifetime, β ≠ α → γ ≠ α →
      BC.LftLe Ξ (some β) (some γ) → BC.LftLe (Ξ.remove α) (some β) (some γ)) :
    ∀ β γ : Lifetime, β ≠ σ.applyLft α → γ ≠ σ.applyLft α →
      BC.LftLe (liftContext Γ Ξ σ.applyLft) (some β) (some γ) →
      BC.LftLe ((liftContext Γ Ξ σ.applyLft).remove (σ.applyLft α)) (some β) (some γ) := by
  have ha : α ∉ f_d.lifetimes := fun hm => hfr (hsig α hm)
  have huniq : ∀ γ, σ.applyLft γ = σ.applyLft α → γ = α :=
    fun γ he => off_signature_subst_unique hσlft hfresh ha he
  have hnotΓ : σ.applyLft α ∉ Γ.live := (hfresh.2 α ha).1
  let K := liftContext Γ Ξ σ.applyLft
  let K' := K.remove (σ.applyLft α)
  have hK'eq : K' = liftContext Γ (Ξ.remove α) σ.applyLft :=
    (liftContext_remove hσlft hfresh hsig hfr).symm
  have hsig' : ∀ γ ∈ f_d.lifetimes, BC.LftLive (Ξ.remove α) γ := fun γ hγ =>
    BC.LftCtx.mem_remove_live.mpr ⟨fun he => hfr (he ▸ hsig γ hγ), Ξ.frozenLive (hsig γ hγ)⟩
  have hm' : FrozenForget.LftMorphism (Option.map σ.applyLft) (Ξ.remove α) K' :=
    hK'eq ▸ liftContext_source_morphism hσlft hfresh hsig'
  have key : ∀ {a b : Option Lifetime}, BC.LftLe K a b →
      ∀ x y : Lifetime, a = some x → b = some y → x ∈ K.live →
        (x ≠ σ.applyLft α → y ≠ σ.applyLft α → BC.LftLe K' (some x) (some y)) ∧
        (x ≠ σ.applyLft α → y = σ.applyLft α →
          ∃ u ∈ Ξ.live, u ≠ α ∧ BC.LftLe K' (some x) (some (σ.applyLft u)) ∧
            BC.LftLe Ξ (some u) (some α)) ∧
        (x = σ.applyLft α → y ≠ σ.applyLft α →
          ∃ v ∈ Ξ.live, v ≠ α ∧ BC.LftLe Ξ (some α) (some v) ∧
            BC.LftLe K' (some (σ.applyLft v)) (some y)) := by
    intro a b hle
    induction hle with
    | refl he =>
        intro x y hx hy _
        rw [hx, hy] at he
        cases he
        exact ⟨fun _ _ => .refl, fun hne heq => absurd heq hne, fun heq hne => absurd heq hne⟩
    | @assum a₀ b₀ hc =>
        intro x y hx hy _
        cases hx; cases hy
        refine ⟨fun hxne hyne => .assum (BC.LftCtx.mem_remove_constraints.mpr ⟨hc, hxne, hyne⟩),
          fun hxne hyeq => ?_, fun hxeq hyne => ?_⟩
        · rcases Finset.mem_union.mp hc with hcΓ | hcΞ
          · exact absurd (hyeq ▸ (Γ.liveValid _ hcΓ).2) hnotΓ
          · obtain ⟨d, hd, hde⟩ := Finset.mem_image.mp hcΞ
            rcases d with ⟨d₁, d₂⟩
            simp only [BC.LftConstraint.substLifetimes, BC.LftConstraint.mk.injEq] at hde
            have hd₂ : d₂ = α := huniq d₂ (hde.2.trans hyeq)
            subst hd₂
            refine ⟨d₁, (Ξ.liveValid _ hd).1, fun he => hxne (hde.1.symm.trans (congrArg _ he)),
              by rw [hde.1]; exact .refl, .assum hd⟩
        · rcases Finset.mem_union.mp hc with hcΓ | hcΞ
          · exact absurd (hxeq ▸ (Γ.liveValid _ hcΓ).1) hnotΓ
          · obtain ⟨d, hd, hde⟩ := Finset.mem_image.mp hcΞ
            rcases d with ⟨d₁, d₂⟩
            simp only [BC.LftConstraint.substLifetimes, BC.LftConstraint.mk.injEq] at hde
            have hd₁ : d₁ = α := huniq d₁ (hde.1.trans hxeq)
            subst hd₁
            refine ⟨d₂, (Ξ.liveValid _ hd).2, fun he => hyne (hde.2.symm.trans (congrArg _ he)),
              .assum hd, by rw [hde.2]; exact .refl⟩
    | trans h₁ _ ih₁ ih₂ =>
        intro x y hx hy hxl
        obtain ⟨z, hz, hzl⟩ := h₁.live_right x hx hxl
        obtain ⟨h1_nn, h1_na, h1_an⟩ := ih₁ x z hx hz hxl
        obtain ⟨h2_nn, h2_na, h2_an⟩ := ih₂ z y hz hy hzl
        by_cases hzα : z = σ.applyLft α
        · refine ⟨fun hxne hyne => ?_, fun hxne _ => h1_na hxne hzα,
            fun _ hyne => h2_an hzα hyne⟩
          obtain ⟨u, _, hune, hxu, huα⟩ := h1_na hxne hzα
          obtain ⟨v, _, hvne, hαv, hvy⟩ := h2_an hzα hyne
          have huv_rem : BC.LftLe (Ξ.remove α) (some u) (some v) :=
            hcons u v hune hvne (.trans huα hαv)
          exact .trans hxu (.trans (hm'.le huv_rem) hvy)
        · refine ⟨fun hxne hyne => .trans (h1_nn hxne hzα) (h2_nn hzα hyne),
            fun hxne hyeq => ?_, fun hxeq hyne => ?_⟩
          · obtain ⟨u, hu, hune, hzu, huα⟩ := h2_na hzα hyeq
            exact ⟨u, hu, hune, .trans (h1_nn hxne hzα) hzu, huα⟩
          · obtain ⟨v, hv, hvne, hαv, hzv⟩ := h1_an hxeq hzα
            exact ⟨v, hv, hvne, hαv, .trans hzv (h2_nn hzα hyne)⟩
    | deadLe hd =>
        intro x _ hx _ hxl
        subst hx
        exact absurd hxl (BC.LftDead.not_live hd)
  intro β γ hβ hγ hle
  by_cases hβl : β ∈ K.live
  · exact (key hle β γ rfl rfl hβl).1 hβ hγ
  · exact .deadLe (.dead rfl fun hm => hβl (BC.LftCtx.mem_remove_live.mp hm).2)

/-- Range avoidance supplies the FreshSymbolic premise which raw callee
    substitution lacks. The CALL auxiliary operates after checking renaming;
    lifetime-only SubstFresh is not a symbol-freshness premise. -/
theorem callee_directReorg
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved : Env} {Ω Ω' : BC.Env} {θ : SymbolicId → SymbolicId}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hθ : Function.Injective θ)
    (havoid : ∀ s a, θ s ∉ (σ.applyTy a).symbolicIds)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (h : BC.DirectReorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ Ω_r, BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ω.substSymbolicIds θ))
      (liftContext Γ Ξ' σ.applyLft) Ω_r ∧
      BC.Env.LayoutEquivalent D Ω_r (substEnv σ (Ω'.substSymbolicIds θ)) := by
  have hexact (h' : BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft)
      (substEnv σ (Ω.substSymbolicIds θ)) (liftContext Γ Ξ' σ.applyLft)
      (substEnv σ (Ω'.substSymbolicIds θ))) :
      ∃ Ω_r, BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ω.substSymbolicIds θ))
        (liftContext Γ Ξ' σ.applyLft) Ω_r ∧
        BC.Env.LayoutEquivalent D Ω_r (substEnv σ (Ω'.substSymbolicIds θ)) :=
    ⟨_, h', .refl _⟩
  have hm := liftContext_source_morphism hσlft hfresh
    (fun α ha => Ξ.frozenLive (hsig α ha))
  have hwθ : ∀ p ∈ (Ω.substSymbolicIds θ).bindings, p.2.WellFormedV D f_d.tyVarCtx := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hwΩ q hq).substSymbolicIds θ
  have htypes : ∀ a ∈ f_d.tyVarCtx.names, (σ.applyTy a).WellFormed D Δ := by
    intro a ha
    change a ∈ f_d.typeVars at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
  have hcl : ∀ a, (σ.ty a).ClosedIn [] := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))).closed
    · have : σ.ty a = .var a := hfallback a ha
      rw [this]
      trivial
  have hZ : ∀ a, (σ.ty a).fullLifetimes ⊆ BC.Tys.fullLifetimes τs := by
    intro a x hx
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_,
        List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)), hx⟩)
    · have : σ.ty a = .var a := hfallback a ha
      rw [this] at hx
      simp [BC.Ty.fullLifetimes] at hx
  have hfrz := directReorg_frozen_eq h
  cases h with
  | @forgetMutBorrow p π β τ_p τ_c n Pis γss κs υs υs' H ha hlenPi hlenγ hlenτ hlenυ hlenυ'
      hτ0 hH hsteps hnd hHlive hHfr hβ hcons hHlif hend' hsub hforg hwrite hΓ hvalid =>
      subst Ξ'
      obtain ⟨Ω_r, h', hr⟩ := callee_forgetStep hD hσlft hσty hfallback hfresh hsig hw hl heargs
        hf hwΩ ha hlenPi hlenγ hlenτ hlenυ hlenυ' hτ0 hH hsteps hnd hHlive hHfr hβ hcons hHlif
        hend' hsub hforg hwrite hvalid
      exact ⟨Ω_r, h'.toDirectReorg, hr⟩
  | @fold p π τ τ' γs ha hfold hlive hfr hcon hend' hwrite hΓ hvalid =>
      subst Ξ'
      exact hexact (callee_foldStep hD hσlft hσty hfallback hfresh hsig hw hl heargs hf hwΩ ha hfold
        hlive hfr hcon hend' hwrite hvalid).toDirectReorg
  | @unfold p π T αs τs T_d γs ha hd hone hfreshγ hΓ hwrite =>
      subst Ξ'
      have hn : 0 < T_d.constructors.length := by omega
      have hwa := envAccess_wellFormed hwΩ ha
      have hwaθ := hwa.substSymbolicIds θ
      simp only [BC.Ty.substSymbolicIds] at hwaθ
      have hLθ := unfold_cons_rename_layout (γs := γs.map some) θ hD hd hn hwa.toL hwa.closed
      have hwL := unfold_wellFormed (γs := γs.map some) hD hd hn hwaθ
      have hwR := (unfold_wellFormed (γs := γs.map some) hD hd hn hwa).substSymbolicIds θ
      have hLσ := hLθ.subst hD σ (fun x _ => hcl x) hwL hwR
      have hlen : T_d.typeVars.length ≤ (τs.map (BC.Ty.substSymbolicIds θ)).length := by
        obtain ⟨⟨T_d', hd', -, hlenTV⟩, -⟩ := BC.Ty.WellFormedV.adt_iff.mp hwaθ
        obtain rfl := hd.unique hd'
        exact le_of_eq hlenTV
      have heq : (BC.Ty.cons T 0 (τs.map (BC.Ty.substSymbolicIds θ))
            (T_d.fieldTypesExists 0 αs (τs.map (BC.Ty.substSymbolicIds θ)) (γs.map some))).subst σ =
          .cons T 0 ((τs.map (BC.Ty.substSymbolicIds θ)).map (BC.Ty.subst σ))
            (T_d.fieldTypesExists 0 (αs.map (Option.map σ.lft))
              ((τs.map (BC.Ty.substSymbolicIds θ)).map (BC.Ty.subst σ))
              ((γs.map σ.applyLft).map some)) := by
        simp only [BC.Ty.subst]
        rw [fieldTypes_subst_exists hD hd hlen, List.map_map, List.map_map, List.map_map]
        simp only [Function.comp_def, Option.map_some, BC.RenSubst.applyLft]
      rw [heq] at hLσ
      have ha' := envAccess_subst_lift hm (ha.substSymbolicIds θ)
      simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, substCapa, map_ofOpt_subst] at ha'
      obtain ⟨Ω_r, hwrite', hr⟩ := (BC.Env.LayoutEquivalent.refl _).write hLσ
        (envWrite_subst (σ := σ) (hwrite.substSymbolicIds θ))
      have hsigLive : ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ α := fun α ha => Ξ.frozenLive (hsig α ha)
      have hnotsig : ∀ γ ∈ γs, γ ∉ f_d.lifetimes := by
        intro γ hγ hs
        have hm : γ ∈ γs.toFinset ∩ Ξ.lifetimes := Finset.mem_inter.mpr
          ⟨List.mem_toFinset.mpr hγ, (BC.LftCtx.mem_lifetimes_iff_live Ξ).mpr (hsigLive γ hs)⟩
        rw [hfreshγ.2.2] at hm
        exact Finset.notMem_empty γ hm
      have hfresh' : BC.Fresh (T_d.ctorExists 0).length (γs.map σ.applyLft)
          (liftContext Γ Ξ σ.applyLft).lifetimes := by
        refine ⟨by rw [List.length_map, hfreshγ.1], ?_, ?_⟩
        · exact hfreshγ.2.1.map_on
            (fun x hx y hy he => hfresh.1 x y (hnotsig x hx) (hnotsig y hy) he)
        · apply Finset.eq_empty_of_forall_notMem
          intro x hx
          obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
          obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx₁)
          have hl := (liftContext_source_live_iff hσlft hfresh hsigLive γ).mp
            ((BC.LftCtx.mem_lifetimes_iff_live _).mp hx₂)
          have hm : γ ∈ γs.toFinset ∩ Ξ.lifetimes := Finset.mem_inter.mpr
            ⟨List.mem_toFinset.mpr hγ, (BC.LftCtx.mem_lifetimes_iff_live Ξ).mpr hl⟩
          rw [hfreshγ.2.2] at hm
          exact Finset.notMem_empty γ hm
      exact ⟨Ω_r, .unfold ha' hd hone hfresh' (liftContext_extend_nil Γ Ξ σ.applyLft γs)
        hwrite', hr⟩
  | @freshSymbolic s p π l hnew ha hwrite hΓ =>
      subst Ξ'
      apply hexact
      have hnewθ : θ s ∉ (Ω.substSymbolicIds θ).symbolicIds := by
        rw [BC.Env.symbolicIds_substSymbolicIds]
        intro hs
        obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
        exact hnew (hθ he ▸ ht)
      refine .freshSymbolic (p := p) (π := π) (τ_lit := l)
        (env_subst_avoids (havoid s) hnewθ) ?_ ?_ rfl
      · simpa only [BC.Ty.substSymbolicIds, BC.Ty.subst, substCapa] using
          envAccess_subst_lift hm (ha.substSymbolicIds θ)
      · simpa only [BC.Ty.substSymbolicIds, BC.Ty.subst] using
          envWrite_subst (σ := σ) (hwrite.substSymbolicIds θ)
  | @addIfThenElseTrue s p p' π π' τ τ' hg ha hc hl' hw' hwrite hΓ =>
      subst Ξ'
      apply hexact
      have hcθ := hc.substSymbolicIdsRec (envAccess_wellFormed hwΩ ha).toL hw'.toL
        (envAccess_wellFormed hwΩ ha).1.toLCv (BC.Ty.ClosedIn.toLCv hw'.closed) θ
      have hw'θ := hw'.substSymbolicIds θ
      have hl'θ := (allValidLifetimes_substSymbolicIds θ _ _).mpr hl'
      refine .addIfThenElseTrue (s := θ s) (p := p) (π := π)
        ?_ (envAccess_subst_lift hm (ha.substSymbolicIds θ))
        (compat_subst_of_closed hD hcl hw'θ.arityOk hcθ.symm).symm
        (callee_allValid_subst hσty hfallback hcl hl hl'θ)
        (value_subst_wellFormed hD σ htypes hw'θ) ?_ rfl
      · simpa only [BC.Ty.substSymbolicIds, BC.Ty.subst, substCapa] using
          envAccess_subst_lift hm (hg.substSymbolicIds θ)
      · simpa only [BC.Ty.substSymbolicIds, BC.Ty.subst] using
          envWrite_subst (σ := σ) (hwrite.substSymbolicIds θ)
  | @addIfThenElseFalse s p p' π π' τ τ' hg ha hc hl' hw' hwrite hΓ =>
      subst Ξ'
      apply hexact
      have hcθ := hc.substSymbolicIdsRec (envAccess_wellFormed hwΩ ha).toL hw'.toL
        (envAccess_wellFormed hwΩ ha).1.toLCv (BC.Ty.ClosedIn.toLCv hw'.closed) θ
      have hw'θ := hw'.substSymbolicIds θ
      have hl'θ := (allValidLifetimes_substSymbolicIds θ _ _).mpr hl'
      refine .addIfThenElseFalse (s := θ s) (p := p) (π := π)
        ?_ (envAccess_subst_lift hm (ha.substSymbolicIds θ))
        (compat_subst_of_closed hD hcl hw'θ.arityOk hcθ.symm).symm
        (callee_allValid_subst hσty hfallback hcl hl hl'θ)
        (value_subst_wellFormed hD σ htypes hw'θ) ?_ rfl
      · simpa only [BC.Ty.substSymbolicIds, BC.Ty.subst, substCapa] using
          envAccess_subst_lift hm (hg.substSymbolicIds θ)
      · simpa only [BC.Ty.substSymbolicIds, BC.Ty.subst] using
          envWrite_subst (σ := σ) (hwrite.substSymbolicIds θ)
  | subtype hΓ hs hv =>
      subst Ξ'
      apply hexact
      exact callee_reorg_subtype hD hσlft hσty hfallback hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hw hl hf hcl hwθ
        (envSubtype_renameSymbolicIds θ hD hwΩ hs)
        (env_allValid_substSymbolicIds θ hv)
  | equiv hle hge hΩ =>
      subst Ω'
      apply hexact
      exact callee_reorg_equiv hσlft hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hle hge
  | freshLifetime hn hΓ hΩ =>
      subst Ξ'; subst Ω'
      apply hexact
      exact callee_reorg_fresh hσlft hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hn
  | addConstraint ha hb hΓ hΩ =>
      subst Ξ'; subst Ω'
      apply hexact
      exact callee_reorg_addConstraint ha hb
  | collapseLifetimes hm he hn hf hΓ hΩ =>
      subst Ξ'; subst Ω'
      apply hexact
      rw [env_substSymbolicIds_substLifetimes]
      exact callee_reorg_collapseLifetimes hσlft hσty hfallback hfresh hfull hsig hm he hn hf
  | @eliminateLifetime α hfr hα hΓ hcons hΩ =>
      subst Ξ'; subst Ω'
      have ha : α ∉ f_d.lifetimes := fun hm => hfr (hsig α hm)
      have hnot_frz : σ.applyLft α ∉ (liftContext Γ Ξ σ.applyLft).frozen := by
        intro hm
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact (hfresh.2 α ha).1 h1
        · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.mp h2
          exact hfr ((off_signature_subst_unique hσlft hfresh ha he) ▸ hγ)
      have hnot_env : σ.applyLft α ∉ (substEnv σ (Ω.substSymbolicIds θ)).lifetimes := by
        intro hm
        obtain ⟨⟨x, τ⟩, hmem, hατ⟩ := BC.Env.mem_lifetimes_iff.mp hm
        obtain ⟨⟨x₀, τ₀⟩, hmem₀, heq⟩ := List.mem_map.mp hmem
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hσty_av : ∀ a, σ.applyLft α ∉ (σ.applyTy a).lifetimes := by
          intro a hmem_a
          have hmem_full : σ.applyLft α ∈ (σ.applyTy a).fullLifetimes :=
            BC.Ty.lifetimes_subset_fullLifetimes _ hmem_a
          obtain ⟨τ', hτ', hmem'⟩ := ((mem_foldl_union _ _ _ _).mp (hZ a hmem_full)).resolve_left
            (Finset.notMem_empty _)
          exact (hfull α ha).1 τ' hτ' hmem'
        refine not_mem_subst_lifetimes hσty_av (fun β hβ he => ?_) hατ
        have hβα : β = α := off_signature_subst_unique hσlft hfresh ha he
        subst hβα
        have hmem_θ : β ∈ (Ω.substSymbolicIds θ).lifetimes :=
          BC.Env.mem_lifetimes_iff.mpr ⟨(x₀, τ₀), hmem₀, hβ⟩
        rw [BC.Env.lifetimes_substSymbolicIds] at hmem_θ
        exact hα hmem_θ
      apply hexact
      have hrem := liftContext_remove hσlft hfresh hsig hfr
      exact .eliminateLifetime hnot_frz hnot_env hrem
        (fun β γ hβ hγ hle => hrem ▸ liftContext_remove_hcons hσlft hfresh hsig hfr hcons β γ hβ hγ hle)
        rfl
  | substLifetimes hi hf hΓ hΩ =>
      subst Ξ'; subst Ω'
      apply hexact
      rw [env_substSymbolicIds_substLifetimes]
      exact callee_reorg_substLifetimes hσlft hσty hfallback hfresh hfull hsig hi hf
  | endLifetimes hg he hfinish hΓ =>
      subst Ξ'
      apply hexact
      exact callee_reorg_end hD hσlft hσty hfallback hfresh hsig hw hl heargs hf
        hcl _ hZ hwθ hg
        (he.substSymbolicIdsRec hD (fun p hp => (hwΩ p hp).toL) (fun p hp => (hwΩ p hp).1) θ)
        (hfinish.substSymbolicIds θ)
/-- Compatibility name for prepared direct checking transport. -/
alias callee_directReorg_checking := callee_directReorg

/-- Transport the prepared source closure, deriving intermediate signature
    and value premises from preservation rather than assuming them. -/
theorem callee_reorg_preserving_source
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved : Env} {Ω Ω' : BC.Env} {θ : SymbolicId → SymbolicId}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hθ : Function.Injective θ)
    (havoid : ∀ s a, θ s ∉ (σ.applyTy a).symbolicIds)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (h : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    (∃ Ω_r, BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ω.substSymbolicIds θ))
      (liftContext Γ Ξ' σ.applyLft) Ω_r ∧
      BC.Env.LayoutEquivalent D Ω_r (substEnv σ (Ω'.substSymbolicIds θ)) ∧
      ∀ p ∈ Ω_r.bindings, p.2.WellFormedV D Δ) ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
  have htypes : ∀ a ∈ f_d.tyVarCtx.names, (σ.applyTy a).WellFormed D Δ := by
    intro a ha
    change a ∈ f_d.typeVars at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
  have himage (E : BC.Env) (hE : ∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx) :
      ∀ p ∈ (substEnv σ (E.substSymbolicIds θ)).bindings, p.2.WellFormedV D Δ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact (value_subst_wellFormed hD σ htypes ((hE r hr).substSymbolicIds θ).toWF).toV
  have key : ∀ {s t : BC.LftCtx × BC.Env},
      Relation.ReflTransGen (fun s t : BC.LftCtx × BC.Env =>
        BC.DirectReorg D f_d.tyVarCtx s.1 s.2 t.1 t.2) s t →
      (∀ α ∈ f_d.lifetimes, α ∈ s.1.frozen) →
      (∀ p ∈ s.2.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      (∃ Ω_r, BC.Reorg D Δ (liftContext Γ s.1 σ.applyLft) (substEnv σ (s.2.substSymbolicIds θ))
        (liftContext Γ t.1 σ.applyLft) Ω_r ∧
        BC.Env.LayoutEquivalent D Ω_r (substEnv σ (t.2.substSymbolicIds θ)) ∧
        ∀ p ∈ Ω_r.bindings, p.2.WellFormedV D Δ) ∧
        (∀ α ∈ f_d.lifetimes, α ∈ t.1.frozen) ∧
        (∀ p ∈ t.2.bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
    intro s t hr
    induction hr with
    | refl => intro hs hw; exact ⟨⟨_, .refl, .refl _, himage _ hw⟩, hs, hw⟩
    | @tail t u hpre hstep ih =>
        intro hs hw₀
        obtain ⟨⟨Ω_r, hr, hrel, hwr⟩, hs', hw'⟩ := ih hs hw₀
        obtain ⟨Ω₁, h₁, hrel₁⟩ := callee_directReorg hD hσlft hσty hfallback hfresh hfull
          hs' hw hl heargs hf hθ havoid hw' hstep
        obtain ⟨Ω₂, h₂, hrel₂, hw₂⟩ := h₁.layoutEquivalent hD (himage _ hw') hwr hrel
        refine ⟨⟨Ω₂, hr.tail h₂, hrel₂.trans hrel₁, hw₂⟩, ?_,
          directReorg_wellFormed_full hD hstep hw'⟩
        intro α ha
        rw [directReorg_frozen_eq hstep]
        exact hs' α ha
  exact key h.toRTG hsig hwΩ

theorem callee_reorg
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved : Env} {Ω Ω' : BC.Env} {θ : SymbolicId → SymbolicId}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hθ : Function.Injective θ)
    (havoid : ∀ s a, θ s ∉ (σ.applyTy a).symbolicIds)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (h : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ Ω_r, BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ω.substSymbolicIds θ))
      (liftContext Γ Ξ' σ.applyLft) Ω_r ∧
      BC.Env.LayoutEquivalent D Ω_r (substEnv σ (Ω'.substSymbolicIds θ)) ∧
      ∀ p ∈ Ω_r.bindings, p.2.WellFormedV D Δ :=
  (callee_reorg_preserving_source hD hσlft hσty hfallback hfresh hfull hsig hw hl heargs hf
    hθ havoid hwΩ h).1

/-- Compatibility name used by prepared statement transport. -/
alias callee_reorg_checking := callee_reorg

/-- Both checking derivations and their prepared endpoint, without a runtime
    map or frame claim. Caller-image avoidance is derived from original support. -/
theorem callee_prepared_reorg
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved : Env} {Ω Ω' : BC.Env}
    {ν : SymbolicId → SymbolicId} {imported protectedSymbols : Finset SymbolicId}
    (hD : D.WellFormed) (hnd : f_d.typeVars.Nodup)
    (hlenτ : f_d.typeVars.length = τs.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ ∅ false τ)
    (hν : Function.Injective ν)
    (himport : sourceCallerSymbolicIds f_d σ saved ⊆ imported)
    (hp : PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν) Ω)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (h : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ ρ : SymbolicId → SymbolicId,
      PreparedCheckingMap (imported.image ν) (Ω.symbolicIds ∪ protectedSymbols.image ν) ρ ∧
      (∃ Ω_r, BC.Reorg D f_d.tyVarCtx Ξ (Ω.substSymbolicIds ρ) Ξ' Ω_r ∧
        BC.Env.LayoutEquivalent D Ω_r (Ω'.substSymbolicIds ρ)) ∧
      (∃ Ω_i, BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft)
        (instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ))
        (liftContext Γ Ξ' σ.applyLft) Ω_i ∧
        BC.Env.LayoutEquivalent D Ω_i (instantiateEnvWithSymbolicIds ν σ (Ω'.substSymbolicIds ρ))) ∧
      Ω.substSymbolicIds ρ = Ω ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx) ∧
      PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν)
        (Ω'.substSymbolicIds ρ) := by
  obtain ⟨ρ, hρ, hr, hfix, hfr, hw', hp'⟩ := reorg_prepare hD hp hwΩ h
  have himages : ∀ a, (σ.applyTy a).symbolicIds ⊆ imported := by
    intro a s hs
    by_cases ha : a ∈ f_d.typeVars
    · apply himport
      apply Finset.mem_union_right
      exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ s).mpr
        (.inr ⟨a, ha, hs⟩)
    · simp only [hfallback a ha, BC.Ty.symbolicIds, Finset.notMem_empty] at hs
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν imported
  have hηimages : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν :=
    fun a => BC.Ty.substSymbolicIds_congr _ (fun s hs => hη s (himages a hs))
  let θ : SymbolicId → SymbolicId := η.symm ∘ ρ
  have hθ : Function.Injective θ := η.symm.injective.comp hρ.1
  have havoid : ∀ s a, θ s ∉ (σ.applyTy a).symbolicIds := by
    intro s a hs
    have hmem := himages a hs
    have he : ν (θ s) = ρ s := by
      rw [← hη _ hmem]
      exact η.apply_symm_apply (ρ s)
    exact hρ.2.2 s (he ▸ Finset.mem_image.mpr ⟨θ s, hmem, rfl⟩)
  obtain ⟨Ω_raw, hraw, hrelraw, -⟩ := callee_reorg_checking hD hσlft hσty hfallback hfresh hfull
    hsig hw hl heargs hf hθ havoid hwΩ h
  have hwraw : ∀ p ∈ (substEnv σ (Ω.substSymbolicIds θ)).bindings,
      p.2.WellFormedV D Δ.toBC := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact callee_wellFormedV_subst hD hnd hlenτ.symm hσty (fun τ hτ => (hw τ hτ).toV)
      ((hwΩ r hr).substSymbolicIds θ)
  obtain ⟨Ω_i, hinst, hreli, -⟩ := (reorg_renameSymbolicIds η.injective hD hwraw hraw).1
  have hconj (E : BC.Env) :
      (substEnv σ (E.substSymbolicIds θ)).substSymbolicIds η =
        instantiateEnvWithSymbolicIds ν σ (E.substSymbolicIds ρ) := by
    rw [← BC.Env.substSymbolicIds_comp]
    exact instantiateEnvWithSymbolicIds_conjugate ν σ η hηimages (E.substSymbolicIds ρ)
  rw [hconj Ω] at hinst
  have hreli' := hreli.trans (env_layoutEquivalent_substSymbols hrelraw η)
  rw [hconj Ω'] at hreli'
  obtain ⟨Ω_r, hr, hrelr, -⟩ := hr
  refine ⟨ρ, hρ, ⟨Ω_r, hr, hrelr⟩, ⟨Ω_i, hinst, hreli'⟩, hfix, ?_, hw', hp'⟩
  intro α ha
  rw [hfr]
  exact hsig α ha

end BorrowCheck.LLBCA.Call
