module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceSyntax
public import Mathlib.Data.Fintype.Sum
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceResult
public import BorrowCheck.LLBCA.Proofs.RenSubst


@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Reconcile two checking namespaces on a finite result without moving the
    caller namespace. Neither injection is assumed surjective. -/
theorem checking_maps_permutation
    {ρ ρ' : SymbolicId → SymbolicId} {F : Finset SymbolicId}
    (hρ : Function.Injective ρ) (hρ' : Function.Injective ρ')
    (ha : ∀ s, ρ s ∉ F) (ha' : ∀ s, ρ' s ∉ F)
    (S : Finset SymbolicId) :
    ∃ η : Equiv.Perm SymbolicId,
      (∀ s ∈ S, η (ρ s) = ρ' s) ∧ ∀ s ∈ F, η s = s := by
  classical
  let A := Sum {s // s ∈ S} {s // s ∈ F}
  let f : A → SymbolicId := Sum.elim (fun s => ρ s) (fun s => s)
  let g : A → SymbolicId := Sum.elim (fun s => ρ' s) (fun s => s)
  have hf : Function.Injective f := by
    intro x y he
    cases x with
    | inl x =>
        cases y with
        | inl y => exact congrArg Sum.inl (Subtype.ext (hρ he))
        | inr y =>
            change ρ x = y at he
            exact (ha x (he.symm ▸ y.property)).elim
    | inr x =>
        cases y with
        | inl y =>
            change (x : SymbolicId) = ρ y at he
            exact (ha y (he ▸ x.property)).elim
        | inr y => exact congrArg Sum.inr (Subtype.ext he)
  have hg : Function.Injective g := by
    intro x y he
    cases x with
    | inl x =>
        cases y with
        | inl y => exact congrArg Sum.inl (Subtype.ext (hρ' he))
        | inr y =>
            change ρ' x = y at he
            exact (ha' x (he.symm ▸ y.property)).elim
    | inr x =>
        cases y with
        | inl y =>
            change (x : SymbolicId) = ρ' y at he
            exact (ha' y (he ▸ x.property)).elim
        | inr y => exact congrArg Sum.inr (Subtype.ext he)
  obtain ⟨η, hη⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨η, fun s hs => hη (.inl ⟨s, hs⟩), fun s hs => hη (.inr ⟨s, hs⟩)⟩

theorem instantiate_source_value_checking_map
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (σ : BC.RenSubst)
    (ν ν' ρ ρ' η : SymbolicId → SymbolicId)
    (himages : ∀ a ∈ Δ.names,
      ((σ.applyTy a).substSymbolicIds ν).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν')
    (v : BC.Ty) (hw : v.WellFormedL D Δ)
    (hm : ∀ s ∈ v.symbolicIds, η (ρ s) = ρ' s) :
    (instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ)).substSymbolicIds η =
      instantiateValueWithSymbolicIds ν' σ (v.substSymbolicIds ρ') := by
  have hshift : ∀ σ : BC.RenSubst, (∀ a ∈ Δ.names,
      ((σ.applyTy a).substSymbolicIds ν).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν') →
      ∀ a ∈ Δ.names, ((σ.shift.applyTy a).substSymbolicIds ν).substSymbolicIds η =
        (σ.shift.applyTy a).substSymbolicIds ν' := by
    intro σ hσ a ha
    have h := congrArg (BC.Ty.shiftLft 0) (hσ a ha)
    have hs : σ.shift.applyTy a = (σ.applyTy a).shiftLft 0 := rfl
    rw [hs, BC.Ty.substSymbolicIds_shiftLft, BC.Ty.substSymbolicIds_shiftLft,
      BC.Ty.substSymbolicIds_shiftLft, h]
  have hTV : ∀ {xs : List BC.Ty} {x : BC.Ty}, x ∈ xs → ∀ a ∈ x.allTypeVars,
      a ∈ xs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ := by
    intro xs x hx a ha
    exact ((forall_foldl_union (fun b => b ∈ xs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅)
      BC.Ty.allTypeVars xs ∅).mp (fun b hb => hb)).2 x hx a ha
  revert σ himages
  have hrec := typeVars_mem_names hw
  revert hm
  revert hrec
  apply BC.Ty.rec
    (motive_1 := fun v => (∀ a ∈ v.allTypeVars, a ∈ Δ.names) →
      (∀ s ∈ v.symbolicIds, η (ρ s) = ρ' s) → ∀ σ : BC.RenSubst, (∀ a ∈ Δ.names,
        ((σ.applyTy a).substSymbolicIds ν).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν') →
      (instantiateValueWithSymbolicIds ν σ (v.substSymbolicIds ρ)).substSymbolicIds η =
        instantiateValueWithSymbolicIds ν' σ (v.substSymbolicIds ρ'))
    (motive_2 := fun vs => (∀ v ∈ vs, ∀ a ∈ v.allTypeVars, a ∈ Δ.names) →
      (∀ v ∈ vs, ∀ s ∈ v.symbolicIds, η (ρ s) = ρ' s) → ∀ σ : BC.RenSubst, (∀ a ∈ Δ.names,
        ((σ.applyTy a).substSymbolicIds ν).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν') →
      (((vs.map (BC.Ty.substSymbolicIds ρ)).map (instantiateValueWithSymbolicIds ν σ)).map
        (BC.Ty.substSymbolicIds η)) =
        (vs.map (BC.Ty.substSymbolicIds ρ')).map (instantiateValueWithSymbolicIds ν' σ))
    (motive_3 := fun V => ∀ vs, some vs ∈ V → (∀ v ∈ vs, ∀ a ∈ v.allTypeVars, a ∈ Δ.names) →
      (∀ v ∈ vs, ∀ s ∈ v.symbolicIds, η (ρ s) = ρ' s) → ∀ σ : BC.RenSubst, (∀ a ∈ Δ.names,
        ((σ.applyTy a).substSymbolicIds ν).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν') →
      (((vs.map (BC.Ty.substSymbolicIds ρ)).map (instantiateValueWithSymbolicIds ν σ)).map
        (BC.Ty.substSymbolicIds η)) =
        (vs.map (BC.Ty.substSymbolicIds ρ')).map (instantiateValueWithSymbolicIds ν' σ))
    (motive_4 := fun vs? => ∀ vs, vs? = some vs → (∀ v ∈ vs, ∀ a ∈ v.allTypeVars, a ∈ Δ.names) →
      (∀ v ∈ vs, ∀ s ∈ v.symbolicIds, η (ρ s) = ρ' s) → ∀ σ : BC.RenSubst, (∀ a ∈ Δ.names,
        ((σ.applyTy a).substSymbolicIds ν).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν') →
      (((vs.map (BC.Ty.substSymbolicIds ρ)).map (instantiateValueWithSymbolicIds ν σ)).map
        (BC.Ty.substSymbolicIds η)) =
        (vs.map (BC.Ty.substSymbolicIds ρ')).map (instantiateValueWithSymbolicIds ν' σ))
    (t := v)
  case lit =>
    intro l hw hm σ hσ
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds]
  case var =>
    intro a hw hm σ hσ
    simpa only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds] using
      hσ a (hw a (by simp [BC.Ty.allTypeVars]))
  case tuple =>
    intro vs ih hw hm σ hσ
    simp only [BC.Ty.symbolicIds] at hm
    have hvs := ih (fun v hv a ha => hw a (by simp only [BC.Ty.allTypeVars]; exact hTV hv a ha))
      (fun v hv s hs =>
      hm s ((mem_foldl_union BC.Ty.symbolicIds vs ∅ s).mpr (Or.inr ⟨v, hv, hs⟩))) σ hσ
    simpa only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds] using
      congrArg BC.Ty.tuple hvs
  case fnPtr =>
    intro n C τs τ ihs ih hw hm σ hσ
    have hvs := ihs (fun v hv a ha => hw a (by
        simp only [BC.Ty.allTypeVars, Finset.mem_union]; exact Or.inl (hTV hv a ha)))
      (fun v hv s hs => hm s (by
        simp only [BC.Ty.symbolicIds, Finset.mem_union]
        exact Or.inl ((mem_foldl_union BC.Ty.symbolicIds τs ∅ s).mpr (Or.inr ⟨v, hv, hs⟩))))
      σ.shift (hshift σ hσ)
    have hv := ih (fun a ha => hw a (by
        simp only [BC.Ty.allTypeVars, Finset.mem_union]; exact Or.inr ha))
      (fun s hs => hm s (by simp only [BC.Ty.symbolicIds, Finset.mem_union]; exact Or.inr hs))
      σ.shift (hshift σ hσ)
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, hvs, hv]
  case mutBorrow =>
    intro α p c ihp ihc hw hm σ hσ
    have hp : ∀ a ∈ p.allTypeVars, a ∈ Δ.names := fun a ha => hw a (by simp [BC.Ty.allTypeVars, ha])
    have hcw : ∀ a ∈ c.allTypeVars, a ∈ Δ.names := fun a ha => hw a (by simp [BC.Ty.allTypeVars, ha])
    simp only [BC.Ty.symbolicIds] at hm
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds,
      ihp hp (fun s hs => hm s (Finset.mem_union_left _ hs)) σ hσ,
      ihc hcw (fun s hs => hm s (Finset.mem_union_right _ hs)) σ hσ]
  case shrBorrow =>
    intro α v ih hw hm σ hσ
    simp only [BC.Ty.symbolicIds] at hm
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds,
      ih (fun a ha => hw a (by simpa [BC.Ty.allTypeVars] using ha)) hm σ hσ]
  case mutLoan =>
    intro α v ih hw hm σ hσ
    simp only [BC.Ty.symbolicIds] at hm
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds,
      ih (fun a ha => hw a (by simpa [BC.Ty.allTypeVars] using ha)) hm σ hσ]
  case shrLoan =>
    intro α v ih hw hm σ hσ
    simp only [BC.Ty.symbolicIds] at hm
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds,
      ih (fun a ha => hw a (by simpa [BC.Ty.allTypeVars] using ha)) hm σ hσ]
  case resBorrow =>
    intro α p β f ihp ihf hw hm σ hσ
    have hp : ∀ a ∈ p.allTypeVars, a ∈ Δ.names := fun a ha => hw a (by simp [BC.Ty.allTypeVars, ha])
    have hf : ∀ a ∈ f.allTypeVars, a ∈ Δ.names := fun a ha => hw a (by simp [BC.Ty.allTypeVars, ha])
    simp only [BC.Ty.symbolicIds] at hm
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds,
      ihp hp (fun s hs => hm s (Finset.mem_union_left _ hs)) σ hσ,
      ihf hf (fun s hs => hm s (Finset.mem_union_right _ hs)) σ hσ]
  case resLoan =>
    intro α p c β f ihp ihc ihf hw hm σ hσ
    have hp : ∀ a ∈ p.allTypeVars, a ∈ Δ.names := fun a ha => hw a (by simp [BC.Ty.allTypeVars, ha])
    have hcw : ∀ a ∈ c.allTypeVars, a ∈ Δ.names := fun a ha => hw a (by simp [BC.Ty.allTypeVars, ha])
    have hfw : ∀ a ∈ f.allTypeVars, a ∈ Δ.names := fun a ha => hw a (by simp [BC.Ty.allTypeVars, ha])
    simp only [BC.Ty.symbolicIds] at hm
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds,
      ihp hp (fun s hs => hm s (Finset.mem_union_left _ (Finset.mem_union_left _ hs))) σ hσ,
      ihc hcw (fun s hs => hm s (Finset.mem_union_left _ (Finset.mem_union_right _ hs))) σ hσ,
      ihf hfw (fun s hs => hm s (Finset.mem_union_right _ hs)) σ hσ]
  case box =>
    intro v ih hw hm σ hσ
    simp only [BC.Ty.symbolicIds] at hm
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds,
      ih (fun a ha => hw a (by simpa [BC.Ty.allTypeVars] using ha)) hm σ hσ]
  case adt =>
    intro T αs vs ih hw hm σ hσ
    simp only [BC.Ty.symbolicIds] at hm
    have hvs := ih (fun v hv a ha => hw a (by simp only [BC.Ty.allTypeVars]; exact hTV hv a ha))
      (fun v hv s hs =>
      hm s ((mem_foldl_union BC.Ty.symbolicIds vs ∅ s).mpr (Or.inr ⟨v, hv, hs⟩))) σ hσ
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, hvs]
  case cons =>
    intro T n ts vs iht ihv hw hm σ hσ
    simp only [BC.Ty.symbolicIds] at hm
    have hvs := ihv (fun v hv a ha => hw a (by
        simp only [BC.Ty.allTypeVars, Finset.mem_union]; exact Or.inr (hTV hv a ha)))
      (fun v hv s hs =>
      hm s ((mem_foldl_union BC.Ty.symbolicIds vs ∅ s).mpr (Or.inr ⟨v, hv, hs⟩))) σ hσ
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, hvs]
  case bot =>
    intro v ih hw hm σ hσ
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds]
  case symbolic =>
    intro s l hw hm σ hσ
    have he := hm s (by simp [BC.Ty.symbolicIds])
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, he]
  case ifThenElse =>
    intro s a b iha ihb hw hm σ hσ
    have ha : ∀ x ∈ a.allTypeVars, x ∈ Δ.names := fun x hx => hw x (by simp [BC.Ty.allTypeVars, hx])
    have hb : ∀ x ∈ b.allTypeVars, x ∈ Δ.names := fun x hx => hw x (by simp [BC.Ty.allTypeVars, hx])
    have he := hm s (by simp [BC.Ty.symbolicIds])
    have hma : ∀ t ∈ a.symbolicIds, η (ρ t) = ρ' t := by
      intro t ht
      apply hm t
      simp only [BC.Ty.symbolicIds, Finset.mem_union]
      exact Or.inl (Or.inr ht)
    have hmb : ∀ t ∈ b.symbolicIds, η (ρ t) = ρ' t := by
      intro t ht
      apply hm t
      simp only [BC.Ty.symbolicIds, Finset.mem_union]
      exact Or.inr ht
    simp only [BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds, he,
      iha ha hma σ hσ, ihb hb hmb σ hσ]
  case variants =>
    intro T τs V _ ihV hw hm σ hσ
    have hinst : ∀ (μ : SymbolicId → SymbolicId) W,
        instantiateValueWithSymbolicIds μ σ (.variants T τs W) =
          .variants T (τs.map (BC.Ty.subst σ))
            (W.map (Option.map (List.map (instantiateValueWithSymbolicIds μ σ)))) := by
      intro μ W
      simp only [instantiateValueWithSymbolicIds, BC.Ty.variants.injEq, true_and]
      congr 1
      funext υs?
      cases υs? <;> rfl
    rw [BC.Ty.substSymbolicIds_variants, hinst, BC.Ty.substSymbolicIds_variants,
      BC.Ty.substSymbolicIds_variants, hinst, BC.Variants.map_optMap_map,
      BC.Variants.map_optMap_map, BC.Variants.map_optMap_map]
    congr 1
    apply BC.Variants.map_optMap_congr
    intro υs hυs
    have h := ihV υs hυs
      (fun w hw' a ha => hw a (BC.Ty.mem_allTypeVars_variants.mpr (.inr ⟨υs, hυs, w, hw', ha⟩)))
      (fun w hw' s hs => hm s (BC.Ty.mem_symbolicIds_variants.mpr ⟨υs, hυs, w, hw', hs⟩)) σ hσ
    simp only [List.map_map] at h ⊢
    exact h
  case nil =>
    intro hw hm σ hσ
    rfl
  case cons =>
    intro v vs ih ihs hw hm σ hσ
    simp only [List.map_cons, ih (hw v List.mem_cons_self) (hm v List.mem_cons_self) σ hσ,
      ihs (fun v' hv' => hw v' (List.mem_cons_of_mem v hv'))
        (fun v' hv' => hm v' (List.mem_cons_of_mem v hv')) σ hσ]
  case nil => exact BC.Variants.forall_nil
  case cons => intro υs? V h₀ h; exact BC.Variants.forall_cons h₀ h
  case none => exact BC.OptTys.forall_none
  case some => intro υs h; exact BC.OptTys.forall_some h

theorem instantiate_source_env_checking_map
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (σ : BC.RenSubst)
    (ν ν' ρ ρ' η : SymbolicId → SymbolicId)
    (himages : ∀ a ∈ Δ.names,
      ((σ.applyTy a).substSymbolicIds ν).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν')
    (Ω : BC.Env) (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hm : ∀ s ∈ Ω.symbolicIds, η (ρ s) = ρ' s) :
    (instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ)).substSymbolicIds η =
      instantiateEnvWithSymbolicIds ν' σ (Ω.substSymbolicIds ρ') := by
  simp only [instantiateEnvWithSymbolicIds, BC.Env.substSymbolicIds, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  apply congrArg (Prod.mk p.1)
  apply instantiate_source_value_checking_map σ ν ν' ρ ρ' η himages p.2 (hw p hp).toL
  intro s hs
  exact hm s ((mem_foldl_union (fun p : String × BC.Ty => p.2.symbolicIds)
    Ω.bindings ∅ s).mpr (Or.inr ⟨p, hp, hs⟩))

theorem instantiate_value_conjugate_wellFormed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (σ : BC.RenSubst)
    (ν : SymbolicId → SymbolicId) (η : Equiv.Perm SymbolicId)
    (himages : ∀ a ∈ Δ.names,
      (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (v : BC.Ty) (hw : v.WellFormedL D Δ) :
    ((v.substSymbolicIds η.symm).subst σ).substSymbolicIds η =
      instantiateValueWithSymbolicIds ν σ v := by
  have hidentity (v : BC.Ty) :
      instantiateValueWithSymbolicIds id σ v = v.subst σ := by
    have hr : (Equiv.refl SymbolicId).symm = Equiv.refl SymbolicId := rfl
    simpa only [hr, Equiv.coe_refl, BC.Ty.substSymbolicIds_id] using
      (instantiateValueWithSymbolicIds_conjugate id σ (Equiv.refl SymbolicId)
        (fun _ => rfl) v).symm
  have he := instantiate_source_value_checking_map σ id ν η.symm id η
    (fun a ha => by simpa only [BC.Ty.substSymbolicIds_id] using himages a ha) v hw
    (fun s hs => η.apply_symm_apply s)
  simpa only [hidentity, BC.Ty.substSymbolicIds_id] using he

theorem source_env_layout_instantiate
    {D : BC.DeclCtx} {f_d : BC.FunDecl} {σ : BC.RenSubst} (saved : Env)
    {ν : SymbolicId → SymbolicId} (hν : Function.Injective ν) (hD : D.WellFormed)
    (hσc : ∀ x ∈ f_d.tyVarCtx.names, (σ.ty x).ClosedIn [])
    {Ω Ω' : BC.Env} (h : BC.Env.LayoutEquivalent D Ω Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx) :
    BC.Env.LayoutEquivalent D (instantiateEnvWithSymbolicIds ν σ Ω)
      (instantiateEnvWithSymbolicIds ν σ Ω') := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν (sourceCallerSymbolicIds f_d σ saved)
  have himages (a : String) (ha : a ∈ f_d.tyVarCtx.names) :
      (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν := by
    apply BC.Ty.substSymbolicIds_congr
    intro s hs
    apply hη
    apply Finset.mem_union_right
    exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds)
      f_d.typeVars ∅ s).mpr (Or.inr ⟨a, ha, hs⟩)
  unfold BC.Env.LayoutEquivalent instantiateEnvWithSymbolicIds at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | cons hp hs ih =>
      have hpw := hw _ (List.mem_cons_self ..)
      have hqw := hw' _ (List.mem_cons_self ..)
      have hv := ((hp.2.substSymbolicIds η.symm).substRec hD (σ := σ) hσc
        (hpw.substSymbolicIds η.symm).toL (hqw.substSymbolicIds η.symm).toL).substSymbolicIds η
      rw [instantiate_value_conjugate_wellFormed σ ν η himages _ hpw.toL,
        instantiate_value_conjugate_wellFormed σ ν η himages _ hqw.toL] at hv
      exact .cons ⟨hp.1, hv⟩
        (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun p hp => hw' p (List.mem_cons_of_mem _ hp)))

theorem EnvPendingLayout.substSymbolicIds {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} (hD : D.WellFormed) (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (h : EnvPendingLayout D Δ Γ Ω Ω') (ρ : SymbolicId → SymbolicId) :
    EnvPendingLayout D Δ Γ (Ω.substSymbolicIds ρ) (Ω'.substSymbolicIds ρ) := by
  obtain ⟨Ω_m, hs, hv, hwm, hl⟩ := h
  refine ⟨Ω_m.substSymbolicIds ρ, envSubtype_renameSymbolicIds ρ hD hw hs, fun hvρ => ?_,
    env_wellFormed_substSymbolicIds ρ hwm, env_layout_substSymbolicIds hl ρ⟩
  refine env_allValid_substSymbolicIds ρ (hv ?_)
  intro x v hq
  have hm : (x, v.substSymbolicIds ρ) ∈ (Ω.substSymbolicIds ρ).bindings :=
    List.mem_map.mpr ⟨(x, v), hq, rfl⟩
  exact (allValidLifetimes_substSymbolicIds ρ Γ v).mp (hvρ _ _ hm)

/-- The environment component of `OutcomeLayout` under a symbol renaming. -/
theorem layoutOrPending_substSymbolicIds {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {r : BC.Result} {Ω Ω' : BC.Env} (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (h : BC.Env.LayoutEquivalent D Ω Ω' ∨ (r = .unit ∧ EnvPendingLayout D Δ Γ Ω Ω'))
    (ρ : SymbolicId → SymbolicId) :
    BC.Env.LayoutEquivalent D (Ω.substSymbolicIds ρ) (Ω'.substSymbolicIds ρ) ∨
      (r = .unit ∧ EnvPendingLayout D Δ Γ (Ω.substSymbolicIds ρ) (Ω'.substSymbolicIds ρ)) := by
  rcases h with h | ⟨hu, h⟩
  · exact .inl (env_layout_substSymbolicIds h ρ)
  · exact .inr ⟨hu, h.substSymbolicIds hD hw ρ⟩

/-- The environment component of `OutcomeLayout` followed by a layout equivalence. -/
theorem layoutOrPending_trans {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {r : BC.Result} {Ω Ω' Ω'' : BC.Env}
    (h : BC.Env.LayoutEquivalent D Ω Ω' ∨ (r = .unit ∧ EnvPendingLayout D Δ Γ Ω Ω'))
    (h' : BC.Env.LayoutEquivalent D Ω' Ω'') :
    BC.Env.LayoutEquivalent D Ω Ω'' ∨ (r = .unit ∧ EnvPendingLayout D Δ Γ Ω Ω'') := by
  rcases h with h | ⟨hu, h⟩
  · exact .inl (h.trans h')
  · exact .inr ⟨hu, h.trans h'⟩

/-- Fix an independently selected recursive checking map at the result
    boundary, without changing runtime data or its invariant. -/
theorem SourceResult.recheck
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξs : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {saved E : Env}
    {ν₀ ρ' : SymbolicId → SymbolicId} {imported S S' : Finset SymbolicId}
    {Out : Set BC.Outcome} {out : Outcome}
    (himport : sourceCallerSymbolicIds f_d σ saved ⊆ imported)
    (hρ' : PreparedCheckingMap (imported.image ν₀) S' ρ')
    (h : SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported ∅ S Ξs E Out out) :
    SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported ∅ S' Ξs E Out out := by
  obtain ⟨ρ, hρ, hi, hn, hf⟩ := h
  unfold SourceResult
  simp only [Finset.image_empty, Finset.union_empty] at hρ hn ⊢
  have hresult : Outcome.NamespaceResult ν₀ imported
      {o | SourceOutcomeWithSymbolicIds D Δ.toBC f_d Γ σ ν₀ ρ'
        (imported.image ν₀) ∅ Out o} out := by
    cases out with
    | outOfFuel => trivial
    | abort => trivial
    | state r Ξ E' =>
        have hinv : Env.SimInvariant D Δ Ξ [] E' := hi.1
        obtain ⟨μ, hμ, ha, o_s, hm, hr, hw⟩ := hn
        cases o_s with
        | state r_s Ξ_s Ω_s =>
            obtain ⟨hr, hΞ, hΩ⟩ := hr
            subst r_s
            subst Ξ
            obtain ⟨hsig, hws, hp⟩ := hw r Ξ_s Ω_s rfl
            obtain ⟨η, hmap, hfixed⟩ := checking_maps_permutation
              hρ.1 hρ'.1 hρ.2.2 hρ'.2.2 Ω_s.symbolicIds
            have himages (a : String) (ha : a ∈ f_d.tyVarCtx.names) :
                ((σ.applyTy a).substSymbolicIds ν₀).substSymbolicIds η =
                  (σ.applyTy a).substSymbolicIds ν₀ := by
              calc
                _ = ((σ.applyTy a).substSymbolicIds ν₀).substSymbolicIds id := by
                  apply BC.Ty.substSymbolicIds_congr
                  intro s hs
                  rw [BC.Ty.symbolicIds_substSymbolicIds] at hs
                  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
                  apply hfixed
                  apply Finset.mem_image.mpr
                  refine ⟨t, himport (Finset.mem_union_right _ ?_), rfl⟩
                  exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds)
                    f_d.typeVars ∅ t).mpr (Or.inr ⟨a, ha, ht⟩)
                _ = _ := BC.Ty.substSymbolicIds_id _
            have hΩ' := layoutOrPending_substSymbolicIds hinv.core.wellFormedAndLive.declsWf
              (actual_source_wellFormed hinv μ) hΩ η
            rw [instantiate_source_env_checking_map σ ν₀ ν₀ ρ ρ' η
              himages Ω_s hws hmap] at hΩ'
            have hp' : PreparedSourceNamespace (imported.image ν₀) ∅
                (Ω_s.substSymbolicIds ρ') := by
              simp only [PreparedSourceNamespace, Finset.union_empty,
                BC.Env.symbolicIds_substSymbolicIds]
              apply Finset.disjoint_left.mpr
              intro s hs hf
              obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
              exact hρ'.2.2 t hf
            refine ⟨η ∘ μ, η.injective.comp hμ, ?_, .state r Ξ_s Ω_s,
              hm, ⟨rfl, rfl, ?_⟩, ?_⟩
            · intro s hs
              change η (μ s) = ν₀ s
              rw [ha s hs]
              exact hfixed _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
            · simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp] using hΩ'
            · intro r' Ξ' Ω' he
              cases he
              exact ⟨hsig, hws, hp'⟩
  refine ⟨ρ', hρ', ?_, hresult, hf⟩
  cases out with
    | outOfFuel => trivial
    | abort => trivial
    | state r Ξ E' =>
        obtain ⟨μ, hm, ha, ho⟩ := hresult
        exact ⟨hi.1, μ, hm, ho⟩

theorem SourceResult.of_checkingFamily
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξs : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} (saved : Env) {E : Env}
    {ν₀ ρ₀ : SymbolicId → SymbolicId} {imported S : Finset SymbolicId}
    {Out C : Set BC.Outcome} {out : Outcome}
    (hD : D.WellFormed) (hσc : ∀ x, (σ.ty x).ClosedIn [])
    (hν₀ : Function.Injective ν₀) (hρ₀ : Function.Injective ρ₀)
    (hC : ∀ o ∈ C, MappedSourceOutcome D f_d.tyVarCtx f_d id
      (fun Ω => Ω.substSymbolicIds ρ₀) Out o)
    (h : SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported ∅ S Ξs E C out) :
    SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported ∅ ∅ Ξs E Out out := by
  obtain ⟨ρ, hρ, hi, hn, hf⟩ := h
  have hcomp : PreparedCheckingMap (imported.image ν₀) ∅ (ρ ∘ ρ₀) := by
    refine ⟨hρ.1.comp hρ₀, ?_, fun s => hρ.2.2 (ρ₀ s)⟩
    intro s hs
    exact (Finset.notMem_empty s hs).elim
  have hfamily : ∀ o, SourceOutcomeWithSymbolicIds D Δ.toBC f_d Γ σ ν₀ ρ
      (imported.image ν₀) ∅ C o →
      SourceOutcomeWithSymbolicIds D Δ.toBC f_d Γ σ ν₀ (ρ ∘ ρ₀)
        (imported.image ν₀) ∅ Out o := by
    intro o ho
    obtain ⟨q, hq, hactual, hqgood⟩ := ho
    obtain ⟨p, hp, hsource, hpgood, hqw⟩ := hC q hq
    cases p with
    | state r Ξ Ω =>
        cases q with
        | state rq Ξq Ωq =>
            obtain ⟨hr, hΞ, hΩ⟩ := hsource
            subst rq
            subst Ξq
            obtain ⟨hsig, hw⟩ := hpgood r Ξ Ω rfl
            have hwq := hqw r Ξ Ωq rfl
            have hrel := source_env_layout_instantiate (σ := σ) saved hν₀ hD (fun x _ => hσc x)
              (env_layout_substSymbolicIds hΩ ρ)
              (env_wellFormed_substSymbolicIds ρ hwq)
              (env_wellFormed_substSymbolicIds ρ (env_wellFormed_substSymbolicIds ρ₀ hw))
            rw [BC.Env.substSymbolicIds_comp] at hrel
            cases o with
            | state ra Ξa Ωa =>
                obtain ⟨hra, hΞa, hΩa⟩ := hactual
                refine ⟨.state r Ξ Ω, hp, ⟨hra, hΞa, layoutOrPending_trans hΩa hrel⟩, ?_⟩
                intro r' Ξ' Ω' he
                cases he
                refine ⟨hsig, hw, ?_⟩
                simp only [PreparedSourceNamespace, Finset.union_empty,
                  BC.Env.symbolicIds_substSymbolicIds]
                apply Finset.disjoint_left.mpr
                intro s hs hforbidden
                obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
                exact hcomp.2.2 t hforbidden
  unfold SourceResult
  simp only [Finset.image_empty, Finset.union_empty] at hi hn ⊢
  refine ⟨ρ ∘ ρ₀, hcomp, outcome_sim_mono hi hfamily, ?_, hf⟩
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Ξ E' =>
      obtain ⟨μ, hm, ha, ho⟩ := hn
      exact ⟨μ, hm, ha, hfamily _ ho⟩

theorem SourceResult.sequence_exit
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξs : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {E : Env}
    {ν₀ : SymbolicId → SymbolicId} {imported K S : Finset SymbolicId}
    {Out : Set BC.Outcome} {cont : (o : BC.Outcome) → o ∈ Out → Set BC.Outcome}
    {out : Outcome}
    (h : SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported K S Ξs E Out out)
    (hn : ¬ out.isUnit)
    (hc : ∀ o (ho : o ∈ Out), (∀ Ξ Ω, o ≠ .state .unit Ξ Ω) → cont o ho = {o}) :
    SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported K S Ξs E
      (⋃ (p) (hp : p ∈ Out), cont p hp) out := by
  obtain ⟨ρ, hρ, hi, hns, hf⟩ := h
  have hmap (o : BC.Outcome) (hno : ∀ Ξ Ω, o ≠ .state .unit Ξ Ω)
      (ho : SourceOutcomeWithSymbolicIds D Δ.toBC f_d Γ σ ν₀ ρ
        (imported.image ν₀) (K.image ν₀) Out o) :
      SourceOutcomeWithSymbolicIds D Δ.toBC f_d Γ σ ν₀ ρ
        (imported.image ν₀) (K.image ν₀) (⋃ (p) (hp : p ∈ Out), cont p hp) o := by
    obtain ⟨p, hp, hr, hw⟩ := ho
    have hnp : ∀ Ξ Ω, p ≠ .state .unit Ξ Ω := by
      intro Ξ Ω he
      subst p
      cases o with
      | state r Ξa Ωa =>
          obtain ⟨hr, hΞ, hΩ⟩ := hr
          subst r
          exact hno Ξa Ωa rfl
    refine ⟨p, Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, ?_⟩⟩, hr, hw⟩
    rw [hc p hp hnp]
    exact Set.mem_singleton _
  refine ⟨ρ, hρ, ?_, ?_, hf⟩
  · cases out with
    | outOfFuel => trivial
    | abort => trivial
    | state r Ξ E' =>
        obtain ⟨hinv, μ, hm, ho⟩ := hi
        refine ⟨hinv, μ, hm, hmap _ ?_ ho⟩
        intro Ξ' Ω' he
        cases he
        exact hn ⟨Ξ, E', rfl⟩
  · cases out with
    | outOfFuel => trivial
    | abort => trivial
    | state r Ξ E' =>
        obtain ⟨μ, hm, ha, ho⟩ := hns
        refine ⟨μ, hm, ha, hmap _ ?_ ho⟩
        intro Ξ' Ω' he
        cases he
        exact hn ⟨Ξ, E', rfl⟩

end BorrowCheck.LLBCA.Call
