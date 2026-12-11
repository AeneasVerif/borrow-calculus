module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceRenaming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Reorganization.BodyReorgTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation
public import BorrowCheck.LLBCA.Proofs.RenSubst


@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem envSubtype_renameSymbolicIds
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : BC.Env}
    (ρ : SymbolicId → SymbolicId) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hsub : BC.Env.Subtype D Δ Γ Ω Ω') :
    BC.Env.Subtype D Δ Γ (Ω.substSymbolicIds ρ) (Ω'.substSymbolicIds ρ) := by
  rw [BC.Env.Subtype.iff_forall₂] at hsub ⊢
  unfold BC.Env.substSymbolicIds
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction hsub with
  | nil => exact .nil
  | @cons p q ps qs hp hs ih =>
      exact .cons ⟨hp.1, hp.2.substSymbolicIds_of_compatRec hD
        (fun hw hl => hw.compat_substSymbolicIds hl ρ) (hw p (List.mem_cons_self ..)).toL
        (hw p (List.mem_cons_self ..)).1
        ((hp.2.closed_iff hD).mp (hw p (List.mem_cons_self ..)).1)⟩
        (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)))

/-- The targets of an environment subtyping are well formed when the sources
    are. -/
theorem envSubtype_target_wellFormedV
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : BC.Env}
    (hD : D.WellFormed) (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hsub : BC.Env.Subtype D Δ Γ Ω Ω') :
    ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ := by
  rw [BC.Env.Subtype.iff_forall₂] at hsub
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction hsub with
  | nil => intro p hp; simp at hp
  | @cons p q ps qs hp hs ih =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (hp.2.wf_fwd hD (hw p (List.mem_cons_self ..)).toWF).toV
      · exact ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)) r hr

/-- Pull back checking identities before ordinary substitution, then interpret
    inserted semantic images. Neither renaming visits layout annotations. -/
theorem instantiateValueWithSymbolicIds_conjugate
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (τ : BC.Ty) :
    ((τ.substSymbolicIds η.symm).subst σ).substSymbolicIds η =
      instantiateValueWithSymbolicIds ν σ τ := by
  have hlft : ∀ σ' : BC.RenSubst, σ'.applyLft = σ'.lft := by
    intro σ'
    funext α
    simp only [BC.RenSubst.applyLft]
  revert σ
  apply BC.Ty.rec
    (motive_1 := fun τ => ∀ σ : BC.RenSubst,
      (∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν) →
      ((τ.substSymbolicIds η.symm).subst σ).substSymbolicIds η =
        instantiateValueWithSymbolicIds ν σ τ)
    (motive_2 := fun τs => ∀ σ : BC.RenSubst,
      (∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν) →
      ((τs.map (BC.Ty.substSymbolicIds η.symm)).map (BC.Ty.subst σ)).map
          (BC.Ty.substSymbolicIds η) =
        τs.map (instantiateValueWithSymbolicIds ν σ))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ σ : BC.RenSubst,
      (∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν) →
      ((υs.map (BC.Ty.substSymbolicIds η.symm)).map (BC.Ty.subst σ)).map
          (BC.Ty.substSymbolicIds η) =
        υs.map (instantiateValueWithSymbolicIds ν σ))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ σ : BC.RenSubst,
      (∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν) →
      ((υs.map (BC.Ty.substSymbolicIds η.symm)).map (BC.Ty.subst σ)).map
          (BC.Ty.substSymbolicIds η) =
        υs.map (instantiateValueWithSymbolicIds ν σ))
    (t := τ)
  case lit =>
    intro l σ hη
    simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, instantiateValueWithSymbolicIds]
  case var =>
    intro a σ hη
    simpa only [BC.Ty.substSymbolicIds, BC.Ty.subst, instantiateValueWithSymbolicIds,
      BC.RenSubst.toSubst_ty, BC.RenSubst.applyTy] using hη a
  case tuple =>
    intro τs ih σ hη
    simpa only [BC.Ty.substSymbolicIds, BC.Ty.subst, instantiateValueWithSymbolicIds] using
      congrArg BC.Ty.tuple (ih σ hη)
  case fnPtr =>
    intro n C τs τ ihs ih σ hη
    have hη' : ∀ a, (σ.shift.applyTy a).substSymbolicIds η =
        (σ.shift.applyTy a).substSymbolicIds ν := by
      intro a
      simp only [BC.RenSubst.applyTy, BC.RenSubst.shift, BC.Ty.substSymbolicIds_shiftLft]
      exact congrArg (BC.Ty.shiftLft 0) (hη a)
    simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, instantiateValueWithSymbolicIds,
      BC.RenSubst.coe_shift, BC.RenSubst.lftVar_subst_eq, ihs σ.shift hη', ih σ.shift hη', hlft]
  case mutBorrow =>
    intro α p c ihp ihc σ hη
    simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst_eq,
      instantiateValueWithSymbolicIds,
      ihp σ hη, ihc σ hη, hlft]
  case shrBorrow =>
    intro α v ih σ hη
    simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst_eq,
      instantiateValueWithSymbolicIds, ih σ hη,
      hlft]
  case mutLoan =>
    intro α v ih σ hη
    simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst_eq,
      instantiateValueWithSymbolicIds, ih σ hη,
      hlft]
  case shrLoan =>
    intro α v ih σ hη
    simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst_eq,
      instantiateValueWithSymbolicIds, ih σ hη,
      hlft]
  case resBorrow =>
    intro α p β f ihp ihf σ hη
    simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst_eq,
      instantiateValueWithSymbolicIds,
      ihp σ hη, ihf σ hη, hlft]
  case resLoan =>
    intro α p c β f ihp ihc ihf σ hη
    simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst_eq,
      instantiateValueWithSymbolicIds,
      ihp σ hη, ihc σ hη, ihf σ hη, hlft]
  case box =>
    intro v ih σ hη
    simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, instantiateValueWithSymbolicIds, ih σ hη]
  case adt =>
    intro T αs τs ih σ hη
    simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst_eq,
      instantiateValueWithSymbolicIds, ih σ hη,
      hlft]
  case cons =>
    intro T n τs υs iht ihv σ hη
    simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, instantiateValueWithSymbolicIds, ihv σ hη]
  case bot =>
    intro v ih σ hη
    simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, instantiateValueWithSymbolicIds]
  case symbolic =>
    intro s l σ hη
    simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, instantiateValueWithSymbolicIds,
      Equiv.apply_symm_apply]
  case ifThenElse =>
    intro s a b iha ihb σ hη
    simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, instantiateValueWithSymbolicIds,
      iha σ hη, ihb σ hη, Equiv.apply_symm_apply]
  case variants =>
    intro T τs V _ ihV σ hη
    have hinst : instantiateValueWithSymbolicIds ν σ (.variants T τs V) =
        .variants T (τs.map (BC.Ty.subst σ))
          (V.map (Option.map (List.map (instantiateValueWithSymbolicIds ν σ)))) := by
      simp only [instantiateValueWithSymbolicIds, BC.Ty.variants.injEq, true_and]
      congr 1
      funext υs?
      cases υs? <;> rfl
    rw [hinst, BC.Ty.substSymbolicIds_variants, BC.Ty.subst_variants,
      BC.Ty.substSymbolicIds_variants, BC.Variants.map_optMap_map, BC.Variants.map_optMap_map]
    congr 1
    apply BC.Variants.map_optMap_congr
    intro υs hυs
    rw [← ihV υs hυs σ hη, List.map_map, List.map_map]
  case nil => intro σ hη; rfl
  case cons =>
    intro v vs ih ihs σ hη
    simp only [List.map_cons, ih σ hη, ihs σ hη]
  case nil => exact BC.Variants.forall_nil
  case cons => intro υs? V h₀ h; exact BC.Variants.forall_cons h₀ h
  case none => exact BC.OptTys.forall_none
  case some => intro υs h; exact BC.OptTys.forall_some h

theorem instantiateEnvWithSymbolicIds_conjugate
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (Ω : BC.Env) :
    (substEnv σ (Ω.substSymbolicIds η.symm)).substSymbolicIds η =
      instantiateEnvWithSymbolicIds ν σ Ω := by
  simp only [substEnv, BC.Env.substSymbolicIds, instantiateEnvWithSymbolicIds, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1) (instantiateValueWithSymbolicIds_conjugate ν σ η hη p.2)

theorem exists_callerImage_permutation
    {ν : SymbolicId → SymbolicId} {f_d : BC.FunDecl} {σ : BC.RenSubst} (saved : Env)
    (hν : Function.Injective ν)
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a) :
    ∃ η : Equiv.Perm SymbolicId,
      ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν (sourceCallerSymbolicIds f_d σ saved)
  refine ⟨η, ?_⟩
  intro a
  by_cases ha : a ∈ f_d.typeVars
  · apply BC.Ty.substSymbolicIds_congr
    intro s hs
    apply hη
    apply Finset.mem_union_right
    exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ s).mpr
      (Or.inr ⟨a, ha, hs⟩)
  · simp only [hfallback a ha, BC.Ty.substSymbolicIds]

/-- Context-sensitive instantiation obtained by conjugating the existing raw
    substitution theorem; its raw-subtyping dependencies are retained. -/
theorem envSubtype_instantiateWithSymbolicIds
    {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {σ : BC.RenSubst}
    {Ω Ω' : BC.Env} (ν : SymbolicId → SymbolicId) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed) (B : Finset String)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hnamesB : ∀ x ∈ Δ_d.names, x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (hσ : ∀ τ : BC.Ty, τ.WellFormed D Δ_d → (τ.subst σ).WellFormed D Δ)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_d)
    (hsub : BC.Env.Subtype D Δ_d Ξ Ω Ω') :
    BC.Env.Subtype D Δ Γ (instantiateEnvWithSymbolicIds ν σ Ω)
      (instantiateEnvWithSymbolicIds ν σ Ω') := by
  have hw' := envSubtype_target_wellFormedV hD hw hsub
  have hw₀ : ∀ p ∈ (Ω.substSymbolicIds η.symm).bindings, p.2.WellFormedV D Δ_d := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hw q hq).substSymbolicIds η.symm
  have hs₀ := envSubtype_renameSymbolicIds η.symm hD hw hsub
  have hnames : ∀ x ∈ Δ_d.names, (σ.applyTy x).WellFormed D Δ := fun x hx => by
    simpa only [BC.Ty.subst, BC.RenSubst.toSubst_ty, BC.RenSubst.applyTy] using
      hσ (.var x) (BC.Ty.WellFormed.var_iff.mpr hx)
  have hs₁ := envSubtype_subst hD B hm hbound hnamesB hvars hwf hnames
    (fun p hp => (hw₀ p hp).toWF) hs₀
  have hw₁ : ∀ p ∈ (substEnv σ (Ω.substSymbolicIds η.symm)).bindings,
      p.2.WellFormedV D Δ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact subst_wellFormedV_of_full hσ q.2 (hw₀ q hq)
  have hs₂ := envSubtype_renameSymbolicIds η hD hw₁ hs₁
  simpa only [instantiateEnvWithSymbolicIds_conjugate ν σ η hη] using hs₂

private theorem prepareCheckingMap_valid {F K : Finset SymbolicId} (h : Disjoint K F) :
    PreparedCheckingMap F K (prepareCheckingMap F K) := by
  have hbound : ∀ s ∈ F ∪ K, s.id ≤ (F ∪ K).sup (fun a => a.id) := by
    intro s hs
    exact Finset.le_sup (f := fun a => a.id) hs
  refine ⟨?_, ?_, ?_⟩
  · intro s t he
    by_cases hs : s ∈ K
    · by_cases ht : t ∈ K
      · simpa only [prepareCheckingMap, if_pos hs, if_pos ht] using he
      · have hb := hbound s (Finset.mem_union_right F hs)
        have heid := congrArg BC.SymbolicId.id he
        simp only [prepareCheckingMap, if_pos hs, if_neg ht] at heid
        omega
    · by_cases ht : t ∈ K
      · have hb := hbound t (Finset.mem_union_right F ht)
        have heid := congrArg BC.SymbolicId.id he
        simp only [prepareCheckingMap, if_pos ht, if_neg hs] at heid
        omega
      · have heid := congrArg BC.SymbolicId.id he
        simp only [prepareCheckingMap, if_neg hs, if_neg ht] at heid
        have hid : s.id = t.id := by omega
        cases s with
        | mk a =>
          cases t with
          | mk b => exact congrArg BC.SymbolicId.mk hid
  · intro s hs
    simp only [prepareCheckingMap, if_pos hs]
  · intro s hs
    by_cases hk : s ∈ K
    · simp only [prepareCheckingMap, if_pos hk] at hs
      exact Finset.disjoint_left.mp h hk hs
    · have hb := hbound (prepareCheckingMap F K s) (Finset.mem_union_left K hs)
      simp only [prepareCheckingMap, if_neg hk] at hb
      omega

/-- The range-avoiding checking map is not the auxiliary global permutation. -/
theorem envSubtype_prepare
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : BC.Env}
    {F K : Finset SymbolicId} (hD : D.WellFormed)
    (hp : PreparedSourceNamespace F K Ω)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hsub : BC.Env.Subtype D Δ Γ Ω Ω') :
    ∃ ρ : SymbolicId → SymbolicId,
      PreparedCheckingMap F (Ω.symbolicIds ∪ K) ρ ∧
      BC.Env.Subtype D Δ Γ (Ω.substSymbolicIds ρ) (Ω'.substSymbolicIds ρ) ∧
      Ω.substSymbolicIds ρ = Ω ∧ PreparedSourceNamespace F K (Ω'.substSymbolicIds ρ) := by
  have hρ := prepareCheckingMap_valid hp
  refine ⟨_, hρ, envSubtype_renameSymbolicIds _ hD hw hsub, ?_, ?_⟩
  · calc
      Ω.substSymbolicIds _ = Ω.substSymbolicIds id :=
        Ω.substSymbolicIds_congr (fun s hs => hρ.2.1 s (Finset.mem_union_left K hs))
      _ = Ω := BC.Env.substSymbolicIds_id Ω
  · apply Finset.disjoint_left.mpr
    intro s hs hf
    obtain hs | hs := Finset.mem_union.mp hs
    · rw [BC.Env.symbolicIds_substSymbolicIds] at hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact hρ.2.2 t hf
    · exact Finset.disjoint_left.mp hp (Finset.mem_union_right Ω.symbolicIds hs) hf

theorem callee_prepared_envSubtype
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved : Env}
    (hD : D.WellFormed) (hnd : f_d.typeVars.Nodup)
    (hlenτ : f_d.typeVars.length = τs.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ ∅ false τ)
    {ν : SymbolicId → SymbolicId} {F K : Finset SymbolicId} {Ξ : BC.LftCtx}
    {Ω Ω' : BC.Env}
    (hν : Function.Injective ν) (hp : PreparedSourceNamespace F K Ω)
    (hs : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (he : BC.Env.Subtype D f_d.tyVarCtx Ξ Ω Ω') :
    ∃ ρ : SymbolicId → SymbolicId,
      PreparedCheckingMap F (Ω.symbolicIds ∪ K) ρ ∧
      BC.Env.Subtype D f_d.tyVarCtx Ξ (Ω.substSymbolicIds ρ) (Ω'.substSymbolicIds ρ) ∧
      BC.Env.Subtype D Δ.toBC (liftContext Γ Ξ σ.applyLft)
        (instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ))
        (instantiateEnvWithSymbolicIds ν σ (Ω'.substSymbolicIds ρ)) ∧
      PreparedSourceNamespace F K (Ω'.substSymbolicIds ρ) := by
  obtain ⟨ρ, hρ, hr, hfix, htarget⟩ := envSubtype_prepare hD hp hwΩ he
  obtain ⟨η, hη⟩ := exists_callerImage_permutation saved hν hfallback
  refine ⟨ρ, hρ, hr, ?_, htarget⟩
  have hm := liftContext_source_morphism hσlft hfresh
    (fun α ha => Ξ.frozenLive (hs α ha))
  apply envSubtype_instantiateWithSymbolicIds ν η hη hD f_d.typeVars.toFinset hm
    (type_variable_forget_support f_d) (type_variable_names_support f_d)
    (callee_type_variable_forgettable hD hσty hw hl hf
      (fun _ hc => liftContext_caller_constraint hc))
    (callee_type_variable_wellFormed hσty hw)
  · intro τ hτ
    exact callee_wellFormed_subst hD hnd hlenτ.symm hσty hw hτ
  · simpa only [hfix] using hwΩ
  · exact hr

end BorrowCheck.LLBCA.Call
