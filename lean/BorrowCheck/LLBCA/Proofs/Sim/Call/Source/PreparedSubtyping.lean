module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceRenaming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Reorganization.BodyReorgTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem envSubtype_renameSymbols
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : BC.Env}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) (hc' : ∀ p ∈ Ω'.bindings, p.2.LCv [])
    (hsub : BC.EnvSubtype D Δ Γ Ω Ω') :
    BC.EnvSubtype D Δ Γ (Ω.substSymbols ρ) (Ω'.substSymbols ρ) := by
  unfold BC.EnvSubtype BC.Env.substSymbols at *
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction hsub with
  | nil => exact .nil
  | @cons p q ps qs hp hs ih =>
      exact .cons ⟨hp.1, hp.2.substSymbols_of_compatRec hD
        (fun hw hl => hw.compat_substSymbols hl ρ) (hw p (List.mem_cons_self ..)).2
        (hw p (List.mem_cons_self ..)).1 (hc' q (List.mem_cons_self ..))⟩
        (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun p hp => hc' p (List.mem_cons_of_mem _ hp)))

/-- The targets of an environment subtyping are structurally well formed when
    the sources are, and closed outside their layout annotations when given. -/
theorem envSubtype_target_wellFormedV
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : BC.Env}
    (hD : D.WellFormed) (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hc' : ∀ p ∈ Ω'.bindings, p.2.LCv [])
    (hsub : BC.EnvSubtype D Δ Γ Ω Ω') :
    ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ := by
  unfold BC.EnvSubtype at hsub
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction hsub with
  | nil => intro p hp; simp at hp
  | @cons p q ps qs hp hs ih =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hc' r (List.mem_cons_self ..),
          (hp.2.wellFormedL_iff hD).mp (hw p (List.mem_cons_self ..)).2⟩
      · exact ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun p hp => hc' p (List.mem_cons_of_mem _ hp)) r hr

/-- Pull back checking identities before ordinary substitution, then interpret
    inserted semantic images. Neither renaming visits layout annotations. -/
theorem instantiateValueWithSymbols_conjugate
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (τ : BC.Value) :
    ((τ.substSymbols η.symm).subst σ).substSymbols η =
      instantiateValueWithSymbols ν σ τ := by
  have hlft : ∀ σ' : BC.Subst, σ'.applyLft = σ'.lft := by
    intro σ'
    funext α
    simp only [BC.Subst.applyLft]
  revert σ
  apply BC.Value.rec
    (motive_1 := fun τ => ∀ σ : BC.Subst,
      (∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν) →
      ((τ.substSymbols η.symm).subst σ).substSymbols η =
        instantiateValueWithSymbols ν σ τ)
    (motive_2 := fun τs => ∀ σ : BC.Subst,
      (∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν) →
      ((τs.map (BC.Value.substSymbols η.symm)).map (BC.Value.subst σ)).map
          (BC.Value.substSymbols η) =
        τs.map (instantiateValueWithSymbols ν σ))
    (t := τ)
  case lit =>
    intro l σ hη
    simp only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols]
  case var =>
    intro a σ hη
    simpa only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols,
      BC.Subst.applyTy] using hη a
  case tuple =>
    intro τs ih σ hη
    simpa only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols] using
      congrArg BC.Value.tuple (ih σ hη)
  case fnPtr =>
    intro n C τs τ ihs ih σ hη
    have hη' : ∀ a, (σ.shift.applyTy a).substSymbols η =
        (σ.shift.applyTy a).substSymbols ν := by
      intro a
      simp only [BC.Subst.applyTy, BC.Subst.shift, BC.Value.substSymbols_shiftLft]
      exact congrArg (BC.Value.shiftLft 0) (hη a)
    simp only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols,
      ihs σ.shift hη', ih σ.shift hη', hlft]
  case mutBorrow =>
    intro α p c ihp ihc σ hη
    simp only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols,
      ihp σ hη, ihc σ hη, hlft]
  case shrBorrow =>
    intro α v ih σ hη
    simp only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols, ih σ hη,
      hlft]
  case mutLoan =>
    intro α v ih σ hη
    simp only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols, ih σ hη,
      hlft]
  case shrLoan =>
    intro α v ih σ hη
    simp only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols, ih σ hη,
      hlft]
  case resBorrow =>
    intro α p β f ihp ihf σ hη
    simp only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols,
      ihp σ hη, ihf σ hη, hlft]
  case resLoan =>
    intro α p c β f ihp ihc ihf σ hη
    simp only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols,
      ihp σ hη, ihc σ hη, ihf σ hη, hlft]
  case box =>
    intro v ih σ hη
    simp only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols, ih σ hη]
  case adt =>
    intro T αs τs ih σ hη
    simp only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols, ih σ hη,
      hlft]
  case cons =>
    intro T n τs υs iht ihv σ hη
    simp only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols, ihv σ hη]
  case bot =>
    intro v ih σ hη
    simp only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols]
  case symbolic =>
    intro s l σ hη
    simp only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols,
      Equiv.apply_symm_apply]
  case ifThenElse =>
    intro s a b iha ihb σ hη
    simp only [BC.Value.substSymbols, BC.Value.subst, instantiateValueWithSymbols,
      iha σ hη, ihb σ hη, Equiv.apply_symm_apply]
  case nil => intro σ hη; rfl
  case cons =>
    intro v vs ih ihs σ hη
    simp only [List.map_cons, ih σ hη, ihs σ hη]

theorem instantiateEnvWithSymbols_conjugate
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (Ω : BC.Env) :
    (substEnv σ (Ω.substSymbols η.symm)).substSymbols η =
      instantiateEnvWithSymbols ν σ Ω := by
  simp only [substEnv, BC.Env.substSymbols, instantiateEnvWithSymbols, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1) (instantiateValueWithSymbols_conjugate ν σ η hη p.2)

theorem exists_callerImage_permutation
    {ν : SymbolId → SymbolId} {f_d : BC.FunDecl} {σ : BC.Subst} (saved : Env)
    (hν : Function.Injective ν)
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a) :
    ∃ η : Equiv.Perm SymbolId,
      ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν (sourceCallerSymbols f_d σ saved)
  refine ⟨η, ?_⟩
  intro a
  by_cases ha : a ∈ f_d.typeVars
  · apply BC.Value.substSymbols_congr
    intro s hs
    apply hη
    apply Finset.mem_union_right
    exact (mem_foldl_union (fun a => (σ.applyTy a).symbols) f_d.typeVars ∅ s).mpr
      (Or.inr ⟨a, ha, hs⟩)
  · simp only [hfallback a ha, BC.Value.substSymbols]

/-- Context-sensitive instantiation obtained by conjugating the existing raw
    substitution theorem; its raw-subtyping dependencies are retained. -/
theorem envSubtype_instantiateWithSymbols
    {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    {Ω Ω' : BC.Env} (ν : SymbolId → SymbolId) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed) (B : Finset String)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hbound : ∀ x, BC.TyVarForget Δ_d x → x ∈ B)
    (hvars : ∀ x, BC.TyVarForget Δ_d x →
      BC.Forgettable D Δ Γ ∅ false (σ.applyTy x))
    (hwf : ∀ x, BC.TyVarForget Δ_d x → (σ.applyTy x).WellFormed D Δ)
    (hσ : ∀ τ : BC.Value, τ.WellFormed D Δ_d → (τ.subst σ).WellFormed D Δ)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_d)
    (hc' : ∀ p ∈ Ω'.bindings, p.2.LCv [])
    (hsub : BC.EnvSubtype D Δ_d Ξ Ω Ω') :
    BC.EnvSubtype D Δ Γ (instantiateEnvWithSymbols ν σ Ω)
      (instantiateEnvWithSymbols ν σ Ω') := by
  have hw' := envSubtype_target_wellFormedV hD hw hc' hsub
  have hw₀ : ∀ p ∈ (Ω.substSymbols η.symm).bindings, p.2.WellFormedV D Δ_d := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hw q hq).substSymbols η.symm
  have hs₀ := envSubtype_renameSymbols η.symm hD hw hc' hsub
  have hs₁ := envSubtype_subst hD B hm hbound hvars hwf
    (fun p hp => (hw₀ p hp).arityOk) hs₀
  have hw₁ : ∀ p ∈ (substEnv σ (Ω.substSymbols η.symm)).bindings,
      p.2.WellFormedV D Δ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact subst_wellFormedV_of_full hD hσ q.2 (hw₀ q hq)
  have hc₁ : ∀ p ∈ (substEnv σ (Ω'.substSymbols η.symm)).bindings, p.2.LCv [] := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact (subst_wellFormedV_of_full hD hσ _ ((hw' r hr).substSymbols η.symm)).1
  have hs₂ := envSubtype_renameSymbols η hD hw₁ hc₁ hs₁
  simpa only [instantiateEnvWithSymbols_conjugate ν σ η hη] using hs₂

private theorem prepareCheckingMap_valid {F K : Finset SymbolId} (h : Disjoint K F) :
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
        have heid := congrArg BC.SymbolId.id he
        simp only [prepareCheckingMap, if_pos hs, if_neg ht] at heid
        omega
    · by_cases ht : t ∈ K
      · have hb := hbound t (Finset.mem_union_right F ht)
        have heid := congrArg BC.SymbolId.id he
        simp only [prepareCheckingMap, if_pos ht, if_neg hs] at heid
        omega
      · have heid := congrArg BC.SymbolId.id he
        simp only [prepareCheckingMap, if_neg hs, if_neg ht] at heid
        have hid : s.id = t.id := by omega
        cases s with
        | mk a =>
          cases t with
          | mk b => exact congrArg BC.SymbolId.mk hid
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
    {F K : Finset SymbolId} (hD : D.WellFormed)
    (hp : PreparedSourceNamespace F K Ω)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hc' : ∀ p ∈ Ω'.bindings, p.2.LCv [])
    (hsub : BC.EnvSubtype D Δ Γ Ω Ω') :
    ∃ ρ : SymbolId → SymbolId,
      PreparedCheckingMap F (Ω.symbols ∪ K) ρ ∧
      BC.EnvSubtype D Δ Γ (Ω.substSymbols ρ) (Ω'.substSymbols ρ) ∧
      Ω.substSymbols ρ = Ω ∧ PreparedSourceNamespace F K (Ω'.substSymbols ρ) := by
  have hρ := prepareCheckingMap_valid hp
  refine ⟨_, hρ, envSubtype_renameSymbols _ hD hw hc' hsub, ?_, ?_⟩
  · calc
      Ω.substSymbols _ = Ω.substSymbols id :=
        Ω.substSymbols_congr (fun s hs => hρ.2.1 s (Finset.mem_union_left K hs))
      _ = Ω := BC.Env.substSymbols_id Ω
  · apply Finset.disjoint_left.mpr
    intro s hs hf
    obtain hs | hs := Finset.mem_union.mp hs
    · rw [BC.Env.symbols_substSymbols] at hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact hρ.2.2 t hf
    · exact Finset.disjoint_left.mp hp (Finset.mem_union_right Ω.symbols hs) hf

theorem callee_prepared_envSubtype
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env}
    (hD : D.WellFormed) (hnd : f_d.typeVars.Nodup)
    (hlenτ : f_d.typeVars.length = τs.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ ∅ false τ)
    {ν : SymbolId → SymbolId} {F K : Finset SymbolId} {Ξ : BC.LftCtx}
    {Ω Ω' : BC.Env}
    (hν : Function.Injective ν) (hp : PreparedSourceNamespace F K Ω)
    (hs : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hcΩ' : ∀ p ∈ Ω'.bindings, p.2.LCv [])
    (he : BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω') :
    ∃ ρ : SymbolId → SymbolId,
      PreparedCheckingMap F (Ω.symbols ∪ K) ρ ∧
      BC.EnvSubtype D f_d.tyVarCtx Ξ (Ω.substSymbols ρ) (Ω'.substSymbols ρ) ∧
      BC.EnvSubtype D Δ.toBC (liftContext Γ Ξ σ.applyLft)
        (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
        (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) ∧
      PreparedSourceNamespace F K (Ω'.substSymbols ρ) := by
  obtain ⟨ρ, hρ, hr, hfix, htarget⟩ := envSubtype_prepare hD hp hwΩ hcΩ' he
  obtain ⟨η, hη⟩ := exists_callerImage_permutation saved hν hfallback
  refine ⟨ρ, hρ, hr, ?_, htarget⟩
  have hm := liftContext_source_morphism hσlft hfresh
    (fun α ha => Ξ.frozenLive (hs α ha))
  apply envSubtype_instantiateWithSymbols ν η hη hD f_d.typeVars.toFinset hm
    (type_variable_forget_support f_d)
    (callee_type_variable_forgettable hD hσty hw hl hf
      (fun _ hc => liftContext_caller_constraint hc))
    (callee_type_variable_wellFormed hσty hw)
  · intro τ hτ
    exact callee_wellFormed_subst hD hnd hlenτ.symm hσty hw hτ
  · simpa only [hfix] using hwΩ
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hcΩ' q hq).substSymbols ρ
  · exact hr

end BorrowCheck.LLBCA.Call
