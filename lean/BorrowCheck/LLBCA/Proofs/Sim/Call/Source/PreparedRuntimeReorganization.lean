module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedRuntimePrimitives
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private bindings_toBCWithSymbolicIds_wellFormed
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

private theorem map_source_relation {σ : BC.Subst} {P : BC.Ty → Prop}
    {R R' : (String × BC.Ty) → (String × BC.Ty) → Prop}
    (hmap : ∀ p q, R p q → P p.2 →
      R' (p.1, p.2.subst σ) (q.1, q.2.subst σ))
    {xs ys : List (String × BC.Ty)} (h : List.Forall₂ R xs ys)
    (ha : ∀ p ∈ xs, P p.2) :
    List.Forall₂ R' (xs.map (fun p => (p.1, p.2.subst σ)))
      (ys.map (fun p => (p.1, p.2.subst σ))) := by
  induction h with
  | nil => exact .nil
  | @cons p q xs ys hp ht ih =>
      exact .cons (hmap p q hp (ha p (List.mem_cons_self ..)))
        (ih (fun r hr => ha r (List.mem_cons_of_mem _ hr)))

def runtimeSourceValue (η θ : SymbolicId → SymbolicId) (σ : BC.Subst) (τ : BC.Ty) :
    BC.Ty := ((τ.substSymbolicIds θ).subst σ).substSymbolicIds η

def runtimeSourceEnv (η θ : SymbolicId → SymbolicId) (σ : BC.Subst) (Ω : BC.Env) :
    BC.Env := (substEnv σ (Ω.substSymbolicIds θ)).substSymbolicIds η

theorem runtimeSource_access
    {Γ Ξ : BC.LftCtx} {σ : BC.RenSubst} {Ω : BC.Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Ty} {π : BC.Path}
    (η θ : SymbolicId → SymbolicId)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft))
    (ha : BC.Env.PlaceProj Ξ Ω p k τ π) :
    BC.Env.PlaceProj (liftContext Γ Ξ σ.applyLft) (runtimeSourceEnv η θ σ Ω)
      p (substCapa σ k) (runtimeSourceValue η θ σ τ) π := by
  exact (envAccess_subst_lift hm (ha.substSymbolicIds θ)).substSymbolicIds η

theorem runtimeSource_write
    {σ : BC.Subst} {Ω Ω' : BC.Env} {τ : BC.Ty} {π : BC.Path}
    (η θ : SymbolicId → SymbolicId) (hw : BC.Env.Write Ω π τ Ω') :
    BC.Env.Write (runtimeSourceEnv η θ σ Ω) π (runtimeSourceValue η θ σ τ)
      (runtimeSourceEnv η θ σ Ω') :=
  (envWrite_subst (σ := σ) (hw.substSymbolicIds θ)).substSymbolicIds η

theorem runtimeSource_wellFormed
    {D : BC.DeclCtx} {Δ Δ_s : BC.TyVarCtx} {σ : BC.Subst}
    (η θ : SymbolicId → SymbolicId)
    (hσ : ∀ τ : BC.Ty, τ.WellFormed D Δ_s → (τ.subst σ).WellFormed D Δ)
    {Ω : BC.Env} (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s) :
    ∀ p ∈ (runtimeSourceEnv η θ σ Ω).bindings, p.2.WellFormedV D Δ := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  exact (subst_wellFormedV_of_full hσ _ ((hw s hs).substSymbolicIds θ)).substSymbolicIds η

theorem runtimeSource_lifetimes (η θ : SymbolicId → SymbolicId)
    {σ : BC.RenSubst} {ρ ρ' : Lifetime → Lifetime} (Ω : BC.Env)
    (hc : ∀ α, ρ' (σ.applyLft α) = σ.applyLft (ρ α))
    (ht : ∀ a, (σ.applyTy a).substLifetimes ρ' = σ.applyTy a) :
    (runtimeSourceEnv η θ σ Ω).substLifetimes ρ' =
      runtimeSourceEnv η θ σ (Ω.substLifetimes ρ) := by
  unfold runtimeSourceEnv
  rw [← env_substSymbolicIds_substLifetimes,
    substEnv_substLifetimes_comm hc ht, env_substSymbolicIds_substLifetimes]

theorem runtimeSource_lifetime_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx}
    {σ : BC.RenSubst} {saved E : Env} {Ω : BC.Env} {ν : SymbolicId → SymbolicId}
    (η θ : SymbolicId → SymbolicId) (S : Finset SymbolicId)
    {ρ ρ' : Lifetime → Lifetime}
    (hD : D.WellFormed)
    (hw : ∀ p ∈ (runtimeSourceEnv η θ σ Ω).bindings, p.2.WellFormedV D Δ.toBC)
    (hc : ∀ α, ρ' (σ.applyLft α) = σ.applyLft (ρ α))
    (hcaller : ∀ α ∈ Γ.live, ρ' α = α)
    (ht : ∀ a, (σ.applyTy a).substLifetimes ρ' = σ.applyTy a)
    (hi : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E)
    (hν : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen)
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hb : BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (runtimeSourceEnv η θ σ Ω))
    (hcompat : LftSubstCompat ρ' (liftContext Γ Ξ σ.applyLft))
    (hfixed : ∀ α ∈ (liftContext Γ Ξ σ.applyLft).frozen, ρ' α = α)
    (hsaved : FrameTransport saved E.outFrames) (hretained : saved.substLifetimes ρ' = saved)
    (hrt : DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) E
      ((liftContext Γ Ξ σ.applyLft).substLifetimes ρ') (E.substLifetimes ρ'))
    (hbc : BC.DirectReorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
      ((liftContext Γ Ξ σ.applyLft).substLifetimes ρ')
      ((E.toBCWithSymbolicIds ν).substLifetimes ρ')) :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
        (liftContext Γ (Ξ.substLifetimes ρ) σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ (Ω.substLifetimes ρ)) ∧
      PreparedReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) E
        (liftContext Γ (Ξ.substLifetimes ρ) σ.applyLft) Ω_a' ν S := by
  have hctx := liftContext_substLifetimes Γ Ξ σ.applyLft ρ ρ' hc hcaller
  have hfr := runtime_lifetime_framed S hi hν hf hv hcompat hfixed hsaved hretained hrt
  have hrel := hb.substLifetimes hD ρ'
    (bindings_toBCWithSymbolicIds_wellFormed hi.core.wellFormedAndLive ν) (fun p hp => (hw p hp).toL)
  rw [runtimeSource_lifetimes η θ Ω hc ht] at hrel
  rw [hctx] at hfr hbc
  exact ⟨_, .single hbc, hrel, hfr⟩

/-- The bindings of the BC image of a simulated environment are well formed. -/
theorem actual_source_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E : Env} (hi : Env.SimInvariant D Δ Γ [] E)
    (ν : SymbolicId → SymbolicId) :
    ∀ p ∈ (E.toBCWithSymbolicIds ν).bindings, p.2.WellFormedV D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := (hi.core.wellFormedAndLive.bindingsWf
    (b, v) (Env.mem_bindings_of_mem_curFrame hm)).toBC_V
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact hv.substSymbolicIds ν

theorem callee_runtime_direct
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved E : Env} {Ω Ω' : BC.Env}
    {ν₀ ν : SymbolicId → SymbolicId} {S : Finset SymbolicId}
    (η : Equiv.Perm SymbolicId) (θ : SymbolicId → SymbolicId)
    (hD : D.WellFormed)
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
    (hσ : ∀ τ : BC.Ty, τ.WellFormed D f_d.tyVarCtx → (τ.subst σ).WellFormed D Δ.toBC)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live)
    (hθ : Function.Injective θ)
    (himages : ∀ a, (σ.applyTy a).symbolicIds ⊆ S)
    (hη : NamespaceAgrees S ν₀ η)
    (havoid : ∀ s, η (θ s) ∉ S.image ν₀)
    (hν : Function.Injective ν) (hagree : NamespaceAgrees S ν₀ ν)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hi : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E)
    (hb : BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (runtimeSourceEnv η θ σ Ω))
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hsaved : FrameTransport saved E.outFrames)
    (he : BC.DirectReorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
        (liftContext Γ Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) E
        (liftContext Γ Ξ' σ.applyLft) Ω_a' ν₀ S := by
  have hm := liftContext_source_morphism hσlft hfresh
    (fun α ha => Ξ.frozenLive (hsig α ha))
  have hws := runtimeSource_wellFormed (↑η) θ hσ hwΩ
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
  have htypes : ∀ a ∈ f_d.tyVarCtx.names, (σ.applyTy a).WellFormed D Δ.toBC := by
    intro a ha
    change a ∈ f_d.typeVars at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
  have hwa := bindings_toBCWithSymbolicIds_wellFormed hi.core.wellFormedAndLive ν
  have hf₀ : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen :=
    fun α ha => liftContext_caller_frozen Γ Ξ σ.applyLft (hΓ₀ ha)
  have hθavoid : ∀ s a, θ s ∉ (σ.applyTy a).symbolicIds := by
    intro s a hs
    have hm := himages a hs
    exact havoid s (Finset.mem_image.mpr ⟨θ s, hm, (hη _ hm).symm⟩)
  have hνavoid : ∀ s, η (θ s) ∉ S.image ν := by
    intro s hs
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
    exact havoid s (Finset.mem_image.mpr ⟨t, ht, (hagree t ht).symm.trans he⟩)
  have hcondition {s : SymbolicId} {p p' : BC.Place} {π π' : BC.Path}
      {τ τ' : BC.Ty} {Ω' : BC.Env} (b : Bool)
      (hg : BC.Env.PlaceProj Ξ Ω p .immut (.symbolic s (.val (.bool b))) π)
      (ha : BC.Env.PlaceProj Ξ Ω p' .mut τ π')
      (hc : BC.Compat D τ τ') (hl' : τ'.ValidLifetimes Ξ)
      (hw' : τ'.WellFormed D f_d.tyVarCtx)
      (hwrite : BC.Env.Write Ω π'
        (if b then .ifThenElse s τ τ' else .ifThenElse s τ' τ) Ω') :
      ∃ Ω_a',
        BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
          (liftContext Γ Ξ σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
        PreparedReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) E
          (liftContext Γ Ξ σ.applyLft) Ω_a' ν₀ S := by
    have hτw := envAccess_wellFormed hwΩ ha
    have hraw := (compat_subst_of_closed (σ := σ) hD hcl (hw'.substSymbolicIds θ).arityOk
      (hc.substSymbolicIdsRec hτw.toL hw'.toL hτw.1.toLCv (BC.Ty.ClosedIn.toLCv hw'.closed)
        θ).symm).symm
    have htw := subst_wellFormedV_of_full hσ _ (hτw.substSymbolicIds θ)
    have htw' := hσ _ (hw'.substSymbolicIds θ)
    have hc' := hraw.substSymbolicIdsRec htw.toL htw'.toL htw.1.toLCv
      (BC.Ty.ClosedIn.toLCv htw'.closed) (↑η)
    have hl'θ := (allValidLifetimes_substSymbolicIds θ Ξ τ').mpr hl'
    have hlift := callee_allValid_subst hσty hfallback hcl hl hl'θ
    have hl'' := (allValidLifetimes_substSymbolicIds η _ _).mpr hlift
    have hg' := runtimeSource_access (↑η) θ hm hg
    have ha' := runtimeSource_access (↑η) θ hm ha
    simp only [runtimeSourceValue, BC.Ty.substSymbolicIds, BC.Ty.subst, substCapa] at hg'
    simp only [substCapa] at ha'
    obtain ⟨guard, hga, hguard⟩ := hb.access hg'
    obtain rfl := hguard.eq_of_symbolic_right
    obtain ⟨v, haa, hτ⟩ := hb.access ha'
    have hcv := (hτ.compatV hD (envAccess_wellFormedL hwa haa)
      (htw.substSymbolicIds (↑η))).trans hc'
    have hwB := runtimeSource_write (σ := σ) (↑η) θ hwrite
    have hvalue : runtimeSourceValue η θ σ
        (if b then .ifThenElse s τ τ' else .ifThenElse s τ' τ) =
        (if b then .ifThenElse (η (θ s)) (runtimeSourceValue η θ σ τ)
          (runtimeSourceValue η θ σ τ') else
          .ifThenElse (η (θ s)) (runtimeSourceValue η θ σ τ') (runtimeSourceValue η θ σ τ)) := by
      cases b with
      | false | true => simp [runtimeSourceValue, BC.Ty.substSymbolicIds, BC.Ty.subst]
    rw [hvalue] at hwB
    have hrel : BC.Ty.LayoutEquivalent D
        (if b then .ifThenElse (η (θ s)) v (runtimeSourceValue η θ σ τ') else
          .ifThenElse (η (θ s)) (runtimeSourceValue η θ σ τ') v)
        (if b then .ifThenElse (η (θ s)) (runtimeSourceValue η θ σ τ)
          (runtimeSourceValue η θ σ τ') else
          .ifThenElse (η (θ s)) (runtimeSourceValue η θ σ τ') (runtimeSourceValue η θ σ τ)) := by
      cases b with
      | false => exact .ifThenElse rfl rfl (.refl rfl) hτ
      | true => exact .ifThenElse rfl rfl hτ (.refl rfl)
    obtain ⟨E_a, hwrite', hb'⟩ := hb.write hrel hwB
    refine ⟨E_a, ?_, hb', (runtime_conditional_framed S b hi hν hv
      hga haa hcv hl'' (htw'.substSymbolicIds (↑η)) hwrite').rebase hagree⟩
    cases b with
    | false => exact .single (.addIfThenElseFalse hga haa hcv hl''
        (htw'.substSymbolicIds (↑η)) hwrite' rfl)
    | true => exact .single (.addIfThenElseTrue hga haa hcv hl''
        (htw'.substSymbolicIds (↑η)) hwrite' rfl)
  cases he with
  | @freshSymbolic s p π l hnew ha hwrite hΓ =>
      subst Ξ'
      have hnewθ : θ s ∉ (Ω.substSymbolicIds θ).symbolicIds := by
        rw [BC.Env.symbolicIds_substSymbolicIds]
        intro hs
        obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
        exact hnew (hθ he ▸ ht)
      have hnewraw := env_subst_avoids (hθavoid s) hnewθ
      have hnew' : η (θ s) ∉ (runtimeSourceEnv η θ σ Ω).symbolicIds := by
        rw [runtimeSourceEnv, BC.Env.symbolicIds_substSymbolicIds]
        intro hs
        obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
        exact hnewraw (η.injective he ▸ ht)
      have ha' := runtimeSource_access (↑η) θ hm ha
      simp only [runtimeSourceValue, BC.Ty.substSymbolicIds, BC.Ty.subst, substCapa] at ha'
      obtain ⟨v, haa, hrel⟩ := hb.access ha'
      obtain rfl := hrel.eq_of_lit_right
      have hw' := runtimeSource_write (σ := σ) (↑η) θ hwrite
      simp only [runtimeSourceValue, BC.Ty.substSymbolicIds, BC.Ty.subst] at hw'
      obtain ⟨E_a, hwrite', hb'⟩ := hb.write (.refl rfl) hw'
      have hfresh' := hb.symbolicIds ▸ hnew'
      exact ⟨E_a, .single (.freshSymbolic hfresh' haa hwrite' rfl), hb',
        (runtime_fresh_framed hi hν hv haa hfresh' (hνavoid s) hwrite').rebase hagree⟩
  | addIfThenElseTrue hg ha hc hl' hw' hwrite hΓ =>
      subst Ξ'
      exact hcondition true hg ha hc hl' hw' hwrite
  | addIfThenElseFalse hg ha hc hl' hw' hwrite hΓ =>
      subst Ξ'
      exact hcondition false hg ha hc hl' hw' hwrite
  | subtype hΓ hs hvalid =>
      subst Ξ'
      have hwθ := env_wellFormed_substSymbolicIds θ hwΩ
      have hsθ := envSubtype_renameSymbolicIds θ hD hwΩ hs
      have hsraw := envSubtype_subst hD f_d.typeVars.toFinset hm
        (type_variable_forget_support f_d) (type_variable_names_support f_d)
        (callee_type_variable_forgettable hD hσty hw hl hf
          (fun _ hc => liftContext_caller_constraint hc))
        (callee_type_variable_wellFormed hσty hw) htypes
        (fun p hp => (hwθ p hp).toWF) hsθ
      have hsB := envSubtype_renameSymbolicIds (↑η) hD (env_wellFormed_subst hσ hwθ) hsraw
      have hvalidB : BC.Env.ValidLifetimes (liftContext Γ Ξ σ.applyLft)
          (runtimeSourceEnv η θ σ Ω') := by
        intro x τ hp
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
        exact (allValidLifetimes_substSymbolicIds η _ _).mpr
          (callee_allValid_subst hσty hfallback hcl hl
            ((allValidLifetimes_substSymbolicIds θ _ _).mpr (hvalid t.1 t.2 ht)))
      have hsactual := hb.subtype_leftV hD (actual_source_wellFormed hi ν) hws hsB
      exact ⟨runtimeSourceEnv η θ σ Ω', .single (.subtype rfl hsactual hvalidB), .refl _,
        (runtime_subtype_framed S hi hν hv hsactual hvalidB).rebase hagree⟩
  | equiv hle hge hΩ =>
      subst Ω'
      have hle' := liftContext_le hσlft hfresh
        (fun α ha => hle.1 α (Ξ.frozenLive (hsig α ha))) hle
      have hge' := liftContext_le hσlft hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hge
      exact ⟨_, .single (.equiv hle' hge' rfl), hb,
        E, ν, .single (.equiv hle' hge' rfl), hi.equiv hle' hge',
        hν, hagree, rfl, hv, .refl _⟩
  | freshLifetime hnew hΓ hΩ =>
      subst Ξ'; subst Ω'
      rename_i α
      have hn : ¬ BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft α) :=
        fun h => hnew.1 ((liftContext_source_live_iff hσlft hfresh
          (fun β hb => Ξ.frozenLive (hsig β hb)) α).mp h)
      have hnew' : (liftContext Γ Ξ σ.applyLft).fresh (σ.applyLft α) := by
        refine ⟨hn, fun hf => hn ((liftContext Γ Ξ σ.applyLft).frozenLive hf), ?_⟩
        intro c hc
        have hc' := (liftContext Γ Ξ σ.applyLft).liveValid c hc
        exact ⟨fun he => hn (he ▸ hc'.1), fun he => hn (he ▸ hc'.2)⟩
      rw [liftContext_addLive]
      exact ⟨_, .single (.freshLifetime hnew' rfl rfl), hb,
        E, ν, .single (.freshLifetime hnew' rfl rfl), hi.addLive hnew',
        hν, hagree, rfl, hv, .refl _⟩
  | addConstraint ha hb' hΓ hΩ =>
      subst Ξ'; subst Ω'
      rename_i α β
      have ha' : BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft α) :=
        (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)
      have hb'' : BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft β) :=
        (liftContext_live _ _ _ _).mpr (Or.inr ⟨β, hb', rfl⟩)
      have hcontext : liftContext Γ (Ξ.addConstraint ⟨α, β⟩) σ.applyLft =
          (liftContext Γ Ξ σ.applyLft).addConstraint ⟨σ.applyLft α, σ.applyLft β⟩ := by
        apply BC.LftCtx.ext
        · rfl
        · rfl
        · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.addConstraint,
            BC.LftConstraint.substLifetimes]
      have hi_same : Env.SimInvariant D Δ
          ((liftContext Γ Ξ σ.applyLft).addConstraint ⟨σ.applyLft α, σ.applyLft β⟩)
          [] E := by
        let Γ_l := liftContext Γ Ξ σ.applyLft
        let Γ' := Γ_l.addConstraint ⟨σ.applyLft α, σ.applyLft β⟩
        have hctx : BC.Ctx.Le Γ_l Γ' := BC.Ctx.Le.addConstraint ⟨_, _⟩
        have hfctx : BC.Ctx.Le Γ_l.frozenOnly Γ'.frozenOnly := by
          constructor
          · intro c hc
            obtain ⟨hs, hl, ho⟩ := BC.LftCtx.mem_constraints_frozenOnly.mp hc
            exact .assum (BC.LftCtx.mem_constraints_frozenOnly.mpr ⟨hs, hl, hctx.lftLe ho⟩)
          · intro γ hn
            exact .dead rfl hn
        have hdead : ∀ γ, BC.LftDead Γ' γ → BC.LftDead Γ_l γ := by
          intro γ hd
          cases hd with
          | emptyDead h => exact .emptyDead h
          | dead h hn => exact .dead h hn
        exact hi.mono hctx (fun _ h => h) (fun _ hd => hdead _ hd) (fun _ h => h)
          (fun ht => BC.Ty.AllFrozen.mono (Γ := Γ_l) (fun _ h => h)
            (hi.core.wellFormedAndLive.tyVarsWf.frozen ht))
          (fun hc => by
            obtain ⟨τ, ht, hf⟩ := hi.core.wellFormedAndLive.tyVarsWf.forget hc
            exact ⟨τ, ht, hf.mono hfctx⟩)
      rw [hcontext]
      exact ⟨_, .single (.addConstraint ha' hb'' rfl rfl), hb,
        E, ν, .single (.addConstraint ha' hb'' rfl rfl), hi_same,
        hν, hagree, rfl, hv, .refl _⟩
  | @collapseLifetimes ρ α β hmap heq hnot hfixed hΓ hΩ =>
      subst Ξ'; subst Ω'
      have ha : α ∉ f_d.lifetimes := fun h => hnot (hsig α h)
      let ρ' : Lifetime → Lifetime := fun γ =>
        if γ = σ.applyLft α then σ.applyLft β else γ
      have hcomm : ∀ γ, ρ' (σ.applyLft γ) = σ.applyLft (ρ γ) := by
        intro γ
        by_cases he : γ = α
        · subst γ
          simp only [ρ', if_pos rfl, hmap]
        · have hn : σ.applyLft γ ≠ σ.applyLft α :=
            fun h => he (off_signature_subst_unique hσlft hfresh ha h)
          simp only [ρ', if_neg hn, hfixed γ he]
      have hcaller : ∀ γ ∈ Γ.live, ρ' γ = γ := by
        intro γ hγ
        have hn : γ ≠ σ.applyLft α := fun h => (hfresh.2 α ha).1 (h ▸ hγ)
        exact if_neg hn
      have hargs : ∀ τ ∈ τs, ∀ γ ∈ τ.fullLifetimes, ρ' γ = γ := by
        intro τ hτ γ hγ
        have hn : γ ≠ σ.applyLft α := fun h => (hfull α ha).1 τ hτ (h ▸ hγ)
        exact if_neg hn
      have hnot' : σ.applyLft α ∉ (liftContext Γ Ξ σ.applyLft).frozen := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · exact (hfresh.2 α ha).1 h
        · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.mp h
          exact hnot ((off_signature_subst_unique hσlft hfresh ha he) ▸ hγ)
      have hmap' : ρ' (σ.applyLft α) = σ.applyLft β := by simp only [ρ', if_pos rfl]
      have hfix' : ∀ γ ≠ σ.applyLft α, ρ' γ = γ := fun γ hn => if_neg hn
      have hfixFrozen : ∀ γ ∈ (liftContext Γ Ξ σ.applyLft).frozen, ρ' γ = γ :=
        fun γ hγ => hfix' γ (fun he => hnot' (he ▸ hγ))
      have heq' : BC.LftEq (liftContext Γ Ξ σ.applyLft)
          (some (σ.applyLft α)) (some (σ.applyLft β)) :=
        ⟨hm.le heq.1, hm.le heq.2⟩
      obtain ⟨E_a, hbc, hrel, hrt⟩ :=
        runtimeSource_lifetime_step (↑η) θ S hD hws hcomm hcaller
          (typeVariables_rename_fixed hσty hfallback hargs) hi hν hf₀ hv hb
          (LftSubstCompat.of_collapse hmap' heq' hfix') hfixFrozen hsaved
          (collapse_lift_fixes_caller hfull ha)
          (.collapseLifetimes hmap' heq' hnot' hfix' rfl rfl)
          (.collapseLifetimes hmap' heq' hnot' hfix' rfl rfl)
      exact ⟨E_a, hbc, hrel, hrt.rebase hagree⟩
  | @substLifetimes ρ hinj hfixed hΓ hΩ =>
      subst Ξ'; subst Ω'
      obtain ⟨ρ', hinj', hcomm, hcaller, hargs, hretained⟩ :=
        exists_renaming_lift_framed hσlft hfresh hfull hinj
          (fun α ha => hfixed α (hsig α ha))
      have hfixLift : ∀ α ∈ (liftContext Γ Ξ σ.applyLft).frozen, ρ' α = α := by
        intro α ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact hcaller α ha
        · obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp ha
          rw [hcomm β, hfixed β hb]
      obtain ⟨E_a, hbc, hrel, hrt⟩ :=
        runtimeSource_lifetime_step (↑η) θ S hD hws hcomm hcaller
          (typeVariables_rename_fixed hσty hfallback hargs) hi hν hf₀ hv hb
          (LftSubstCompat.of_injective hinj') hfixLift hsaved hretained
          (.substLifetimes hinj' hfixLift rfl rfl) (.substLifetimes hinj' hfixLift rfl rfl)
      exact ⟨E_a, hbc, hrel, hrt.rebase hagree⟩
  | endLifetimes hg hend hfinish hΓ =>
      subst Ξ'
      rename_i Alpha
      have hwθ := env_wellFormed_substSymbolicIds θ hwΩ
      have hgroup := liftContext_noOutliveFrozen hσlft hfresh hsig hg
      have hendθ := hend.substSymbolicIdsRec hD (fun p hp => (hwΩ p hp).toL)
        (fun p hp => (hwΩ p hp).1) θ
      have hendraw : BC.Env.Endable D Δ.toBC
          ((liftContext Γ Ξ σ.applyLft).kill (Alpha.image σ.applyLft))
          (substEnv σ (Ω.substSymbolicIds θ)) := by
        intro x τ hp
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
        exact callee_endable_subst hD hσlft hσty hfallback hfresh hsig hg
          hw hl heargs hf (hwθ q hq).toLayout (hendθ q.1 q.2 hq)
      have hfinishθ := hfinish.substSymbolicIds θ
      have hfinishraw : BC.Env.EndLifetimes D
          ((liftContext Γ Ξ σ.applyLft).kill (Alpha.image σ.applyLft))
          (substEnv σ (Ω.substSymbolicIds θ)) (substEnv σ (Ω'.substSymbolicIds θ)) := by
        exact map_source_relation
          (P := fun v => v.ArityOk D ∧ v.WellFormedLayout D f_d.tyVarCtx)
          (fun _ _ hs ha => ⟨hs.1,
            callee_endLifetimes_subst hD hσlft hσty hfallback hfresh hsig hg hw hl hcl _ hZ
              ha.1 ha.2 hs.2⟩)
          hfinishθ (fun p hp => ⟨(hwθ p hp).arityOk, (hwθ p hp).toLayout⟩)
      have hendB := hendraw.substSymbolicIdsRec hD
        (fun p hp => (env_wellFormed_subst hσ hwθ p hp).toL)
        (fun p hp => (env_wellFormed_subst hσ hwθ p hp).1) (↑η)
      have hfinishB := hfinishraw.substSymbolicIds (↑η)
      have hendactual := hb.symm.endable hD hws (actual_source_wellFormed hi ν) hendB
      have hfinishactual := hb.endLifetimes_left hfinishB
      have hrt := runtime_end_framed S hi hν hf₀ hv hgroup hendactual hfinishactual
      have hbc : BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
          ((liftContext Γ Ξ σ.applyLft).endLifetimes (Alpha.image σ.applyLft))
          (runtimeSourceEnv η θ σ Ω') :=
        .single (.endLifetimes hgroup hendactual hfinishactual rfl)
      have hresult := And.intro hbc (And.intro (BC.Env.LayoutEquivalent.refl (D := D)
        (runtimeSourceEnv η θ σ Ω')) (hrt.rebase hagree))
      rw [← liftContext_killSet hσlft hfresh hsig hg]
      exact ⟨_, hresult⟩

end BorrowCheck.LLBCA.Call
