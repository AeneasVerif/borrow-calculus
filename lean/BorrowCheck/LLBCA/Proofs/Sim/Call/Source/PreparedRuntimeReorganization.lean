module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedRuntimePrimitives
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private bindings_toBCWithSymbols_wellFormed
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

private theorem map_source_relation {D : BC.DeclCtx} {σ : BC.Subst}
    {R R' : (String × BC.Value) → (String × BC.Value) → Prop}
    (hmap : ∀ p q, R p q → p.2.ArityOk D →
      R' (p.1, p.2.subst σ) (q.1, q.2.subst σ))
    {xs ys : List (String × BC.Value)} (h : List.Forall₂ R xs ys)
    (ha : ∀ p ∈ xs, p.2.ArityOk D) :
    List.Forall₂ R' (xs.map (fun p => (p.1, p.2.subst σ)))
      (ys.map (fun p => (p.1, p.2.subst σ))) := by
  induction h with
  | nil => exact .nil
  | @cons p q xs ys hp ht ih =>
      exact .cons (hmap p q hp (ha p (List.mem_cons_self ..)))
        (ih (fun r hr => ha r (List.mem_cons_of_mem _ hr)))

def runtimeSourceValue (η θ : SymbolId → SymbolId) (σ : BC.Subst) (τ : BC.Value) :
    BC.Value := ((τ.substSymbols θ).subst σ).substSymbols η

def runtimeSourceEnv (η θ : SymbolId → SymbolId) (σ : BC.Subst) (Ω : BC.Env) :
    BC.Env := (substEnv σ (Ω.substSymbols θ)).substSymbols η

theorem runtimeSource_access
    {Γ Ξ : BC.LftCtx} {σ : BC.Subst} {Ω : BC.Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (η θ : SymbolId → SymbolId)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft))
    (ha : BC.EnvAccess Ξ Ω p k τ π) :
    BC.EnvAccess (liftContext Γ Ξ σ.applyLft) (runtimeSourceEnv η θ σ Ω)
      p (substCapa σ k) (runtimeSourceValue η θ σ τ) π := by
  exact (envAccess_subst_lift hm (ha.substSymbols θ)).substSymbols η

theorem runtimeSource_write
    {σ : BC.Subst} {Ω Ω' : BC.Env} {τ : BC.Value} {π : BC.Path}
    (η θ : SymbolId → SymbolId) (hw : BC.EnvWrite Ω π τ Ω') :
    BC.EnvWrite (runtimeSourceEnv η θ σ Ω) π (runtimeSourceValue η θ σ τ)
      (runtimeSourceEnv η θ σ Ω') :=
  (envWrite_subst (σ := σ) (hw.substSymbols θ)).substSymbols η

theorem runtimeSource_wellFormed
    {D : BC.DeclCtx} {Δ Δ_s : BC.TyVarCtx} {σ : BC.Subst}
    (η θ : SymbolId → SymbolId)
    (hσ : ∀ τ : BC.Value, τ.WellFormed D Δ_s → (τ.subst σ).WellFormed D Δ)
    {Ω : BC.Env} (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s) :
    ∀ p ∈ (runtimeSourceEnv η θ σ Ω).bindings, p.2.WellFormedV D Δ := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  exact (subst_wellFormedV_of_full hσ _ ((hw s hs).substSymbols θ)).substSymbols η

theorem runtimeSource_lifetimes (η θ : SymbolId → SymbolId)
    {σ : BC.Subst} {ρ ρ' : Lifetime → Lifetime} (Ω : BC.Env)
    (hc : ∀ α, ρ' (σ.applyLft α) = σ.applyLft (ρ α))
    (ht : ∀ a, (σ.applyTy a).substLifetimes ρ' = σ.applyTy a) :
    (runtimeSourceEnv η θ σ Ω).substLifetimes ρ' =
      runtimeSourceEnv η θ σ (Ω.substLifetimes ρ) := by
  unfold runtimeSourceEnv
  rw [← env_substSymbols_substLifetimes,
    substEnv_substLifetimes_comm hc ht, env_substSymbols_substLifetimes]

theorem runtimeSource_lifetime_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx} {Ξ : BC.LftCtx}
    {σ : BC.Subst} {saved E : Env} {Ω : BC.Env} {ν : SymbolId → SymbolId}
    (η θ : SymbolId → SymbolId) (S : Finset SymbolId)
    {ρ ρ' : Lifetime → Lifetime}
    (hD : D.WellFormed)
    (hw : ∀ p ∈ (runtimeSourceEnv η θ σ Ω).bindings, p.2.WellFormedV D Δ.toBC)
    (hc : ∀ α, ρ' (σ.applyLft α) = σ.applyLft (ρ α))
    (hcaller : ∀ α ∈ Γ.live, ρ' α = α)
    (ht : ∀ a, (σ.applyTy a).substLifetimes ρ' = σ.applyTy a)
    (hΓh : Γ.hidden ⊆ Γ.live)
    (hi : Env.SimInvariant D Δ (Γ.lift Ξ σ.applyLft) [] E)
    (hν : Function.Injective ν)
    (hf : Γ₀.hiddenFrozen.frozen ⊆ (Γ.lift Ξ σ.applyLft).hiddenFrozen.frozen)
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hb : BC.Env.LayoutEquivalent D (E.toBCWithSymbols ν) (runtimeSourceEnv η θ σ Ω))
    (hcompat : LftSubstCompat ρ' (liftContext Γ Ξ σ.applyLft))
    (hfixed : ∀ α ∈ (liftContext Γ Ξ σ.applyLft).frozen, ρ' α = α)
    (hρhid : ∀ a b, ρ' a = ρ' b → a ∈ Γ.hidden → a = b)
    (hsaved : FrameTransport saved E.outFrames) (hretained : saved.substLifetimes ρ' = saved)
    (hrt : DirectReorg D Δ (Γ.lift Ξ σ.applyLft) E
      (LftCtx.substLifetimes ρ' (Γ.lift Ξ σ.applyLft)) (E.substLifetimes ρ'))
    (hbc : BC.DirectReorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbols ν)
      ((liftContext Γ Ξ σ.applyLft).substLifetimes ρ')
      ((E.toBCWithSymbols ν).substLifetimes ρ')) :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbols ν)
        (liftContext Γ (Ξ.substLifetimes ρ) σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ (Ω.substLifetimes ρ)) ∧
      PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
        (Γ.lift (Ξ.substLifetimes ρ) σ.applyLft) Ω_a' ν S := by
  have hctx := liftContext_substLifetimes Γ Ξ σ.applyLft ρ ρ' hc hcaller
  have hctxα := lift_substLifetimes (Γ := Γ) (Ξ := Ξ) hc hcaller hΓh
  have hfr := runtime_lifetime_framed S hi hν hf hv hcompat hfixed
    (fun α ha => hcaller α (hΓh ha)) hρhid hsaved hretained hrt
  have hrel := hb.substLifetimes hD ρ'
    (bindings_toBCWithSymbols_wellFormed hi.core.wellFormedAndLive ν) (fun p hp => (hw p hp).toL)
  rw [runtimeSource_lifetimes η θ Ω hc ht] at hrel
  rw [hctxα] at hfr
  rw [hctx] at hbc
  exact ⟨_, .single hbc, hrel, hfr⟩

/-- The bindings of the BC image of a simulated environment are well formed. -/
theorem actual_source_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {E : Env} (hi : Env.SimInvariant D Δ Γ [] E)
    (ν : SymbolId → SymbolId) :
    ∀ p ∈ (E.toBCWithSymbols ν).bindings, p.2.WellFormedV D Δ.toBC := by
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
      exact hv.substSymbols ν

theorem callee_runtime_direct
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx} {Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved E : Env} {Ω Ω' : BC.Env}
    {ν₀ ν : SymbolId → SymbolId} {S : Finset SymbolId}
    (η : Equiv.Perm SymbolId) (θ : SymbolId → SymbolId)
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ ∅ false τ)
    (hσ : ∀ τ : BC.Value, τ.WellFormed D f_d.tyVarCtx → (τ.subst σ).WellFormed D Δ.toBC)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live) (hΓ₀h : Γ₀.hidden ⊆ Γ.live) (hΓh : Γ.hidden ⊆ Γ.live)
    (hσhid : ∀ α, σ.applyLft α ∉ Γ.hidden)
    (hθ : Function.Injective θ)
    (himages : ∀ a, (σ.applyTy a).symbols ⊆ S)
    (hη : NamespaceAgrees S ν₀ η)
    (havoid : ∀ s, η (θ s) ∉ S.image ν₀)
    (hν : Function.Injective ν) (hagree : NamespaceAgrees S ν₀ ν)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hi : Env.SimInvariant D Δ (Γ.lift Ξ σ.applyLft) [] E)
    (hb : BC.Env.LayoutEquivalent D (E.toBCWithSymbols ν) (runtimeSourceEnv η θ σ Ω))
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hsaved : FrameTransport saved E.outFrames)
    (he : BC.DirectReorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbols ν)
        (liftContext Γ Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
        (Γ.lift Ξ' σ.applyLft) Ω_a' ν₀ S := by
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
  have hZ : ∀ a, (σ.ty a).allLifetimes ⊆ BC.Values.allLifetimes τs := by
    intro a x hx
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_,
        List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)), hx⟩)
    · have : σ.ty a = .var a := hfallback a ha
      rw [this] at hx
      simp [BC.Value.allLifetimes] at hx
  have htypes : ∀ a ∈ f_d.tyVarCtx.names, (σ.applyTy a).WellFormed D Δ.toBC := by
    intro a ha
    change a ∈ f_d.typeVars at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
  have hwa := bindings_toBCWithSymbols_wellFormed hi.core.wellFormedAndLive ν
  have hf₀ : Γ₀.hiddenFrozen.frozen ⊆ (Γ.lift Ξ σ.applyLft).hiddenFrozen.frozen :=
    lift_hiddenFrozen hΓ₀ hΓ₀h
  have hΓc : ∀ a b, (⟨a, b⟩ : BC.LftConstraint) ∈ Γ.constraints →
      a ∉ Γ.hidden ∧ b ∉ Γ.hidden := fun a b hc =>
    hi.core.hiddenWf.1.2.2 a b (Finset.mem_union_left _ hc)
  have hliftc : ∀ {Ξ₁ : BC.LftCtx} a b,
      (⟨a, b⟩ : BC.LftConstraint) ∈ (Γ.lift Ξ₁ σ.applyLft).constraints →
      a ∉ (Γ.lift Ξ₁ σ.applyLft).hidden ∧ b ∉ (Γ.lift Ξ₁ σ.applyLft).hidden := by
    intro Ξ₁ a b hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact hΓc a b hc
    · obtain ⟨c, -, he⟩ := Finset.mem_image.mp hc
      simp only [BC.LftConstraint.substLifetimes, BC.LftConstraint.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hσhid _, hσhid _⟩
  have hθavoid : ∀ s a, θ s ∉ (σ.applyTy a).symbols := by
    intro s a hs
    have hm := himages a hs
    exact havoid s (Finset.mem_image.mpr ⟨θ s, hm, (hη _ hm).symm⟩)
  have hνavoid : ∀ s, η (θ s) ∉ S.image ν := by
    intro s hs
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
    exact havoid s (Finset.mem_image.mpr ⟨t, ht, (hagree t ht).symm.trans he⟩)
  have hcondition {s : SymbolId} {p p' : BC.Place} {π π' : BC.Path}
      {τ τ' : BC.Value} {Ω' : BC.Env} (b : Bool)
      (hg : BC.EnvAccess Ξ Ω p .immut (.symbolic s (.val (.bool b))) π)
      (ha : BC.EnvAccess Ξ Ω p' .mut τ π')
      (hc : BC.Compat D τ τ') (hl' : τ'.AllValidLifetimes Ξ)
      (hw' : τ'.WellFormed D f_d.tyVarCtx)
      (hwrite : BC.EnvWrite Ω π'
        (if b then .ifThenElse s τ τ' else .ifThenElse s τ' τ) Ω') :
      ∃ Ω_a',
        BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbols ν)
          (liftContext Γ Ξ σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
        PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
          (Γ.lift Ξ σ.applyLft) Ω_a' ν₀ S := by
    have hτw := envAccess_wellFormed hwΩ ha
    have hraw := (compat_subst_of_closed (σ := σ) hD hcl (hw'.substSymbols θ).arityOk
      (hc.substSymbolsRec hτw.toL hw'.toL hτw.1.toLCv (BC.Value.ClosedIn.toLCv hw'.closed)
        θ).symm).symm
    have htw := subst_wellFormedV_of_full hσ _ (hτw.substSymbols θ)
    have htw' := hσ _ (hw'.substSymbols θ)
    have hc' := hraw.substSymbolsRec htw.toL htw'.toL htw.1.toLCv
      (BC.Value.ClosedIn.toLCv htw'.closed) (↑η)
    have hl'θ := (allValidLifetimes_substSymbols θ Ξ τ').mpr hl'
    have hlift := callee_allValid_subst hσty hfallback hcl hl hl'θ
    have hl'' := (allValidLifetimes_substSymbols η _ _).mpr hlift
    have hg' := runtimeSource_access (↑η) θ hm hg
    have ha' := runtimeSource_access (↑η) θ hm ha
    simp only [runtimeSourceValue, BC.Value.substSymbols, BC.Value.subst, substCapa] at hg'
    simp only [substCapa] at ha'
    obtain ⟨guard, hga, hguard⟩ := hb.access hg'
    obtain rfl := hguard.eq_of_symbolic_right
    obtain ⟨v, haa, hτ⟩ := hb.access ha'
    have hcv := (hτ.compatV hD (envAccess_wellFormedL hwa haa)
      (htw.substSymbols (↑η))).trans hc'
    have hwB := runtimeSource_write (σ := σ) (↑η) θ hwrite
    have hvalue : runtimeSourceValue η θ σ
        (if b then .ifThenElse s τ τ' else .ifThenElse s τ' τ) =
        (if b then .ifThenElse (η (θ s)) (runtimeSourceValue η θ σ τ)
          (runtimeSourceValue η θ σ τ') else
          .ifThenElse (η (θ s)) (runtimeSourceValue η θ σ τ') (runtimeSourceValue η θ σ τ)) := by
      cases b with
      | false | true => simp [runtimeSourceValue, BC.Value.substSymbols, BC.Value.subst]
    rw [hvalue] at hwB
    have hrel : BC.Value.LayoutEquivalent D
        (if b then .ifThenElse (η (θ s)) v (runtimeSourceValue η θ σ τ') else
          .ifThenElse (η (θ s)) (runtimeSourceValue η θ σ τ') v)
        (if b then .ifThenElse (η (θ s)) (runtimeSourceValue η θ σ τ)
          (runtimeSourceValue η θ σ τ') else
          .ifThenElse (η (θ s)) (runtimeSourceValue η θ σ τ') (runtimeSourceValue η θ σ τ)) := by
      cases b with
      | false => exact .ifThenElse rfl rfl (.refl rfl) hτ
      | true => exact .ifThenElse rfl rfl hτ (.refl rfl)
    obtain ⟨E_a, hwrite', hb'⟩ := hb.write hrel hwB
    have hEH : BCEnvAvoids (Γ.lift Ξ σ.applyLft).hidden E_a := by
      have hH : Γ.hidden = ∅ := by
        rw [← Finset.subset_empty]
        intro x hx
        have hm : x ∈ (Γ.lift Ξ σ.applyLft).hidden ∩ (Γ.lift Ξ σ.applyLft).frozen :=
          Finset.mem_inter.mpr ⟨hx, liftContext_caller_frozen Γ Ξ σ.applyLft (hΓh hx)⟩
        rw [hi.hiddenCtxWf.2.1] at hm
        exact hm
      intro q _ z hz
      change z ∈ Γ.hidden at hz
      rw [hH] at hz
      exact absurd hz (Finset.notMem_empty z)
    refine ⟨E_a, ?_, hb', (runtime_conditional_framed S b hi hν hv
      hga haa hcv hl'' (htw'.substSymbols (↑η)) hwrite' hEH).rebase hagree⟩
    cases b with
    | false => exact .single (.addIfThenElseFalse hga haa hcv hl''
        (htw'.substSymbols (↑η)) hwrite' rfl)
    | true => exact .single (.addIfThenElseTrue hga haa hcv hl''
        (htw'.substSymbols (↑η)) hwrite' rfl)
  cases he with
  | @freshSymbolic s p π l hnew ha hwrite hΓ =>
      subst Ξ'
      have hnewθ : θ s ∉ (Ω.substSymbols θ).symbols := by
        rw [BC.Env.symbols_substSymbols]
        intro hs
        obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
        exact hnew (hθ he ▸ ht)
      have hnewraw := env_subst_avoids (hθavoid s) hnewθ
      have hnew' : η (θ s) ∉ (runtimeSourceEnv η θ σ Ω).symbols := by
        rw [runtimeSourceEnv, BC.Env.symbols_substSymbols]
        intro hs
        obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
        exact hnewraw (η.injective he ▸ ht)
      have ha' := runtimeSource_access (↑η) θ hm ha
      simp only [runtimeSourceValue, BC.Value.substSymbols, BC.Value.subst, substCapa] at ha'
      obtain ⟨v, haa, hrel⟩ := hb.access ha'
      obtain rfl := hrel.eq_of_lit_right
      have hw' := runtimeSource_write (σ := σ) (↑η) θ hwrite
      simp only [runtimeSourceValue, BC.Value.substSymbols, BC.Value.subst] at hw'
      obtain ⟨E_a, hwrite', hb'⟩ := hb.write (.refl rfl) hw'
      have hfresh' := hb.symbols ▸ hnew'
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
      have hwθ := env_wellFormed_substSymbols θ hwΩ
      have hsθ := envSubtype_renameSymbols θ hD hwΩ hs
      have hsraw := envSubtype_subst hD f_d.typeVars.toFinset hm
        (type_variable_forget_support f_d) (type_variable_names_support f_d)
        (callee_type_variable_forgettable hD hσty hw hl hf
          (fun _ hc => liftContext_caller_constraint hc))
        (callee_type_variable_wellFormed hσty hw) htypes
        (fun p hp => (hwθ p hp).toWF) hsθ
      have hsB := envSubtype_renameSymbols (↑η) hD (env_wellFormed_subst hσ hwθ) hsraw
      have hvalidB : BC.Env.AllValidLifetimes (liftContext Γ Ξ σ.applyLft)
          (runtimeSourceEnv η θ σ Ω') := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        exact (allValidLifetimes_substSymbols η _ _).mpr
          (callee_allValid_subst hσty hfallback hcl hl
            ((allValidLifetimes_substSymbols θ _ _).mpr (hvalid t ht)))
      have hsactual := hb.subtype_leftV hD (actual_source_wellFormed hi ν) hws hsB
      exact ⟨runtimeSourceEnv η θ σ Ω', .single (.subtype rfl hsactual hvalidB), .refl _,
        (runtime_subtype_framed S hi hν hv hsactual hvalidB).rebase hagree⟩
  | subtypeExists =>
      -- TODO(selfref): O8 a callee's BC Reorg-Subtype-Exists step (hiding callee lifetimes `Α`, revealing `Β`) realized at runtime in the lifted context `Γ.lift Ξ σ`, whose hidden set is the caller's: the lift has no slot for callee-hidden lifetimes.
      sorry
  | equiv hle hge hΩ =>
      subst Ω'
      have hle' := liftContext_le hσlft hfresh
        (fun α ha => hle.1 α (Ξ.frozenLive (hsig α ha))) hle
      have hge' := liftContext_le hσlft hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hge
      have hleα : (Γ.lift Ξ σ.applyLft).Le (Γ.lift Ξ' σ.applyLft) := ⟨hle', rfl⟩
      have hgeα : (Γ.lift Ξ' σ.applyLft).Le (Γ.lift Ξ σ.applyLft) := ⟨hge', rfl⟩
      exact ⟨_, .single (.equiv hle' hge' rfl), hb,
        E, ν, .single (.equiv hleα hgeα rfl), hi.equiv hleα hgeα (hliftc (Ξ₁ := Ξ')),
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
      have hctxα : Γ.lift (Ξ.addLive α) σ.applyLft =
          (Γ.lift Ξ σ.applyLft).addLive (σ.applyLft α) := by
        simp only [LftCtx.addLive, LftCtx.lift, liftContext_addLive]
      rw [liftContext_addLive, hctxα]
      exact ⟨_, .single (.freshLifetime hnew' rfl rfl), hb,
        E, ν, .single (.freshLifetime (Γ := Γ.lift Ξ σ.applyLft) hnew' rfl rfl), hi.addLive hnew',
        hν, hagree, rfl, hv, .refl _⟩
  | addConstraint ha hb' hΓ hΩ =>
      subst Ξ'; subst Ω'
      rename_i α β
      have ha' : BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft α) :=
        (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)
      have hb'' : BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft β) :=
        (liftContext_live _ _ _ _).mpr (Or.inr ⟨β, hb', rfl⟩)
      have hmem : ∀ {γ : Lifetime}, BC.LftLive (liftContext Γ Ξ σ.applyLft) γ →
          γ ∉ Γ.hidden → BC.LftLive (Γ.lift Ξ σ.applyLft).toBC γ := by
        intro γ hγ hn
        simp only [BC.LftLive, LftCtx.toBC, bcLftCtxRecord]
        split
        · exact Finset.mem_sdiff.mpr ⟨hγ, hn⟩
        · exact hγ
      have haα := hmem ha' (hσhid α)
      have hbα := hmem hb'' (hσhid β)
      have hcontext : liftContext Γ (Ξ.addConstraint ⟨α, β⟩) σ.applyLft =
          (liftContext Γ Ξ σ.applyLft).addConstraint ⟨σ.applyLft α, σ.applyLft β⟩ := by
        apply BC.LftCtx.ext
        · rfl
        · rfl
        · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.addConstraint,
            BC.LftConstraint.substLifetimes]
      have hctxα : Γ.lift (Ξ.addConstraint ⟨α, β⟩) σ.applyLft =
          (Γ.lift Ξ σ.applyLft).addConstraint ⟨σ.applyLft α, σ.applyLft β⟩ haα hbα := by
        simp only [LftCtx.addConstraint, LftCtx.lift, hcontext]
      rw [hcontext, hctxα]
      exact ⟨_, .single (.addConstraint ha' hb'' rfl rfl), hb,
        E, ν, .single (.addConstraint haα hbα rfl rfl), hi.addConstraint haα hbα,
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
      have hargs : ∀ τ ∈ τs, ∀ γ ∈ τ.allLifetimes, ρ' γ = γ := by
        intro τ hτ γ hγ
        have hn : γ ≠ σ.applyLft α :=
          fun h => (hfresh.2 α ha).2.2.1 τ hτ (h ▸ hγ)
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
      have hρhid : ∀ a b, ρ' a = ρ' b → a ∈ Γ.hidden → a = b := by
        intro a b hab hah
        have hfa : ρ' a = a := hcaller a (hΓh hah)
        by_cases hb : b = σ.applyLft α
        · subst hb
          rw [hfa, hmap'] at hab
          exact absurd (hab ▸ hah) (hσhid β)
        · rw [hfa, hfix' b hb] at hab
          exact hab
      obtain ⟨E_a, hbc, hrel, hrt⟩ :=
        runtimeSource_lifetime_step (↑η) θ S hD hws hcomm hcaller
          (typeVariables_rename_fixed hσty hfallback hargs) hΓh hi hν hf₀ hv hb
          (LftSubstCompat.of_collapse hmap' heq' hfix') hfixFrozen hρhid hsaved
          (collapse_lift_fixes_caller hfresh ha)
          (.collapseLifetimes hmap' heq' hnot' hfix' rfl rfl)
          (.collapseLifetimes hmap' heq' hnot' hfix' rfl rfl)
      exact ⟨E_a, hbc, hrel, hrt.rebase hagree⟩
  | @substLifetimes ρ hinj hfixed hΓ hΩ =>
      subst Ξ'; subst Ω'
      obtain ⟨ρ', hinj', hcomm, hcaller, hargs, hretained⟩ :=
        exists_renaming_lift_framed hσlft hfresh hinj
          (fun α ha => hfixed α (hsig α ha))
      have hfixLift : ∀ α ∈ (liftContext Γ Ξ σ.applyLft).frozen, ρ' α = α := by
        intro α ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact hcaller α ha
        · obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp ha
          rw [hcomm β, hfixed β hb]
      obtain ⟨E_a, hbc, hrel, hrt⟩ :=
        runtimeSource_lifetime_step (↑η) θ S hD hws hcomm hcaller
          (typeVariables_rename_fixed hσty hfallback hargs) hΓh hi hν hf₀ hv hb
          (LftSubstCompat.of_injective hinj') hfixLift
          (fun a b hab _ => hinj' hab) hsaved hretained
          (.substLifetimes hinj' hfixLift rfl rfl) (.substLifetimes hinj' hfixLift rfl rfl)
      exact ⟨E_a, hbc, hrel, hrt.rebase hagree⟩
  | endLifetimes hg hend hfinish hΓ =>
      subst Ξ'
      rename_i Alpha
      have hwθ := env_wellFormed_substSymbols θ hwΩ
      have hgroup := liftContext_noOutliveFrozen hσlft hfresh hsig hg
      have hendθ := hend.substSymbolsRec hD (fun p hp => (hwΩ p hp).toL)
        (fun p hp => (hwΩ p hp).1) θ
      have hendraw : BC.Endable D Δ.toBC
          ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (substEnv σ (Ω.substSymbols θ)) := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact callee_endable_subst hD hσlft hσty hfallback hfresh hsig hg
          hw hl heargs hf (hwθ q hq).toLayout (hendθ q hq)
      have hfinishθ := hfinish.substSymbols θ
      have hfinishraw : BC.Env.EndLifetimes D
          ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (substEnv σ (Ω.substSymbols θ)) (substEnv σ (Ω'.substSymbols θ)) := by
        exact map_source_relation
          (fun _ _ hs ha => ⟨hs.1,
            callee_endLifetimes_subst hD hσlft hσty hfallback hfresh hsig hg hw hl hcl _ hZ
              ha hs.2⟩)
          hfinishθ (fun p hp => (hwθ p hp).arityOk)
      have hendB := hendraw.substSymbolsRec hD
        (fun p hp => (env_wellFormed_subst hσ hwθ p hp).toL)
        (fun p hp => (env_wellFormed_subst hσ hwθ p hp).1) (↑η)
      have hfinishB := hfinishraw.substSymbols (↑η)
      have hendactual : BC.Endable D Δ.toBC
          ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (E.toBCWithSymbols ν) :=
        hb.symm.endable hD hws (actual_source_wellFormed hi ν) hendB
      have hfinishactual : BC.Env.EndLifetimes D
          ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (E.toBCWithSymbols ν) (runtimeSourceEnv η θ σ Ω') :=
        hb.endLifetimes_left hfinishB
      have hdisj : Alpha.image σ.applyLft ∩ (Γ.lift Ξ σ.applyLft).hidden = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro γ hγ
        obtain ⟨hγa, hγh⟩ := Finset.mem_inter.mp hγ
        obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hγa
        exact hσhid α hγh
      have hrt : PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
          ((Γ.lift Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (runtimeSourceEnv η θ σ Ω') ν S :=
        runtime_end_framed (Γ := Γ.lift Ξ σ.applyLft) S hi hν hf₀ hv hgroup hdisj
          hendactual hfinishactual
      have hbc : BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbols ν)
          ((liftContext Γ Ξ σ.applyLft).endLifetimes (Alpha.image σ.applyLft))
          (runtimeSourceEnv η θ σ Ω') :=
        .single (.endLifetimes hgroup hendactual hfinishactual rfl)
      have hresult := And.intro hbc (And.intro (BC.Env.LayoutEquivalent.refl (D := D)
        (runtimeSourceEnv η θ σ Ω')) (hrt.rebase hagree))
      have hkeep : (Γ.lift Ξ σ.applyLft).hidden ∩
          ((Γ.lift Ξ σ.applyLft).toLftCtx.killSet (Alpha.image σ.applyLft)).live =
          (Γ.lift Ξ σ.applyLft).hidden :=
        Finset.inter_eq_left.mpr (fun η hη => hi.core.hiddenWf.hidden_live_killSet hdisj η hη)
      have hctxα : (Γ.lift Ξ σ.applyLft).killSet (Alpha.image σ.applyLft) =
          Γ.lift (Ξ.killSet Alpha) σ.applyLft := by
        have hk := liftContext_killSet hσlft hfresh hsig hg
        simp only [LftCtx.killSet, LftCtx.lift] at hkeep ⊢
        rw [hkeep, hk]
      rw [← liftContext_killSet hσlft hfresh hsig hg, ← hctxα]
      exact ⟨_, hresult⟩

end BorrowCheck.LLBCA.Call
