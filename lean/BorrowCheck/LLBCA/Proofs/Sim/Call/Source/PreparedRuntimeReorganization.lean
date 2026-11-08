module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedRuntimePrimitives
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FreshCarry
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceRenaming

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private bindings_toBCWithSymbols_wellFormed
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

/-- A real reorganization in the same context, transporting the caller frames, can precede a
    prepared framed reorganization. -/
private theorem PreparedReorgFrameResult.prefix
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ' : BC.LftCtx}
    {E E₂ : Env} {E_r : BC.Env} {ν : SymbolId → SymbolId} {S : Finset SymbolId}
    (hr : Reorg D Δ Γ E Γ E₂) (hf : FrameTransport E.outFrames E₂.outFrames)
    (hk : ∀ L, L ⊆ Γ.frozen → Env.KillCarry D Δ L Γ E Γ E₂)
    (h : PreparedReorgFrameResult D Δ Γ₀ Γ E₂ Γ' E_r ν S) :
    PreparedReorgFrameResult D Δ Γ₀ Γ E Γ' E_r ν S := by
  obtain ⟨E', ν', hr', hi, hn, ha, hb, hv, hf', hk'⟩ := h
  exact ⟨E', ν', hr.trans hr', hi, hn, ha, hb, hv, hf.trans hf',
    fun L hL => (hk L hL).trans (hk' L hL)⟩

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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx}
    {σ : BC.Subst} {E : Env} {Ω : BC.Env} {ν : SymbolId → SymbolId}
    (η θ : SymbolId → SymbolId) (S : Finset SymbolId)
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
    (hb : BC.Env.LayoutEquivalent D (E.toBCWithSymbols ν) (runtimeSourceEnv η θ σ Ω))
    (hsim : Env.SimInvariant D Δ ((liftContext Γ Ξ σ.applyLft).substLifetimes ρ') []
      (E.substLifetimes ρ'))
    (hfixed : ∀ α ∈ (liftContext Γ Ξ σ.applyLft).frozen, ρ' α = α)
    (hrt : DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) E
      ((liftContext Γ Ξ σ.applyLft).substLifetimes ρ') (E.substLifetimes ρ'))
    (hbc : BC.DirectReorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbols ν)
      ((liftContext Γ Ξ σ.applyLft).substLifetimes ρ')
      ((E.toBCWithSymbols ν).substLifetimes ρ'))
    (hk : ∀ L, L ⊆ (liftContext Γ Ξ σ.applyLft).frozen → Env.KillCarry D Δ L
      (liftContext Γ Ξ σ.applyLft) E ((liftContext Γ Ξ σ.applyLft).substLifetimes ρ')
      (E.substLifetimes ρ')) :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbols ν)
        (liftContext Γ (Ξ.substLifetimes ρ) σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ (Ω.substLifetimes ρ)) ∧
      PreparedReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) E
        (liftContext Γ (Ξ.substLifetimes ρ) σ.applyLft) Ω_a' ν S := by
  have hctx := liftContext_substLifetimes Γ Ξ σ.applyLft ρ ρ' hc hcaller
  have hfr := runtime_lifetime_framed S hi hν hf hv hsim hfixed hrt hk
  have hrel := hb.substLifetimes hD ρ'
    (bindings_toBCWithSymbols_wellFormed hi.core.wellFormedAndLive ν) (fun p hp => (hw p hp).toL)
  rw [runtimeSource_lifetimes η θ Ω hc ht] at hrel
  rw [hctx] at hfr hbc
  exact ⟨_, .single hbc, hrel, hfr⟩

/-- The bindings of the BC image of a simulated environment are well formed. -/
theorem actual_source_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E : Env} (hi : Env.SimInvariant D Δ Γ [] E)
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ Ξ' : BC.LftCtx}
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
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live)
    (hθ : Function.Injective θ)
    (himages : ∀ a, (σ.applyTy a).symbols ⊆ S)
    (hη : NamespaceAgrees S ν₀ η)
    (havoid : ∀ s, η (θ s) ∉ S.image ν₀)
    (hν : Function.Injective ν) (hagree : NamespaceAgrees S ν₀ ν)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hi : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E)
    (hb : BC.Env.LayoutEquivalent D (E.toBCWithSymbols ν) (runtimeSourceEnv η θ σ Ω))
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hsaved : FrameTransport saved E.outFrames)
    (he : BC.DirectReorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbols ν)
        (liftContext Γ Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) E
        (liftContext Γ Ξ' σ.applyLft) Ω_a' ν₀ S := by
  have hm := liftContext_source_morphism hσlft hfresh
    (fun α ha => Ξ.frozenLive (hsig α ha))
  have hX : ∀ x ∈ E.hidden, x ∉ (liftContext Γ Ξ σ.applyLft).live := by
    simpa only [Env.consAnonList_nil] using hi.hiddenWf.not_live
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
  have hf₀ : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen :=
    fun α ha => liftContext_caller_frozen Γ Ξ σ.applyLft (hΓ₀ ha)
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
        PreparedReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) E
          (liftContext Γ Ξ σ.applyLft) Ω_a' ν₀ S := by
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
    refine ⟨E_a, ?_, hb', (runtime_conditional_framed S b hi hν hv
      hga haa hcv hl'' (htw'.substSymbols (↑η)) hwrite').rebase hagree⟩
    cases b with
    | false => exact .single (.addIfThenElseFalse hga haa hcv hl''
        (htw'.substSymbols (↑η)) hwrite' rfl)
    | true => exact .single (.addIfThenElseTrue hga haa hcv hl''
        (htw'.substSymbols (↑η)) hwrite' rfl)
  have hsubtype {Ω' : BC.Env} (hs : BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω')
      (hvalid : BC.Env.AllValidLifetimes Ξ Ω') :
      ∃ Ω_a',
        BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbols ν)
          (liftContext Γ Ξ σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
        PreparedReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) E
          (liftContext Γ Ξ σ.applyLft) Ω_a' ν₀ S := by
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
  have hselfref : ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbols ν)
        (liftContext Γ Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) E
        (liftContext Γ Ξ' σ.applyLft) Ω_a' ν₀ S := by
    /- TODO(selfref): Reorg-Fold hiding `γ⃗ ≠ []`, Reorg-Unfold, and Reorg-Forget-MutableBorrow
       hiding `H ≠ ∅` on the runtime image of a prepared callee environment (the cases without
       hidden lifetimes are BC subtyping steps, handled below like Reorg-Subtype). The BC side
       is available up to layout equivalence (`callee_directReorg`: Fold and Unfold;
       Forget-MutableBorrow open), but the caller-level simulations of the three rules
       (`reorganization_step_sim`, `Reorg/Step`) are themselves open (Fold and
       Forget-MutableBorrow need the pins of policy P, Unfold the pins before exposure; its
       frame transport `Env.OuterFramesFrozen.reveal_selfref` is proved). Once they exist, this
       is their instance at `E.toBCWithSymbols ν`, transported along `hb` as the Fresh-Symbolic
       case is, with the frame result from the same transports as `runtime_fresh_framed`. -/
    sorry
  cases he with
  | @fold p π τ τ' γs hacc hfold _ _ _ _ hwrite hΓ hvalid =>
      by_cases hγ : γs = []
      · subst hγ
        rw [hΓ, List.toFinset_nil, killSet_emptyset_eq] at hvalid ⊢
        exact hsubtype (bcEnvSubtype_of_access_write hacc hwrite (bcFold_nil_subtype hfold)) hvalid
      · exact hselfref
  | unfold => exact hselfref
  | @forgetMutBorrow p π β τ_p τ_c n Pis γss τs υs υs' H hacc hlenPi hlenγ hlenτ hlenυ hlenυ'
      h0 hH hsteps _ _ _ _ _ _ _ hkill hforg hwrite hΓ hvalid =>
      by_cases hHe : H = ∅
      · subst hHe
        rw [hΓ, killSet_emptyset_eq] at hvalid ⊢
        exact hsubtype (bcForget_nil_envSubtype hacc hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hH hsteps
          hkill hforg hwrite) hvalid
      · exact hselfref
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
      exact hsubtype hs hvalid
  | equiv hle hge hΩ =>
      subst Ω'
      have hle' := liftContext_le hσlft hfresh
        (fun α ha => hle.1 α (Ξ.frozenLive (hsig α ha))) hle
      have hge' := liftContext_le hσlft hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hge
      exact ⟨_, .single (.equiv hle' hge' rfl), hb,
        E, ν, .single (.equiv hle' hge' rfl), hi.equiv hle' hge',
        hν, hagree, rfl, hv, .refl _, fun _ _ => Env.KillCarry.of_ctxLe
          (BC.Ctx.Le.of_lftCtxLe hle' hge') hX fun x hx hl => hX x hx (hge'.1 x hl)⟩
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
      obtain ⟨E₂, hr₂, hi₂, hto₂, hv₂, hfr₂, hαX, -, hk₂⟩ :=
        callee_hiddenAway (β := α) hfresh hsig hi hv hf₀
          (fun h => hnew.2.1 (hsig α h))
      have hE : E₂.toBCWithSymbols ν = E.toBCWithSymbols ν := by
        simp only [Env.toBCWithSymbols, hto₂]
      exact ⟨_, .single (.freshLifetime hnew' rfl rfl), hb,
        E₂, ν, hr₂.trans (.single (.freshLifetime hnew' rfl rfl)), hi₂.addLive hnew' hαX,
        hν, hagree, hE, hv₂, hfr₂,
        fun _ hL => (hk₂ _ hL).trans (Env.KillCarry.addLive hi₂ hnew' hαX)⟩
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
            exact .mem hn
        have hdead : ∀ γ, BC.LftDead Γ' γ → BC.LftDead Γ_l γ := by
          intro γ hd
          cases hd with
          | empty => exact .empty
          | mem hn => exact .mem hn
        exact hi.mono hctx (fun _ h => h) (fun _ hd => hdead _ hd) (fun _ h => h)
          (fun ht => BC.Value.AllFrozen.mono (Γ := Γ_l) (fun _ h => h)
            (hi.core.wellFormedAndLive.tyVarsWf.frozen ht))
          (fun hc => by
            obtain ⟨τ, ht, hf⟩ := hi.core.wellFormedAndLive.tyVarsWf.forget hc
            exact ⟨τ, ht, hf.mono hfctx⟩)
          (hi.hiddenWf.of_live (fun _ h => h))
      rw [hcontext]
      exact ⟨_, .single (.addConstraint ha' hb'' rfl rfl), hb,
        E, ν, .single (.addConstraint ha' hb'' rfl rfl), hi_same,
        hν, hagree, rfl, hv, .refl _, fun _ _ => Env.KillCarry.of_ctxLe
          (BC.Ctx.Le.addConstraint ⟨_, _⟩) hX hX⟩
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
      obtain ⟨E₂, hr₂, hi₂, hto₂, hv₂, hfr₂, hαH, hβH, hk₂⟩ :=
        callee_hiddenAway (β := β) hfresh hsig hi hv hf₀ ha
      have hE : E₂.toBCWithSymbols ν = E.toBCWithSymbols ν := by
        simp only [Env.toBCWithSymbols, hto₂]
      obtain ⟨E_a, hbc, hrel, hrt⟩ :=
        runtimeSource_lifetime_step (↑η) θ S hD hws hcomm hcaller
          (typeVariables_rename_fixed hσty hfallback hargs) hi₂ hν hf₀ hv₂ (hE ▸ hb)
          (hi₂.substLifetimes_of_collapse ρ' hmap' heq' hfix' hfixFrozen hαH hβH) hfixFrozen
          (.collapseLifetimes hmap' heq' hnot' hfix' hαH hβH rfl rfl)
          (.collapseLifetimes hmap' heq' hnot' hfix' rfl rfl)
          fun _ _ => Env.KillCarry.collapse hmap' heq' hnot' hfix' hαH hβH hi₂
      rw [hE] at hbc
      exact ⟨E_a, hbc, hrel,
        (hrt.prefix hr₂ hfr₂ hk₂).rebase hagree⟩
  | @substLifetimes ρ hinj hfixed hΓ hΩ =>
      subst Ξ'; subst Ω'
      obtain ⟨ρ', hinj', hcomm, hcaller, hargs, -⟩ :=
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
          (typeVariables_rename_fixed hσty hfallback hargs) hi hν hf₀ hv hb
          (hi.substLifetimes_of_injective ρ' hinj' hfixLift) hfixLift
          (.substLifetimes hinj' hfixLift rfl rfl) (.substLifetimes hinj' hfixLift rfl rfl)
          fun _ hL => Env.KillCarry.substLifetimes ρ' hinj' fun a ha => hfixLift a (hL ha)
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
      have hendactual := hb.symm.endable hD hws (actual_source_wellFormed hi ν) hendB
      have hfinishactual := hb.endLifetimes_left hfinishB
      have hrt := runtime_end_framed S hi hν hf₀ hv hgroup hendactual hfinishactual
      have hbc : BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbols ν)
          ((liftContext Γ Ξ σ.applyLft).endLifetimes (Alpha.image σ.applyLft))
          (runtimeSourceEnv η θ σ Ω') :=
        .single (.endLifetimes hgroup hendactual hfinishactual rfl)
      have hresult := And.intro hbc (And.intro (BC.Env.LayoutEquivalent.refl (D := D)
        (runtimeSourceEnv η θ σ Ω')) (hrt.rebase hagree))
      rw [← liftContext_killSet hσlft hfresh hsig hg]
      exact ⟨_, hresult⟩

end BorrowCheck.LLBCA.Call
