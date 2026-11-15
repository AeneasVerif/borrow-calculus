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
    {σ : BC.Subst} {E : Env} {Ω : BC.Env} {ν : SymbolId → SymbolId} {F : Finset Lifetime}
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
    (hf : Γ₀.frozen ⊆ (Γ.lift Ξ σ.applyLft).frozen)
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.FrozenValue Γ₀)
    (hb : BC.Env.LayoutEquivalent D (E.toBCWithSymbols ν) (runtimeSourceEnv η θ σ Ω))
    (hcompat : LftSubstCompat ρ' (Γ.lift Ξ σ.applyLft).toLftCtx)
    (hfixed : ∀ α ∈ (Γ.lift Ξ σ.applyLft).frozen, ρ' α = α)
    (hρhid : ∀ a b, ρ' a = ρ' b → a ∈ Γ.hidden → a = b)
    (hframe : FrameStep F E (E.substLifetimes ρ'))
    (hrt : DirectReorg D Δ (Γ.lift Ξ σ.applyLft) E
      (LftCtx.substLifetimes ρ' (Γ.lift Ξ σ.applyLft)) (E.substLifetimes ρ'))
    (hbc : BC.DirectReorg D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν)
      ((liftContext Γ.toBC Ξ σ.applyLft).substLifetimes ρ')
      ((E.toBCWithSymbols ν).substLifetimes ρ')) :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν)
        (liftContext Γ.toBC (Ξ.substLifetimes ρ) σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ (Ω.substLifetimes ρ)) ∧
      PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
        (Γ.lift (Ξ.substLifetimes ρ) σ.applyLft) Ω_a' ν S F := by
  have hctx := liftContext_substLifetimes Γ.toBC Ξ σ.applyLft ρ ρ' hc
    (fun α ha => hcaller α (LftCtx.toBC_live_subset Γ ha))
  have hctxα := lift_substLifetimes (Γ := Γ) (Ξ := Ξ) hc hcaller hΓh
  have hfr := runtime_lifetime_framed S hi hν hf hv hcompat hfixed hρhid hframe hrt
  have hrel := hb.substLifetimes hD ρ'
    (bindings_toBCWithSymbols_wellFormed hi.core.wellFormedAndLive ν) (fun p hp => (hw p hp).toL)
  rw [runtimeSource_lifetimes η θ Ω hc ht] at hrel
  rw [hctxα] at hfr
  rw [hctx] at hbc
  exact ⟨_, .single hbc, hrel, hfr⟩

/-- A caller context `Γ'` with the BC view of `Γ` and its own hidden lifetimes, which
    the instantiation `σ` avoids. The callee context `Γ'.lift Ξ σ` is the callee context over `Γ` with the
    hidden lifetimes `Γ'.hidden` (`LftCtx.liftH`, `LftCtx.liftH_eq_lift`). Proof-only. -/
structure CallerVariant (Γ₀ Γ Γ' : LftCtx) (σ : BC.Subst) : Prop where
  hiddenCtxWf : Γ'.HiddenCtxWf
  toBC : Γ'.toBC = Γ.toBC
  substHidden : ∀ α, σ.applyLft α ∉ Γ'.hidden

theorem CallerVariant.refl {Γ₀ Γ : LftCtx} {σ : BC.Subst} (hΓ : Γ.HiddenCtxWf)
    (hσ : ∀ α, σ.applyLft α ∉ Γ.hidden) :
    CallerVariant Γ₀ Γ Γ σ :=
  ⟨hΓ, rfl, hσ⟩

theorem CallerVariant.trans {Γ₀ Γ Γ' Γ'' : LftCtx} {σ : BC.Subst}
    (h : CallerVariant Γ₀ Γ Γ' σ) (h' : CallerVariant Γ₀ Γ' Γ'' σ) :
    CallerVariant Γ₀ Γ Γ'' σ :=
  ⟨h'.hiddenCtxWf, h'.toBC.trans h.toBC, h'.substHidden⟩

/-- The frozen lifetimes of a caller variant are those of the caller. -/
theorem CallerVariant.frozen_eq {Γ₀ Γ Γ' : LftCtx} {σ : BC.Subst} (hΓ : Γ.HiddenCtxWf)
    (h : CallerVariant Γ₀ Γ Γ' σ) : Γ'.frozen = Γ.frozen := by
  rw [← h.hiddenCtxWf.toBC_frozen, ← hΓ.toBC_frozen, h.toBC]

/-- The constraints of a caller variant are those of the caller. -/
theorem CallerVariant.constraints_eq {Γ₀ Γ Γ' : LftCtx} {σ : BC.Subst} (hΓ : Γ.HiddenCtxWf)
    (h : CallerVariant Γ₀ Γ Γ' σ) : Γ'.constraints = Γ.constraints := by
  rw [← h.hiddenCtxWf.toBC_constraints, ← hΓ.toBC_constraints, h.toBC]

/-- An LLBC^α context satisfying the first point of `hidden_wf` is determined by its BC
    view, its hidden lifetimes and its seal flag. -/
theorem LftCtx.eq_of_toBC_eq {Γ₁ Γ₂ : LftCtx} (h₁ : Γ₁.HiddenCtxWf) (h₂ : Γ₂.HiddenCtxWf)
    (hH : Γ₁.hidden = Γ₂.hidden) (hs : Γ₁.sealed = Γ₂.sealed) (hto : Γ₁.toBC = Γ₂.toBC) :
    Γ₁ = Γ₂ := by
  have hlive : ∀ {Γ : LftCtx}, Γ.HiddenCtxWf → Γ.live = Γ.toBC.live ∪ Γ.hidden := by
    intro Γ h
    rw [h.toBC_live, Finset.sdiff_union_of_subset h.1]
  have hb : Γ₁.toLftCtx = Γ₂.toLftCtx := by
    apply bcLftCtx_ext
    · rw [hlive h₁, hlive h₂, hto, hH]
    · rw [← h₁.toBC_frozen, ← h₂.toBC_frozen, hto]
    · rw [← h₁.toBC_constraints, ← h₂.toBC_constraints, hto]
  obtain ⟨Γb₁, H₁, s₁⟩ := Γ₁
  obtain ⟨Γb₂, H₂, s₂⟩ := Γ₂
  simp only at hH hs hb
  subst hH hs hb
  rfl

/-- An unsealed context with the caller's hidden lifetimes whose BC view is the BC
    callee context over `toBC(Γ)` is the lifted callee context. -/
theorem LftCtx.eq_lift_of_toBC {Γ Ξo : LftCtx} {Ξ : BC.LftCtx} {σ : Lifetime → Lifetime}
    (hΓ : Γ.HiddenCtxWf) (hσ : ∀ α, σ α ∉ Γ.hidden) (hwo : Ξo.HiddenCtxWf)
    (hseal : Ξo.sealed = false) (hH : Ξo.hidden = Γ.hidden)
    (h : Ξo.toBC = liftContext Γ.toBC Ξ σ) : Ξo = Γ.lift Ξ σ :=
  LftCtx.eq_of_toBC_eq hwo (LftCtx.lift_hiddenCtxWf hΓ hσ Ξ) hH hseal
    (h.trans (LftCtx.lift_toBC hΓ hσ Ξ).symm)

/-- The caller variant with the hidden lifetimes `H`. -/
theorem CallerVariant.ofBCHidden {Γ₀ Γ : LftCtx} {σ : BC.Subst} {H : Finset Lifetime}
    (hH : ∀ x ∈ H, x ∉ Γ.toBC.live) (hσ : ∀ α, σ.applyLft α ∉ H) :
    CallerVariant Γ₀ Γ (LftCtx.ofBCHidden Γ.toBC H) σ :=
  ⟨LftCtx.ofBCHidden_hiddenCtxWf hH, LftCtx.ofBCHidden_toBC hH, hσ⟩

/-- An unsealed outcome context whose BC view is the BC callee context over `toBC(Γ)` is
    the callee context of a caller variant, when the instantiation avoids its hidden
    lifetimes. -/
theorem CallerVariant.of_outcome {Γ₀ Γ Ξo : LftCtx} {Ξ : BC.LftCtx} {σ : BC.Subst}
    (hwo : Ξo.HiddenCtxWf) (hseal : Ξo.sealed = false)
    (hΞ : Ξo.toBC = liftContext Γ.toBC Ξ σ.applyLft)
    (hσ : ∀ α, σ.applyLft α ∉ Ξo.hidden) :
    ∃ Γ' : LftCtx, CallerVariant Γ₀ Γ Γ' σ ∧ Ξo = Γ'.lift Ξ σ.applyLft := by
  have hHΓ : ∀ x ∈ Ξo.hidden, x ∉ Γ.toBC.live := by
    intro x hx hl
    apply hwo.hidden_not_toBC_live x hx
    rw [hΞ]
    exact Finset.mem_union_left _ hl
  have hvar := CallerVariant.ofBCHidden (Γ₀ := Γ₀) hHΓ hσ
  exact ⟨_, hvar, LftCtx.eq_lift_of_toBC hvar.hiddenCtxWf hσ hwo hseal rfl
    (hΞ.trans (by rw [hvar.toBC]))⟩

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

/-- The pool `hidePool` is infinite. -/
theorem hidePool_infinite : hidePool.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (⟨String.ofList (List.replicate (n + 1) 'a')⟩ : Lifetime)) ?_ ?_
  · intro m n h
    have := congrArg (fun ℓ : Lifetime => ℓ.name.toList.length) h
    simpa using this
  · intro n
    simp [hidePool, List.replicate_succ]

/-- Bindings layout-equivalent to bindings with valid lifetimes have valid lifetimes. -/
theorem allValid_of_layout_bindings {D : BC.DeclCtx} {Γ : BC.LftCtx}
    {ds cs : List (String × BC.Value)}
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ BC.Value.LayoutEquivalent D p.2 q.2) ds cs)
    (hv : ∀ q ∈ cs, q.2.AllValidLifetimes Γ) : ∀ p ∈ ds, p.2.AllValidLifetimes Γ := by
  induction h with
  | nil => intro p hp; cases hp
  | cons hpq _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (hpq.2.allValidLifetimes Γ).mpr (hv _ List.mem_cons_self)
      · exact ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)) p hp

/-- **Reorg-Subtype-Exists at runtime, framed.** A BC Reorg-Subtype-Exists step in `toBC(Γ)`
    on the BC view `E.toBCWithSymbols ν`, revealing lifetimes that `Γ` does not hide, reached
    by LLBCα with the framed guarantees of a callee step (`PreparedReorgFrameResult`), the
    newly hidden lifetimes being taken in `hidePool`. The saved caller environment `saved`
    mentions none of the lifetimes `Α` and `Β`. The run is that of
    `reorganization_subtypeExists_core`, with the lifetimes of `saved` avoided. -/
theorem runtime_subtypeExists_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx} {saved E : Env} {ν : SymbolId → SymbolId}
    {Γ'' : BC.LftCtx} {E_r : BC.Env} {Α Β : Finset Lifetime} {C : Finset BC.LftConstraint}
    {Γ₁ : BC.ExtLftCtx} {F : Finset Lifetime}
    (S : Finset SymbolId) (hD : D.WellFormed) (hi : Env.SimInvariant D Δ Γ [] E)
    (hseal : Γ.sealed = false) (hν : Function.Injective ν) (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ₀)
    (hΒh : ∀ x ∈ Β, x ∉ Γ.hidden)
    (hF : F ⊆ saved.lifetimeSet ∪ Γ.frozen)
    (hΒs : ∀ x ∈ Β, x ∉ saved.lifetimeSet) (hΑs : ∀ x ∈ Α, x ∉ saved.lifetimeSet)
    (h : SubtypeExistsPremises D Δ.toBC Γ.toBC (E.toBCWithSymbols ν) Γ'' E_r Α Β C Γ₁) :
    ∃ Γf : LftCtx, Γf.toBC = Γ'' ∧ Γf.sealed = false ∧
      (∀ x ∈ Γf.hidden, x ∈ Γ.hidden ∨ x ∈ hidePool) ∧
      PreparedReorgFrameResult D Δ Γ₀ Γ E Γf E_r ν S F := by
  classical
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at h
  have h₀ := h.substSymbols hD (actual_source_wellFormed hi η) η.symm
  rw [toBCWithSymbols_perm_pullback] at h₀
  obtain ⟨Γf, E', hΓf, hsf, hr, hi', he', hhid, hframe, hvar⟩ :=
    reorganization_subtypeExists_core (Α := Α) (Β := Β) (C := C) (Γ₁ := Γ₁) (Γ'' := Γ'')
      hD hi hseal hΒh hidePool hidePool_infinite saved.lifetimeSet hΒs hΑs h₀.hide
      h₀.hideFrozen h₀.cons h₀.reveal h₀.bounds h₀.extLive h₀.extFrozen h₀.extConstraints
      h₀.live h₀.frozen h₀.constraints h₀.valid h₀.directReorg
  refine ⟨Γf, hΓf, hsf, hhid, E', η, hr, hi', η.injective, hagree, ?_, hvar Γ₀ hf hv,
    hframe.mono hF⟩
  rw [Env.toBCWithSymbols, he']
  exact env_substSymbols_perm_symm η E_r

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
    (hlV : ∀ τ ∈ τs, τ.AllValidLifetimes Γ.toBC)
    (heargsV : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ.toBC)
    (hfV : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ.toBC ∅ false τ)
    (hσ : ∀ τ : BC.Value, τ.WellFormed D f_d.tyVarCtx → (τ.subst σ).WellFormed D Δ.toBC)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.frozen) (hΓh : Γ.hidden ⊆ Γ.live)
    (hσhid : ∀ α, σ.applyLft α ∉ Γ.hidden)
    (hpool : ∀ β, β ∉ f_d.lifetimes → σ.applyLft β ∉ hidePool)
    (hθ : Function.Injective θ)
    (himages : ∀ a, (σ.applyTy a).symbols ⊆ S)
    (hη : NamespaceAgrees S ν₀ η)
    (havoid : ∀ s, η (θ s) ∉ S.image ν₀)
    (hν : Function.Injective ν) (hagree : NamespaceAgrees S ν₀ ν)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hi : Env.SimInvariant D Δ (Γ.lift Ξ σ.applyLft) [] E)
    (hb : BC.Env.LayoutEquivalent D (E.toBCWithSymbols ν) (runtimeSourceEnv η θ σ Ω))
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ₀)
    (hsaved : ∃ ρ : Equiv.Perm Lifetime, FrameTransport (saved.substLifetimes ρ) E.outFrames)
    (he : BC.DirectReorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ Γ' : LftCtx, CallerVariant Γ₀ Γ Γ' σ ∧ (∀ x ∈ Γ'.hidden, x ∈ Γ.hidden ∨ x ∈ hidePool) ∧
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν)
        (liftContext Γ.toBC Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
        (Γ'.lift Ξ' σ.applyLft) Ω_a' ν₀ S (Γ.toBC.live ∪ saved.lifetimeSet) := by
  have hm := liftContext_source_morphism hσlft hfresh
    (fun α ha => Ξ.frozenLive (hsig α ha))
  have hmV : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ
      (liftContext Γ.toBC Ξ σ.applyLft) :=
    liftContext_source_morphism (Γ := LftCtx.ofBC Γ.toBC) hσlft hfresh.toBC (fun α ha => Ξ.frozenLive (hsig α ha))
  have hS := LftCtx.lift_sameLive Γ Ξ σ.applyLft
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
  have hΓw : Γ.HiddenCtxWf := hi.hiddenCtxWf.of_lift hΓh
  have hf₀' : Γ₀.frozen ⊆ (Γ.lift Ξ σ.applyLft).frozen := lift_frozen hΓ₀ hΓw.2.1
  have hwL : ∀ Ξ₁ : BC.LftCtx, (Γ.lift Ξ₁ σ.applyLft).HiddenCtxWf :=
    fun Ξ₁ => LftCtx.lift_hiddenCtxWf hΓw hσhid Ξ₁
  have hliftBC : ∀ Ξ₁ : BC.LftCtx,
      (Γ.lift Ξ₁ σ.applyLft).toBC = liftContext Γ.toBC Ξ₁ σ.applyLft :=
    fun Ξ₁ => LftCtx.lift_toBC hΓw hσhid Ξ₁
  have hEavoid : BCEnvAvoids (Γ.lift Ξ σ.applyLft).hidden (E.toBCWithSymbols ν) :=
    hi.toBC_avoids ν
  have haccR : ∀ {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path},
      (∀ β, k ≠ .deref β) →
      BC.EnvAccess (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν) p k τ π →
      BC.EnvAccess (Γ.lift Ξ σ.applyLft).toLftCtx (E.toBCWithSymbols ν) p k τ π ∧
        BCAvoids (Γ.lift Ξ σ.applyLft).hidden τ := by
    intro p k τ π hk ha
    rw [← hliftBC Ξ] at ha
    exact (hwL Ξ).envAccess ha hEavoid (CapaAvoids.of_ne_deref hk)
  have hvalidR : ∀ {τ : BC.Value}, τ.AllValidLifetimes (liftContext Γ.toBC Ξ σ.applyLft) →
      τ.AllValidLifetimes (Γ.lift Ξ σ.applyLft).toLftCtx ∧
        BCAvoids (Γ.lift Ξ σ.applyLft).hidden τ := by
    intro τ hτ
    rw [← hliftBC Ξ] at hτ
    exact ⟨(hwL Ξ).allValid hτ, (hwL Ξ).avoids_of_allValid hτ⟩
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
        BC.Reorg D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν)
          (liftContext Γ.toBC Ξ σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
        PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
          (Γ.lift Ξ σ.applyLft) Ω_a' ν₀ S (Γ.toBC.live ∪ saved.lifetimeSet) := by
    have hτw := envAccess_wellFormed hwΩ ha
    have hraw := (compat_subst_of_closed (σ := σ) hD hcl (hw'.substSymbols θ).arityOk
      (hc.substSymbolsRec hτw.toL hw'.toL hτw.1.toLCv (BC.Value.ClosedIn.toLCv hw'.closed)
        θ).symm).symm
    have htw := subst_wellFormedV_of_full hσ _ (hτw.substSymbols θ)
    have htw' := hσ _ (hw'.substSymbols θ)
    have hc' := hraw.substSymbolsRec htw.toL htw'.toL htw.1.toLCv
      (BC.Value.ClosedIn.toLCv htw'.closed) (↑η)
    have hl'θ := (allValidLifetimes_substSymbols θ Ξ τ').mpr hl'
    have hlift := callee_allValid_subst hσty hfallback hcl hlV hl'θ
    have hl'' := (allValidLifetimes_substSymbols η _ _).mpr hlift
    obtain ⟨hl''R, hτ'avoid⟩ := hvalidR hl''
    have hg' := runtimeSource_access (↑η) θ hmV hg
    have ha' := runtimeSource_access (↑η) θ hmV ha
    simp only [runtimeSourceValue, BC.Value.substSymbols, BC.Value.subst, substCapa] at hg'
    simp only [substCapa] at ha'
    obtain ⟨guard, hga, hguard⟩ := hb.access hg'
    obtain rfl := hguard.eq_of_symbolic_right
    obtain ⟨v, haa, hτ⟩ := hb.access ha'
    obtain ⟨hgaR, -⟩ := haccR (fun β h => by cases h) hga
    obtain ⟨haaR, hvavoid⟩ := haccR (fun β h => by cases h) haa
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
      apply bcEnvWrite_avoids hwrite' hEavoid
      intro z hz hm
      cases b with
      | false =>
          simp only [Bool.false_eq_true, if_false, BC.Value.lifetimes, Finset.mem_union] at hm
          rcases hm with hm | hm
          · exact hτ'avoid z hz hm
          · exact hvavoid z hz hm
      | true =>
          simp only [if_true, BC.Value.lifetimes, Finset.mem_union] at hm
          rcases hm with hm | hm
          · exact hvavoid z hz hm
          · exact hτ'avoid z hz hm
    refine ⟨E_a, ?_, hb', (runtime_conditional_framed S b hi hν hv
      hgaR haaR hcv hl''R (htw'.substSymbols (↑η)) hwrite' hEH).rebase hagree⟩
    cases b with
    | false => exact .single (.addIfThenElseFalse hga haa hcv hl''
        (htw'.substSymbols (↑η)) hwrite' rfl)
    | true => exact .single (.addIfThenElseTrue hga haa hcv hl''
        (htw'.substSymbols (↑η)) hwrite' rfl)
  /- Reorg-Subtype, also reached by a Reorg-Subtype-Exists step hiding and revealing
     nothing. -/
  have hsubcase : ∀ {Ω'' : BC.Env}, BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω'' →
      BC.Env.AllValidLifetimes Ξ Ω'' →
      ∃ Ω_a',
        BC.Reorg D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν)
          (liftContext Γ.toBC Ξ σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω'') ∧
        PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
          (Γ.lift Ξ σ.applyLft) Ω_a' ν₀ S (Γ.toBC.live ∪ saved.lifetimeSet) := by
    intro Ω' hs hvalid
    have hwθ := env_wellFormed_substSymbols θ hwΩ
    have hsθ := envSubtype_renameSymbols θ hD hwΩ hs
    have hsraw := envSubtype_subst hD f_d.typeVars.toFinset hm
      (type_variable_forget_support f_d) (type_variable_names_support f_d)
      (callee_type_variable_forgettable hD hσty hw hl hf
        (fun _ hc => liftContext_caller_constraint hc))
      (callee_type_variable_wellFormed hσty hw) htypes
      (fun p hp => (hwθ p hp).toWF) hsθ
    have hsrawV := envSubtype_subst hD f_d.typeVars.toFinset hmV
      (type_variable_forget_support f_d) (type_variable_names_support f_d)
      (callee_type_variable_forgettable hD hσty hw hlV hfV
        (fun _ hc => liftContext_caller_constraint hc))
      (callee_type_variable_wellFormed hσty hw) htypes
      (fun p hp => (hwθ p hp).toWF) hsθ
    have hsB := envSubtype_renameSymbols (↑η) hD (env_wellFormed_subst hσ hwθ) hsraw
    have hsBV := envSubtype_renameSymbols (↑η) hD (env_wellFormed_subst hσ hwθ) hsrawV
    have hvalidB : BC.Env.AllValidLifetimes (liftContext Γ Ξ σ.applyLft)
        (runtimeSourceEnv η θ σ Ω') := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact (allValidLifetimes_substSymbols η _ _).mpr
        (callee_allValid_subst hσty hfallback hcl hl
          ((allValidLifetimes_substSymbols θ _ _).mpr (hvalid t ht)))
    have hvalidBV : BC.Env.AllValidLifetimes (liftContext Γ.toBC Ξ σ.applyLft)
        (runtimeSourceEnv η θ σ Ω') := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact (allValidLifetimes_substSymbols η _ _).mpr
        (callee_allValid_subst hσty hfallback hcl hlV
          ((allValidLifetimes_substSymbols θ _ _).mpr (hvalid t ht)))
    have hsactual := hb.subtype_leftV hD (actual_source_wellFormed hi ν) hws hsB
    have hsactualV := hb.subtype_leftV hD (actual_source_wellFormed hi ν) hws hsBV
    exact ⟨runtimeSourceEnv η θ σ Ω', .single (.subtype rfl hsactualV hvalidBV), .refl _,
      (runtime_subtype_framed S hi hν hv (hS.envSubtype hsactual)
        (fun p hp => hS.allValid (hvalidB p hp))
        (by
          have hΓw := hi.hiddenCtxWf.of_lift hΓh
          rw [← LftCtx.lift_toBC hΓw hσhid Ξ] at hvalidBV
          exact hi.hiddenCtxWf.envAvoids_of_allValid hvalidBV)).rebase hagree⟩
  /- Every step but Reorg-Subtype-Exists keeps the caller's hidden lifetimes. -/
  have hsame : (∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν)
        (liftContext Γ.toBC Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
        (Γ.lift Ξ' σ.applyLft) Ω_a' ν₀ S (Γ.toBC.live ∪ saved.lifetimeSet)) →
      ∃ Γ' : LftCtx, CallerVariant Γ₀ Γ Γ' σ ∧
        (∀ x ∈ Γ'.hidden, x ∈ Γ.hidden ∨ x ∈ hidePool) ∧
      ∃ Ω_a',
        BC.Reorg D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν)
          (liftContext Γ.toBC Ξ' σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
        PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
          (Γ'.lift Ξ' σ.applyLft) Ω_a' ν₀ S (Γ.toBC.live ∪ saved.lifetimeSet) :=
    fun h => ⟨Γ, .refl hΓw hσhid, fun _ hx => .inl hx, h⟩
  cases he with
  | @freshSymbolic s p π l hnew ha hwrite hΓ =>
      refine hsame ?_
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
      have ha' := runtimeSource_access (↑η) θ hmV ha
      simp only [runtimeSourceValue, BC.Value.substSymbols, BC.Value.subst, substCapa] at ha'
      obtain ⟨v, haa, hrel⟩ := hb.access ha'
      obtain rfl := hrel.eq_of_lit_right
      obtain ⟨haaR, -⟩ := haccR (fun β h => by cases h) haa
      have hw' := runtimeSource_write (σ := σ) (↑η) θ hwrite
      simp only [runtimeSourceValue, BC.Value.substSymbols, BC.Value.subst] at hw'
      obtain ⟨E_a, hwrite', hb'⟩ := hb.write (.refl rfl) hw'
      have hfresh' := hb.symbols ▸ hnew'
      exact ⟨E_a, .single (.freshSymbolic hfresh' haa hwrite' rfl), hb',
        (runtime_fresh_framed hi hν hv haaR hfresh' (hνavoid s) hwrite').rebase hagree⟩
  | addIfThenElseTrue hg ha hc hl' hw' hwrite hΓ =>
      refine hsame ?_
      subst Ξ'
      exact hcondition true hg ha hc hl' hw' hwrite
  | addIfThenElseFalse hg ha hc hl' hw' hwrite hΓ =>
      refine hsame ?_
      subst Ξ'
      exact hcondition false hg ha hc hl' hw' hwrite
  | subtype hΓ hs hvalid =>
      refine hsame ?_
      subst Ξ'
      exact hsubcase hs hvalid
  | @subtypeExists Α Β C Γ₁ Γ'' hΑ hΑfrozen hend hcons hΒ hC hΓ₁ hsub hΓ'' hall hΓ =>
      by_cases hΑΒ : Α = ∅ ∧ Β = ∅
      · /- Hiding and revealing nothing: `𝒞 = ∅`, both contexts are `Ξ` and the step is a
           Reorg-Subtype step. -/
        obtain ⟨rfl, rfl⟩ := hΑΒ
        have hCe : C = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
          obtain ⟨_, _, β, hβ, _⟩ := hC (Finset.mem_coe.mpr hc)
          exact Finset.notMem_empty β hβ
        subst hCe
        have hctx₁ : Γ₁.ctx = Ξ := by
          rw [hΓ₁]
          exact BC.LftCtx.ext (by simp) rfl (by simp)
        have hΓ''e : Γ'' = Ξ := by
          rw [hΓ'']
          exact BC.LftCtx.ext (by simp) rfl (by simp)
        rw [hΓ''e] at hall
        rw [hΓ, hΓ''e] at hsame
        rw [hΓ, hΓ''e]
        have hs := hsub.erase (by rw [hΓ₁]) (by rw [hΓ₁])
        rw [hctx₁] at hs
        exact hsame (hsubcase hs hall)
      /- Hiding or revealing: the callee's premises instantiate to those of a caller-level
         Reorg-Subtype-Exists step (`callee_subtypeExists_premises`), carried onto the actual
         environment by layout absorption (`BC.ExtEnvSubtype.layoutLeft`) and simulated in the
         lifted context (`runtime_subtypeExists_framed`); its outcome is the callee context of a
         caller variant (`CallerVariant.of_outcome`). -/
      have hfrz' : Ξ'.frozen = Ξ.frozen := by rw [hΓ, hΓ'']
      obtain ⟨Γ₁', hP⟩ := callee_subtypeExists_premises (Γ := LftCtx.ofBC Γ.toBC) (θ := θ)
        (Ξ' := Ξ') hD hσlft hσty hfallback hfresh.toBC hsig hw hlV heargsV hfV hwΩ
        ⟨hΑ, hΑfrozen, hend, hcons, hΒ, hC, by rw [hΓ₁], by rw [hΓ₁], by rw [hΓ₁],
          by rw [hΓ₁], by rw [hΓ₁], by rw [hΓ₁], hsub, by rw [hΓ, hΓ''], hfrz',
          by rw [hΓ, hΓ''], hΓ ▸ hall⟩
      have hwsθ : ∀ p ∈ (substEnv σ (Ω.substSymbols θ)).bindings,
          p.2.WellFormedV D Δ.toBC :=
        env_wellFormed_subst hσ (env_wellFormed_substSymbols θ hwΩ)
      have hPη := hP.substSymbols hD hwsθ η
      obtain ⟨ds, hds, hlay⟩ := BC.ExtEnvSubtype.layoutLeft hD hPη.tidy hb hPη.sub
        (actual_source_wellFormed hi ν) hws
      have hPa : SubtypeExistsPremises D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft)
          (E.toBCWithSymbols ν) (liftContext Γ.toBC Ξ' σ.applyLft) ⟨ds⟩
          (Α.image σ.applyLft) (Β.image σ.applyLft)
          (C.image (BC.LftConstraint.substLifetimes σ.applyLft)) Γ₁' :=
        { hPη with
          endable := fun hne => hb.symm.endable hD hws (actual_source_wellFormed hi ν)
            (hPη.endable hne)
          sub := hds
          valid := allValid_of_layout_bindings hlay hPη.valid }
      have hΒh : ∀ x ∈ Β.image σ.applyLft, x ∉ (Γ.lift Ξ σ.applyLft).hidden := by
        intro x hx hh
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx
        exact hσhid b hh
      have hPc := hPa
      rw [← hliftBC Ξ] at hPc
      have hΒs : ∀ x ∈ Β.image σ.applyLft, x ∉ saved.lifetimeSet := by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
        refine (hfresh.2 b fun hs => ?_).2.2.2
        have hm : b ∈ Β ∩ Ξ.lifetimes := Finset.mem_inter.mpr ⟨hb,
          by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inr (hsig b hs))⟩
        rw [hΒ] at hm
        exact Finset.notMem_empty b hm
      have hΑs : ∀ x ∈ Α.image σ.applyLft, x ∉ saved.lifetimeSet := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        refine (hfresh.2 a fun hs => ?_).2.2.2
        have hm : a ∈ Α ∩ Ξ.frozen := Finset.mem_inter.mpr ⟨ha, hsig a hs⟩
        rw [hΑfrozen] at hm
        exact Finset.notMem_empty a hm
      have hFlift : Γ.toBC.live ∪ saved.lifetimeSet ⊆
          saved.lifetimeSet ∪ (Γ.lift Ξ σ.applyLft).frozen := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨hl, hh⟩ := hΓw.toBC_live_iff.mp hx
          exact Finset.mem_union_right _ (LftCtx.lift_caller_frozen Ξ σ.applyLft hl hh)
        · exact Finset.mem_union_left _ hx
      obtain ⟨Γf, hΓf, hsf, hhid, hres⟩ :=
        runtime_subtypeExists_framed S hD hi rfl hν hf₀' hv hΒh hFlift hΒs hΑs hPc
      have hwo : Γf.HiddenCtxWf := by
        obtain ⟨_, _, _, hi', -⟩ := hres
        exact hi'.hiddenCtxWf
      have hσf : ∀ α, σ.applyLft α ∉ Γf.hidden := by
        intro α hα
        rcases hhid _ hα with hx | hx
        · exact hσhid α hx
        · by_cases hs : α ∈ f_d.lifetimes
          · have hfr : σ.applyLft α ∈ Γf.frozen := by
              rw [← hwo.toBC_frozen, hΓf]
              exact Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (hfrz' ▸ hsig α hs))
            have hm : σ.applyLft α ∈ Γf.hidden ∩ Γf.frozen := Finset.mem_inter.mpr ⟨hα, hfr⟩
            rw [hwo.2.1] at hm
            exact Finset.notMem_empty _ hm
          · exact hpool α hs hx
      obtain ⟨Γ', hvar, rfl⟩ := CallerVariant.of_outcome (Γ₀ := Γ₀) hwo hsf hΓf hσf
      exact ⟨Γ', hvar, hhid, ⟨ds⟩, .single hPa.directReorg, hlay, hres.rebase hagree⟩
  | equiv hle hge hΩ =>
      refine hsame ?_
      subst Ω'
      have hle' := liftContext_le hσlft hfresh
        (fun α ha => hle.1 α (Ξ.frozenLive (hsig α ha))) hle
      have hge' := liftContext_le hσlft hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hge
      have hleV : (liftContext Γ.toBC Ξ σ.applyLft).Le (liftContext Γ.toBC Ξ' σ.applyLft) :=
        liftContext_le (Γ := LftCtx.ofBC Γ.toBC) hσlft hfresh.toBC (fun α ha => hle.1 α (Ξ.frozenLive (hsig α ha))) hle
      have hgeV : (liftContext Γ.toBC Ξ' σ.applyLft).Le (liftContext Γ.toBC Ξ σ.applyLft) :=
        liftContext_le (Γ := LftCtx.ofBC Γ.toBC) hσlft hfresh.toBC (fun α ha => Ξ.frozenLive (hsig α ha)) hge
      have hleα : (Γ.lift Ξ σ.applyLft).Le (Γ.lift Ξ' σ.applyLft) :=
        LftCtx.lift_le hle' hle.2.1
      have hgeα : (Γ.lift Ξ' σ.applyLft).Le (Γ.lift Ξ σ.applyLft) :=
        LftCtx.lift_le hge' hge.2.1
      exact ⟨_, .single (.equiv hleV hgeV rfl), hb,
        E, ν, .single (.equiv hleα hgeα rfl), hi.equiv hleα hgeα (hliftc (Ξ₁ := Ξ')),
        hν, hagree, rfl, hv, .refl _⟩
  | freshLifetime hnew hΓ hΩ =>
      refine hsame ?_
      subst Ξ'; subst Ω'
      rename_i α
      have hn : ¬ BC.LftLive (Γ.lift Ξ σ.applyLft).toLftCtx (σ.applyLft α) :=
        fun h => hnew.1 ((liftContext_source_live_iff hσlft hfresh
          (fun β hb => Ξ.frozenLive (hsig β hb)) α).mp h)
      have hnV : ¬ BC.LftLive (liftContext Γ.toBC Ξ σ.applyLft) (σ.applyLft α) :=
        fun h => hnew.1 ((liftContext_source_live_iff (Γ := LftCtx.ofBC Γ.toBC) hσlft hfresh.toBC
          (fun β hb => Ξ.frozenLive (hsig β hb)) α).mp h)
      have hnew' : (Γ.lift Ξ σ.applyLft).toLftCtx.fresh (σ.applyLft α) := by
        refine ⟨hn, fun hf => hn ((Γ.lift Ξ σ.applyLft).frozenLive hf), ?_⟩
        intro c hc
        have hc' := (Γ.lift Ξ σ.applyLft).liveValid c hc
        exact ⟨fun he => hn (he ▸ hc'.1), fun he => hn (he ▸ hc'.2)⟩
      have hnewV : (liftContext Γ.toBC Ξ σ.applyLft).fresh (σ.applyLft α) := by
        refine ⟨hnV, fun hf => hnV ((liftContext Γ.toBC Ξ σ.applyLft).frozenLive hf), ?_⟩
        intro c hc
        have hc' := (liftContext Γ.toBC Ξ σ.applyLft).liveValid c hc
        exact ⟨fun he => hnV (he ▸ hc'.1), fun he => hnV (he ▸ hc'.2)⟩
      rw [liftContext_addLive, LftCtx.lift_addLive]
      exact ⟨_, .single (.freshLifetime hnewV rfl rfl), hb,
        E, ν, .single (.freshLifetime (Γ := Γ.lift Ξ σ.applyLft) hnew' rfl rfl), hi.addLive hnew',
        hν, hagree, rfl, hv, .refl _⟩
  | addConstraint ha hb' hΓ hΩ =>
      refine hsame ?_
      subst Ξ'; subst Ω'
      rename_i α β
      have ha' : BC.LftLive (liftContext Γ.toBC Ξ σ.applyLft) (σ.applyLft α) :=
        (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)
      have hb'' : BC.LftLive (liftContext Γ.toBC Ξ σ.applyLft) (σ.applyLft β) :=
        (liftContext_live _ _ _ _).mpr (Or.inr ⟨β, hb', rfl⟩)
      have haα : BC.LftLive (Γ.lift Ξ σ.applyLft).toBC (σ.applyLft α) := by
        rw [hliftBC Ξ]
        exact ha'
      have hbα : BC.LftLive (Γ.lift Ξ σ.applyLft).toBC (σ.applyLft β) := by
        rw [hliftBC Ξ]
        exact hb''
      have hcontext : liftContext Γ.toBC (Ξ.addConstraint ⟨α, β⟩) σ.applyLft =
          (liftContext Γ.toBC Ξ σ.applyLft).addConstraint ⟨σ.applyLft α, σ.applyLft β⟩ := by
        apply BC.LftCtx.ext
        · rfl
        · rfl
        · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.addConstraint,
            BC.LftConstraint.substLifetimes]
      rw [hcontext, LftCtx.lift_addConstraint Γ Ξ σ.applyLft α β ha hb' haα hbα]
      exact ⟨_, .single (.addConstraint ha' hb'' rfl rfl), hb,
        E, ν, .single (.addConstraint haα hbα rfl rfl), hi.addConstraint haα hbα,
        hν, hagree, rfl, hv, .refl _⟩
  | @collapseLifetimes ρ α β hmap heq hnot hfixed hΓ hΩ =>
      refine hsame ?_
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
      have hnotL : σ.applyLft α ∉ (liftContext Γ Ξ σ.applyLft).frozen := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · exact (hfresh.2 α ha).1 h
        · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.mp h
          exact hnot ((off_signature_subst_unique hσlft hfresh ha he) ▸ hγ)
      have hnot' : σ.applyLft α ∉ (Γ.lift Ξ σ.applyLft).frozen :=
        fun h => hnotL (LftCtx.lift_frozen_sub Γ Ξ σ.applyLft h)
      have hnotV : σ.applyLft α ∉ (liftContext Γ.toBC Ξ σ.applyLft).frozen := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · exact (hfresh.2 α ha).1 (LftCtx.toBC_live_subset Γ h)
        · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.mp h
          exact hnot ((off_signature_subst_unique hσlft hfresh ha he) ▸ hγ)
      have hmap' : ρ' (σ.applyLft α) = σ.applyLft β := by simp only [ρ', if_pos rfl]
      have hfix' : ∀ γ ≠ σ.applyLft α, ρ' γ = γ := fun γ hn => if_neg hn
      have hfixFrozen : ∀ γ ∈ (Γ.lift Ξ σ.applyLft).frozen, ρ' γ = γ :=
        fun γ hγ => hfix' γ (fun he => hnot' (he ▸ hγ))
      have heq' : BC.LftEq (Γ.lift Ξ σ.applyLft).toLftCtx
          (some (σ.applyLft α)) (some (σ.applyLft β)) :=
        ⟨hS.ctxLe.lftLe (hm.le heq.1), hS.ctxLe.lftLe (hm.le heq.2)⟩
      have heqV : BC.LftEq (liftContext Γ.toBC Ξ σ.applyLft)
          (some (σ.applyLft α)) (some (σ.applyLft β)) :=
        ⟨hmV.le heq.1, hmV.le heq.2⟩
      have hρhid : ∀ a b, ρ' a = ρ' b → a ∈ Γ.hidden → a = b := by
        intro a b hab hah
        have hfa : ρ' a = a := hcaller a (hΓh hah)
        by_cases hb : b = σ.applyLft α
        · subst hb
          rw [hfa, hmap'] at hab
          exact absurd (hab ▸ hah) (hσhid β)
        · rw [hfa, hfix' b hb] at hab
          exact hab
      have hfixHF : ∀ γ ∈ (Γ.lift Ξ σ.applyLft).hiddenFrozen.frozen, ρ' γ = γ := by
        intro γ hγ
        rcases Finset.mem_union.mp hγ with hγ | hγ
        · exact hfixFrozen γ hγ
        · exact hcaller γ (hΓh hγ)
      obtain ⟨ρs, hρs⟩ := hsaved
      have hframe : FrameStep (Γ.toBC.live ∪ saved.lifetimeSet) E (E.substLifetimes ρ') := by
        by_cases hkeep : (saved.substLifetimes ρs).substLifetimes ρ' = saved.substLifetimes ρs
        · exact .of_transport (rename_caller_frameTransport hi hfixHF hρs hkeep)
        · -- TODO(selfref): O9 Phase B (`reports/report-reveal.md` Checkpoints 38 §2 and 41) BC Reorg-CollapseLifetimes in a callee body of a lifetime `α` whose instantiation `σ(α)` is a twisted image `ρ(x)` of a lifetime `x` of the saved caller frames (`callee_match_reveal`). The lifted collapse is not injective, so no permutation transports the outer frames when `σ(β)` also occurs in them or is visible in the caller. Relaxing the BC-view clause of `BindingTransport` to layout equivalence (with a re-annotating Reorg-Subtype at the callee's exit) covers the `⊥` annotations only: `σ(α)` can also be the current lifetime of a hidden loan of a caller frame, a kept head (`Value.headLifetimes`), and the heads clause `InitsTransport.heads` (consumed at Eval-CallPtr-Body-Return through `OutcomeCallerFrame.of_return_mem`, at the lifetimes live at the call) is not kept by the collapse nor restorable at the exit. Closing it needs a further owner decision on that clause.
          sorry
      obtain ⟨E_a, hbc, hrel, hrt⟩ :=
        runtimeSource_lifetime_step (↑η) θ S hD hws hcomm hcaller
          (typeVariables_rename_fixed hσty hfallback hargs) hΓh hi hν hf₀' hv hb
          (LftSubstCompat.of_collapse hmap' heq' hfix') hfixFrozen hρhid hframe
          (.collapseLifetimes hmap' heq' hnot' hfix' rfl rfl)
          (.collapseLifetimes hmap' heqV hnotV hfix' rfl rfl)
      exact ⟨E_a, hbc, hrel, hrt.rebase hagree⟩
  | @substLifetimes ρ hinj hfixed hΓ hΩ =>
      refine hsame ?_
      subst Ξ'; subst Ω'
      obtain ⟨ρ', hinj', hcomm, hcaller, hargs, hsavedFix⟩ :=
        exists_renaming_lift hσlft hfresh hinj
          (fun α ha => hfixed α (hsig α ha))
      have hfixLift : ∀ α ∈ (Γ.lift Ξ σ.applyLft).frozen, ρ' α = α := by
        intro α ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact hcaller α (Γ.freeze.frozenLive ha)
        · obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp ha
          rw [hcomm β, hfixed β hb]
      have hfixLiftV : ∀ α ∈ (liftContext Γ.toBC Ξ σ.applyLft).frozen, ρ' α = α := by
        intro α ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact hcaller α (LftCtx.toBC_live_subset Γ ha)
        · obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp ha
          rw [hcomm β, hfixed β hb]
      obtain ⟨E_a, hbc, hrel, hrt⟩ :=
        runtimeSource_lifetime_step (↑η) θ S hD hws hcomm hcaller
          (typeVariables_rename_fixed hσty hfallback hargs) hΓh hi hν hf₀' hv hb
          (LftSubstCompat.of_injective hinj') hfixLift
          (fun a b hab _ => hinj' hab)
          (FrameStep.of_injective hinj' fun a ha => by
            rcases Finset.mem_union.mp ha with ha | ha
            · exact hcaller a (LftCtx.toBC_live_subset Γ ha)
            · exact hsavedFix a ha)
          (.substLifetimes hinj' hfixLift rfl rfl) (.substLifetimes hinj' hfixLiftV rfl rfl)
      exact ⟨E_a, hbc, hrel, hrt.rebase hagree⟩
  | endLifetimes hg hend hfinish hΓ =>
      refine hsame ?_
      subst Ξ'
      rename_i Alpha
      have hwθ := env_wellFormed_substSymbols θ hwΩ
      have hgroup := liftContext_noOutliveFrozen hσlft hfresh hsig hg
      have hgroupV : BC.NoOutliveFrozen (liftContext Γ.toBC Ξ σ.applyLft)
          (Alpha.image σ.applyLft) :=
        liftContext_noOutliveFrozen (Γ := LftCtx.ofBC Γ.toBC) hσlft hfresh.toBC hsig hg
      have hendθ := hend.substSymbolsRec hD (fun p hp => (hwΩ p hp).toL)
        (fun p hp => (hwΩ p hp).1) θ
      have hendraw : BC.Endable D Δ.toBC
          ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (substEnv σ (Ω.substSymbols θ)) := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact callee_endable_subst hD hσlft hσty hfallback hfresh hsig hg
          hw hl heargs hf (hwθ q hq).toLayout (hendθ q hq)
      have hendrawV : BC.Endable D Δ.toBC
          ((liftContext Γ.toBC Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (substEnv σ (Ω.substSymbols θ)) := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact callee_endable_subst (Γ := LftCtx.ofBC Γ.toBC) hD hσlft hσty hfallback hfresh.toBC hsig hg
          hw hlV heargsV hfV (hwθ q hq).toLayout (hendθ q hq)
      have hfinishθ := hfinish.substSymbols θ
      have hfinishraw : BC.Env.EndLifetimes D
          ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (substEnv σ (Ω.substSymbols θ)) (substEnv σ (Ω'.substSymbols θ)) := by
        exact map_source_relation
          (fun _ _ hs ha => ⟨hs.1,
            callee_endLifetimes_subst hD hσlft hσty hfallback hfresh hsig hg hw hl hcl _ hZ
              ha hs.2⟩)
          hfinishθ (fun p hp => (hwθ p hp).arityOk)
      have hfinishrawV : BC.Env.EndLifetimes D
          ((liftContext Γ.toBC Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (substEnv σ (Ω.substSymbols θ)) (substEnv σ (Ω'.substSymbols θ)) := by
        exact map_source_relation
          (fun _ _ hs ha => ⟨hs.1,
            callee_endLifetimes_subst (Γ := LftCtx.ofBC Γ.toBC) hD hσlft hσty hfallback hfresh.toBC hsig hg hw hlV hcl
              _ hZ ha hs.2⟩)
          hfinishθ (fun p hp => (hwθ p hp).arityOk)
      have hendB := hendraw.substSymbolsRec hD
        (fun p hp => (env_wellFormed_subst hσ hwθ p hp).toL)
        (fun p hp => (env_wellFormed_subst hσ hwθ p hp).1) (↑η)
      have hendBV := hendrawV.substSymbolsRec hD
        (fun p hp => (env_wellFormed_subst hσ hwθ p hp).toL)
        (fun p hp => (env_wellFormed_subst hσ hwθ p hp).1) (↑η)
      have hfinishB := hfinishraw.substSymbols (↑η)
      have hfinishBV := hfinishrawV.substSymbols (↑η)
      have hendactual : BC.Endable D Δ.toBC
          ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (E.toBCWithSymbols ν) :=
        hb.symm.endable hD hws (actual_source_wellFormed hi ν) hendB
      have hendactualV : BC.Endable D Δ.toBC
          ((liftContext Γ.toBC Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (E.toBCWithSymbols ν) :=
        hb.symm.endable hD hws (actual_source_wellFormed hi ν) hendBV
      have hfinishactual : BC.Env.EndLifetimes D
          ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (E.toBCWithSymbols ν) (runtimeSourceEnv η θ σ Ω') :=
        hb.endLifetimes_left hfinishB
      have hfinishactualV : BC.Env.EndLifetimes D
          ((liftContext Γ.toBC Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (E.toBCWithSymbols ν) (runtimeSourceEnv η θ σ Ω') :=
        hb.endLifetimes_left hfinishBV
      have hdisj : Alpha.image σ.applyLft ∩ (Γ.lift Ξ σ.applyLft).hidden = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro γ hγ
        obtain ⟨hγa, hγh⟩ := Finset.mem_inter.mp hγ
        obtain ⟨α, -, rfl⟩ := Finset.mem_image.mp hγa
        exact hσhid α hγh
      have hSk := hS.killSet (Alpha.image σ.applyLft)
      have hrt : PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
          ((Γ.lift Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (runtimeSourceEnv η θ σ Ω') ν S (Γ.toBC.live ∪ saved.lifetimeSet) :=
        runtime_end_framed (Γ := Γ.lift Ξ σ.applyLft) S hi hν hf₀' hv
          (hS.noOutliveFrozen (LftCtx.lift_frozen_sub Γ Ξ σ.applyLft) hgroup) hdisj
          (hSk.envEndable hendactual) (hSk.envEndLifetimes hfinishactual)
      have hbc : BC.Reorg D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν)
          ((liftContext Γ.toBC Ξ σ.applyLft).endLifetimes (Alpha.image σ.applyLft))
          (runtimeSourceEnv η θ σ Ω') :=
        .single (.endLifetimes hgroupV hendactualV hfinishactualV rfl)
      have hresult := And.intro hbc (And.intro (BC.Env.LayoutEquivalent.refl (D := D)
        (runtimeSourceEnv η θ σ Ω')) (hrt.rebase hagree))
      have hkeep : (Γ.lift Ξ σ.applyLft).hidden ⊆
          ((Γ.lift Ξ σ.applyLft).toLftCtx.killSet (Alpha.image σ.applyLft)).live :=
        fun η hη => hi.core.hiddenWf.hidden_live_killSet hdisj η hη
      have hctxα : (Γ.lift Ξ σ.applyLft).killSet (Alpha.image σ.applyLft) =
          Γ.lift (Ξ.killSet Alpha) σ.applyLft :=
        LftCtx.lift_killSet hσhid (liftContext_killSet hσlft hfresh hsig hg) hkeep
      have hkV : (liftContext Γ.toBC Ξ σ.applyLft).killSet (Alpha.image σ.applyLft) =
          liftContext Γ.toBC (Ξ.killSet Alpha) σ.applyLft :=
        liftContext_killSet (Γ := LftCtx.ofBC Γ.toBC) hσlft hfresh.toBC hsig hg
      rw [← hkV, ← hctxα]
      exact ⟨_, hresult⟩

end BorrowCheck.LLBCA.Call
