module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceRenaming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Reorganization.BodyReorgTransport

@[expose] public section

namespace BorrowCheck.LLBCA.Call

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

/-- Execute an actual SOURCE-callee direct reorganization, retaining the
constructed lifted-map choices and the complete caller transport. -/
theorem callee_directReorg_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved Ω : Env} {Ω_s Ω_s' : BC.Env}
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
    (ha : ∀ p ∈ Ω_s.bindings, p.2.ArityOk D)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live)
    (hinv : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] Ω)
    (himage : Ω.toBC = substEnv σ Ω_s)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hsaved : FrameTransport saved Ω.outFrames)
    (h : BC.DirectReorg D f_d.tyVarCtx Ξ Ω_s Ξ' Ω_s') :
    ReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) Ω
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω_s') := by
  have hsigLive : ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ α :=
    fun α ha => Ξ.frozenLive (hsig α ha)
  have hf₀ : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen :=
    fun α ha => liftContext_caller_frozen Γ Ξ σ.applyLft (hΓ₀ ha)
  cases h with
  | freshSymbolic =>
      /- TODO: The unchanged conclusion is false under all original call premises.
         Tests/SymbolicTwentyFourthCounterexamples.lean:
         source_call_freshSymbolic_refutes_framed_realization constructs the full
         premises and rules out every finite framed exact-image endpoint. -/
      sorry
  | addIfThenElseTrue =>
      /- TODO: Tests/SymbolicTwentyFourthCounterexamples.lean:
         source_call_conditional_refutes_framed_realization true satisfies every
         original call premise, including frozen shared payloads, and negates the
         entire ReorgFrameResult, not just a direct conditional step. -/
      sorry
  | addIfThenElseFalse =>
      /- TODO: Tests/SymbolicTwentyFourthCounterexamples.lean:
         source_call_conditional_refutes_framed_realization false gives the
         complete-premise, all-finite-reorganization counterexample. -/
      sorry
  | subtype hΓ hs hv =>
      subst Ξ'
      have hs' : BC.EnvSubtype D Δ.toBC (liftContext Γ Ξ σ.applyLft)
          (substEnv σ Ω_s) (substEnv σ Ω_s') :=
        envSubtype_subst hD f_d.typeVars.toFinset
          (liftContext_source_morphism hσlft hfresh hsigLive)
          (type_variable_forget_support f_d)
          (callee_type_variable_forgettable hD hσty hw hl hf
            (fun _ hc => liftContext_caller_constraint hc)) ha hs
      have hv' : BC.Env.AllValidLifetimes (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω_s') := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact callee_allValid_subst hσty hfallback hl (hv q hq)
      rw [← himage] at hs'
      exact reorganization_subtype_frameTransport hinv hvars hs' hv'
  | equiv hle hge hΩ =>
      subst Ω_s'
      rw [← himage]
      exact reorganization_equiv_frameTransport hinv hvars
        (liftContext_le hσlft hfresh (fun α ha => hle.1 α (hsigLive α ha)) hle)
        (liftContext_le hσlft hfresh hsigLive hge)
  | freshLifetime hnew hΓ hΩ =>
      subst Ξ'
      subst Ω_s'
      rename_i α
      have hn : ¬ BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft α) :=
        fun hx => hnew.1 ((liftContext_source_live_iff hσlft hfresh hsigLive α).mp hx)
      have hfresh' : (liftContext Γ Ξ σ.applyLft).fresh (σ.applyLft α) := by
        refine ⟨hn, fun hf => hn ((liftContext Γ Ξ σ.applyLft).frozenLive hf), ?_⟩
        intro c hc
        have hc' := (liftContext Γ Ξ σ.applyLft).liveValid c hc
        exact ⟨fun he => hn (he ▸ hc'.1), fun he => hn (he ▸ hc'.2)⟩
      rw [liftContext_addLive, ← himage]
      exact reorganization_freshLifetime_frameTransport hinv hvars hfresh'
  | addConstraint hα hβ hΓ hΩ =>
      subst Ξ'
      subst Ω_s'
      rename_i α β
      have hα' : BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft α) :=
        (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, hα, rfl⟩)
      have hβ' : BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft β) :=
        (liftContext_live _ _ _ _).mpr (Or.inr ⟨β, hβ, rfl⟩)
      have hcontext : liftContext Γ (Ξ.addConstraint ⟨α, β⟩) σ.applyLft =
          (liftContext Γ Ξ σ.applyLft).addConstraint ⟨σ.applyLft α, σ.applyLft β⟩ := by
        apply BC.LftCtx.ext
        · rfl
        · rfl
        · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.addConstraint,
            BC.LftConstraint.substLifetimes]
      rw [hcontext, ← himage]
      exact reorganization_addConstraint_frameTransport hinv hvars hα' hβ'
  | collapseLifetimes hmap heq hnot hfixed hΓ hΩ =>
      subst Ξ'
      subst Ω_s'
      exact callee_collapse_realization hσlft hσty hfallback hfresh hsig hΓ₀ hinv
        himage hvars hsaved hmap heq hnot hfixed
  | substLifetimes hinj hfixed hΓ hΩ =>
      subst Ξ'
      subst Ω_s'
      exact callee_rename_realization hσlft hσty hfallback hfresh hsig hΓ₀ hinv
        himage hvars hsaved hinj hfixed
  | endLifetimes hgroup he hfinish hΓ =>
      subst Ξ'
      rename_i Alpha
      have hgroup' := liftContext_endable hσlft hfresh hsig hgroup
      have he' : BC.Endable D Δ.toBC
          ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (substEnv σ Ω_s) := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact callee_endable_subst hD hσlft hσty hfallback hfresh hsig hgroup
          hw hl heargs hf (ha q hq) (he q hq)
      have hend : BC.Env.EndLifetimes D
          ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
          (substEnv σ Ω_s) (substEnv σ Ω_s') := by
        unfold BC.Env.EndLifetimes at hfinish ⊢
        exact map_source_relation
          (fun _ _ hs ha => ⟨hs.1,
            callee_endLifetimes_subst hD hσlft hσty hfallback hfresh hsig hgroup hl ha hs.2⟩)
          hfinish ha
      rw [← himage] at he' hend
      have hresult :=
        reorganization_endLifetimes_frameTransport hf₀ hinv hgroup' he' hend hvars
      change ReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) Ω
        ((liftContext Γ Ξ σ.applyLft).killSet (Alpha.image σ.applyLft))
        (substEnv σ Ω_s') at hresult
      rw [liftContext_killSet hσlft hfresh hsig hgroup] at hresult
      exact hresult

/-- Execute the actual source closure. Intermediate source typing/signature
facts and accumulated caller transports are derived along the real trace. -/
theorem callee_reorg_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved Ω : Env} {Ω_s Ω_s' : BC.Env}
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
    (hΩ : ∀ p ∈ Ω_s.bindings, p.2.WellFormed D f_d.tyVarCtx)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live)
    (hinv : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] Ω)
    (himage : Ω.toBC = substEnv σ Ω_s)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hsaved : FrameTransport saved Ω.outFrames)
    (h : BC.Reorg D f_d.tyVarCtx Ξ Ω_s Ξ' Ω_s') :
    ReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) Ω
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω_s') ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
      (∀ p ∈ Ω_s'.bindings, p.2.WellFormed D f_d.tyVarCtx) := by
  have key : ∀ {s t : BC.LftCtx × BC.Env},
      Relation.ReflTransGen (fun s t : BC.LftCtx × BC.Env =>
        BC.DirectReorg D f_d.tyVarCtx s.1 s.2 t.1 t.2) s t →
      (∀ α ∈ f_d.lifetimes, α ∈ s.1.frozen) →
      (∀ p ∈ s.2.bindings, p.2.WellFormed D f_d.tyVarCtx) →
      ∀ {E : Env},
      Env.SimInvariant D Δ (liftContext Γ s.1 σ.applyLft) [] E →
      E.toBC = substEnv σ s.2 →
      (∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
      FrameTransport saved E.outFrames →
      ReorgFrameResult D Δ Γ₀ (liftContext Γ s.1 σ.applyLft) E
        (liftContext Γ t.1 σ.applyLft) (substEnv σ t.2) ∧
        (∀ α ∈ f_d.lifetimes, α ∈ t.1.frozen) ∧
        (∀ p ∈ t.2.bindings, p.2.WellFormed D f_d.tyVarCtx) := by
    intro s t hr
    induction hr with
    | refl =>
        intro hs hw E hi hb hv hframe
        exact ⟨⟨E, .refl, hi, hb, hv, FrameTransport.refl _⟩, hs, hw⟩
    | @tail t u hpre hstep ih =>
        intro hs hw₀ E hi hb hv hframe
        obtain ⟨⟨E', hpre', hi', hb', hv', hframe'⟩, hs', hw'⟩ :=
          ih hs hw₀ hi hb hv hframe
        obtain ⟨E'', hstep', hi'', hb'', hv'', hframe''⟩ :=
          callee_directReorg_realization hD hσlft hσty hfallback hfresh hs'
            hw hl heargs hf (fun p hp => (hw' p hp).arityOk) hΓ₀ hi' hb' hv'
            (hframe.trans hframe') hstep
        refine ⟨⟨E'', hpre'.trans hstep', hi'', hb'', hv'', hframe'.trans hframe''⟩,
          ?_, directReorg_wellFormed hD hstep hw'⟩
        intro α ha
        rw [directReorg_frozen_eq hstep]
        exact hs' α ha
  exact key h hsig hΩ hinv himage hvars hsaved

end BorrowCheck.LLBCA.Call
