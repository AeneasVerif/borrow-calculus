module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedRuntimeReorganization
public import BorrowCheck.LLBCA.Proofs.RenSubst


@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Execute one actual source step after its checking identities have been
    separated from inserted caller images. The runtime namespace may already
    differ from the entry namespace, but still agrees on the caller support. -/
theorem callee_directReorg_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ Ξ' : BC.LftCtx} {Φ : Nat → Finset Lifetime}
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
    (he : BC.DirectReorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
        (liftContext Γ Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ Ξ σ.applyLft) E
        (liftContext Γ Ξ' σ.applyLft) Ω_a' ν₀ S :=
  callee_runtime_direct η θ hD hσlft hσty hfallback hfresh hfull hsig hw hl heargs hf
    hσ hΓ₀ hθ himages hη havoid hν hagree hwΩ hi hb hv he

/-- Compose the actual prepared source trace through arbitrary intermediate
    runtime namespaces. Every step retains the full invariant, exact selected
    checking image, frozen payloads, caller frames and fixed support agreement. -/
theorem callee_reorg_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ Ξ' : BC.LftCtx} {Φ : Nat → Finset Lifetime}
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
    (he : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    (∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
        (liftContext Γ Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ Ξ σ.applyLft) E
        (liftContext Γ Ξ' σ.applyLft) Ω_a' ν₀ S) ∧
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
    (∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
  have key : ∀ {a b : BC.LftCtx × BC.Env},
      Relation.ReflTransGen (fun a b : BC.LftCtx × BC.Env =>
        BC.DirectReorg D f_d.tyVarCtx a.1 a.2 b.1 b.2) a b →
      (∀ α ∈ f_d.lifetimes, α ∈ a.1.frozen) →
      (∀ p ∈ a.2.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      ∀ (E : Env) (ν : SymbolicId → SymbolicId),
      Function.Injective ν → NamespaceAgrees S ν₀ ν →
      Env.SimInvariant D Δ (liftContext Γ a.1 σ.applyLft) [] E →
      BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (runtimeSourceEnv η θ σ a.2) →
      (∀ p ∈ E.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ₀) →
      (∃ Ω_a',
        BC.Reorg D Δ.toBC (liftContext Γ a.1 σ.applyLft) (E.toBCWithSymbolicIds ν)
          (liftContext Γ b.1 σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ b.2) ∧
        PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ a.1 σ.applyLft) E
          (liftContext Γ b.1 σ.applyLft) Ω_a' ν₀ S) ∧
      (∀ α ∈ f_d.lifetimes, α ∈ b.1.frozen) ∧
      (∀ p ∈ b.2.bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
    intro a b hr
    induction hr with
    | refl =>
        intro hs hw E ν hn ha hi hb hv
        exact ⟨⟨E.toBCWithSymbolicIds ν, .refl, hb,
          E, ν, .refl, hi, hn, ha, rfl, hv, .refl _, fun _ _ _ hP3 => ⟨.refl _ _, hP3⟩,
          Env.NCarryR_m262B.refl _ _, Env.RCarryB_m342.refl _ _, Env.SynCarry_m372B.refl _ _⟩, hs,
          hw⟩
    | @tail b c hpre hstep ih =>
        intro hs hws E ν hn ha hi hb hv
        obtain ⟨⟨B, hbc, hbB, E_i, ν_i, hrt, hi_i, hn_i, ha_i, hbi, hv_i, hf_i, hk_i, hN_i, hR_i,
          hS_i⟩, hs_i, hw_i⟩ := ih hs hws E ν hn ha hi hb hv
        rw [← hbi] at hbB
        obtain ⟨C, hbc', hbC, E_f, ν_f, hrt', hi_f, hn_f, ha_f, hbf, hv_f, hf_f, hk_f, hN_f, hR_f,
          hS_f⟩ :=
          callee_directReorg_realization η θ hD hσlft hσty hfallback hfresh hfull hs_i hw hl
            heargs hf hσ hΓ₀ hθ himages hη havoid hn_i ha_i hw_i hi_i hbB hv_i hstep
        rw [hbi] at hbc'
        refine ⟨⟨C, hbc.trans hbc', hbC,
          E_f, ν_f, hrt.trans hrt', hi_f, hn_f, ha_f, hbf, hv_f,
          hf_i.trans (hf_f.mono fun x hx => (Reorg.keepsFrozen hrt).1 x hx),
          fun L hL hΦ hP3 =>
            have h₁ := hk_i L hL hΦ hP3
            have h₂ := hk_f L (fun k _ ha => (Reorg.keepsFrozen hrt).1 _ (hL k ha)) hΦ h₁.2
            ⟨h₁.1.trans h₂.1, h₂.2⟩,
          hN_i.trans (hN_f.mono fun x hx => (Reorg.keepsFrozen hrt).1 x hx),
          hR_i.trans_m342 hN_i (hR_f.mono_m342 fun x hx => (Reorg.keepsFrozen hrt).1 x hx),
          hS_i.trans (hS_f.mono fun x hx => (Reorg.keepsFrozen hrt).1 x hx)⟩,
          ?_, LLBCA.Call.directReorg_wellFormed_full hD hstep hw_i⟩
        intro α hα
        rw [directReorg_frozen_eq hstep]
        exact hs_i α hα
  exact key he.toRTG hsig hwΩ E ν hν hagree hi hb hv

theorem callee_runtime_reorg
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ Ξ' : BC.LftCtx} {Φ : Nat → Finset Lifetime}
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
    (he : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
        (liftContext Γ Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ Ξ σ.applyLft) E
        (liftContext Γ Ξ' σ.applyLft) Ω_a' ν₀ S :=
  (callee_reorg_realization η θ hD hσlft hσty hfallback hfresh hfull hsig hw hl heargs hf
    hσ hΓ₀ hθ himages hη havoid hν hagree hwΩ hi hb hv he).1

end BorrowCheck.LLBCA.Call
