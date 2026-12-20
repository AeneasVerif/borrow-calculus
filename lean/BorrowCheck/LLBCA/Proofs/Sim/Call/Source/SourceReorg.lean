module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedRuntimeReorganization
public import BorrowCheck.LLBCA.Proofs.RenSubst


@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Execute one actual source step after its checking identities have been
    separated from inserted caller images. The runtime namespace may already
    differ from the entry namespace, but still agrees on the caller support. -/
theorem callee_directReorg_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ_l Γ_rt Ξ Ξ' : BC.LftCtx}
    {Φ : Nat → Finset Lifetime}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved E : Env} {Ω Ω' : BC.Env}
    {ν₀ ν : SymbolicId → SymbolicId} {S : Finset SymbolicId}
    (η : Equiv.Perm SymbolicId) (θ : SymbolicId → SymbolicId)
    (hD : D.WellFormed)
    (hcons_caller : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ_l αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ_bc)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ_bc)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ_bc ∅ false τ)
    (hσ : ∀ τ : BC.Ty, τ.WellFormed D f_d.tyVarCtx → (τ.subst σ).WellFormed D Δ.toBC)
    (hΓ₀ : Γ₀.frozen ⊆ Γ_l.live)
    (hθ : Function.Injective θ)
    (himages : ∀ a, (σ.applyTy a).symbolicIds ⊆ S)
    (hη : NamespaceAgrees S ν₀ η)
    (havoid : ∀ s, η (θ s) ∉ S.image ν₀)
    (hν : Function.Injective ν) (hagree : NamespaceAgrees S ν₀ ν)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hcons : BC.LftCtx.ConservativeExt (liftContext Γ_bc Ξ σ.applyLft) Γ_rt)
    (hfrz_rt : Γ_rt.frozen = Γ_l.live ∪ (liftContext Γ_bc Ξ σ.applyLft).frozen)
    (hiso : Env.UpIsolated (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E)
    (hvalid_bc : BC.Env.ValidLifetimes (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν))
    (houter : ∀ x v, (BC.Binder.named x, v) ∈ E.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live)
    (hi : Env.SimInvariant D Δ Γ_rt [] E)
    (hb : BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (runtimeSourceEnv η θ σ Ω))
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (he : BC.DirectReorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
        (liftContext Γ_bc Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E
        (liftContext Γ_bc Ξ' σ.applyLft) Ω_a' ν₀ S :=
  callee_runtime_direct η θ hD hcons_caller hσlft hσty hfallback hfresh hfull hsig hw hl heargs hf
    hσ hΓ₀ hθ himages hη havoid hν hagree hwΩ hcons hfrz_rt hiso hvalid_bc houter hi hb hv he

/-- Compose the actual prepared source trace through arbitrary intermediate
    runtime namespaces and decoupled runtime contexts. -/
theorem callee_reorg_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ_l Γ_rt Ξ Ξ' : BC.LftCtx}
    {Φ : Nat → Finset Lifetime}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved E : Env} {Ω Ω' : BC.Env}
    {ν₀ ν : SymbolicId → SymbolicId} {S : Finset SymbolicId}
    (η : Equiv.Perm SymbolicId) (θ : SymbolicId → SymbolicId)
    (hD : D.WellFormed)
    (hcons_caller : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ_l αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ_bc)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ_bc)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ_bc ∅ false τ)
    (hσ : ∀ τ : BC.Ty, τ.WellFormed D f_d.tyVarCtx → (τ.subst σ).WellFormed D Δ.toBC)
    (hΓ₀ : Γ₀.frozen ⊆ Γ_l.live)
    (hθ : Function.Injective θ)
    (himages : ∀ a, (σ.applyTy a).symbolicIds ⊆ S)
    (hη : NamespaceAgrees S ν₀ η)
    (havoid : ∀ s, η (θ s) ∉ S.image ν₀)
    (hν : Function.Injective ν) (hagree : NamespaceAgrees S ν₀ ν)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hcons : BC.LftCtx.ConservativeExt (liftContext Γ_bc Ξ σ.applyLft) Γ_rt)
    (hfrz_rt : Γ_rt.frozen = Γ_l.live ∪ (liftContext Γ_bc Ξ σ.applyLft).frozen)
    (hiso : Env.UpIsolated (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E)
    (hvalid_bc : BC.Env.ValidLifetimes (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν))
    (houter : ∀ x v, (BC.Binder.named x, v) ∈ E.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live)
    (hi : Env.SimInvariant D Δ Γ_rt [] E)
    (hb : BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (runtimeSourceEnv η θ σ Ω))
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (he : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    (∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
        (liftContext Γ_bc Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E
        (liftContext Γ_bc Ξ' σ.applyLft) Ω_a' ν₀ S) ∧
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
    (∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
  have key : ∀ {a b : BC.LftCtx × BC.Env},
      Relation.ReflTransGen (fun a b : BC.LftCtx × BC.Env =>
        BC.DirectReorg D f_d.tyVarCtx a.1 a.2 b.1 b.2) a b →
      (∀ α ∈ f_d.lifetimes, α ∈ a.1.frozen) →
      (∀ p ∈ a.2.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      ∀ (Γ_rt : BC.LftCtx) (E : Env) (ν : SymbolicId → SymbolicId),
      Function.Injective ν → NamespaceAgrees S ν₀ ν →
      BC.LftCtx.ConservativeExt (liftContext Γ_bc a.1 σ.applyLft) Γ_rt →
      Γ_rt.frozen = Γ_l.live ∪ (liftContext Γ_bc a.1 σ.applyLft).frozen →
      Env.UpIsolated (liftContext Γ_bc a.1 σ.applyLft) Γ_rt E →
      BC.Env.ValidLifetimes (liftContext Γ_bc a.1 σ.applyLft) (E.toBCWithSymbolicIds ν) →
      (∀ x v, (BC.Binder.named x, v) ∈ E.outFrames.bindings →
        ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live) →
      Env.SimInvariant D Δ Γ_rt [] E →
      BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (runtimeSourceEnv η θ σ a.2) →
      (∀ p ∈ E.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ₀) →
      (∃ Ω_a',
        BC.Reorg D Δ.toBC (liftContext Γ_bc a.1 σ.applyLft) (E.toBCWithSymbolicIds ν)
          (liftContext Γ_bc b.1 σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ b.2) ∧
        PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ_bc a.1 σ.applyLft) Γ_rt E
          (liftContext Γ_bc b.1 σ.applyLft) Ω_a' ν₀ S) ∧
      (∀ α ∈ f_d.lifetimes, α ∈ b.1.frozen) ∧
      (∀ p ∈ b.2.bindings, p.2.WellFormedV D f_d.tyVarCtx) ∧
      b.1.frozen = a.1.frozen := by
    intro a b hr
    induction hr with
    | refl =>
        intro hs hw Γ_rt E ν hn ha hcons hfrz hiso hval hout hi hb hv
        exact ⟨⟨E.toBCWithSymbolicIds ν, .refl, hb,
          Γ_rt, E, ν, .refl, hi, hcons, rfl,
          BC.LftCtx.ConservativeExt.frozenElimPreserved_refl _ _, hiso, hval,
          hn, ha, rfl, hv, .refl _, fun _ _ _ hP3 => ⟨.refl _ _, hP3⟩,
          Env.NCarryR_m262B.refl _ _, Env.RCarryB_m342.refl _ _, Env.SynCarry_m372B.refl _ _⟩,
          hs, hw, rfl⟩
    | @tail b c hpre hstep ih =>
        intro hs hws Γ_rt E ν hn ha hcons hfrz hiso hval hout hi hb hv
        obtain ⟨⟨B, hbc, hbB, Γ_rt_i, E_i, ν_i, hrt, hi_i, hcons_i, hfrz_i, hfep_i, hiso_i,
          hval_i, hn_i, ha_i, hbi, hv_i, hf_i, hk_i, hN_i, hR_i, hS_i⟩, hs_i, hw_i, hfrz_bc_i⟩ :=
          ih hs hws Γ_rt E ν hn ha hcons hfrz hiso hval hout hi hb hv
        have hlift_frz_i : (liftContext Γ_bc b.1 σ.applyLft).frozen =
            (liftContext Γ_bc a.1 σ.applyLft).frozen := by
          change Γ_bc.live ∪ b.1.frozen.image σ.applyLft = Γ_bc.live ∪ a.1.frozen.image σ.applyLft
          rw [hfrz_bc_i]
        have hfrz_rt_i : Γ_rt_i.frozen = Γ_l.live ∪ (liftContext Γ_bc b.1 σ.applyLft).frozen := by
          rw [hfrz_i, hfrz, hlift_frz_i]
        have hout_i : ∀ x v, (BC.Binder.named x, v) ∈ E_i.outFrames.bindings →
            ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live :=
          outer_validBC_of_frameTransportOn hf_i hout
        rw [← hbi] at hbB hval_i
        obtain ⟨C, hbc', hbC, Γ_rt_f, E_f, ν_f, hrt', hi_f, hcons_f, hfrz_f, hfep_f, hiso_f,
          hval_f, hn_f, ha_f, hbf, hv_f, hf_f, hk_f, hN_f, hR_f, hS_f⟩ :=
          callee_directReorg_realization η θ hD hcons_caller hσlft hσty hfallback hfresh hfull
            hs_i hw hl heargs hf hσ hΓ₀ hθ himages hη havoid hn_i ha_i hw_i hcons_i hfrz_rt_i
            hiso_i hval_i hout_i hi_i hbB hv_i hstep
        rw [hbi] at hbc'
        have hdiff_i : Γ_rt.frozen \ (liftContext Γ_bc a.1 σ.applyLft).live ⊆
            Γ_rt_i.frozen \ (liftContext Γ_bc b.1 σ.applyLft).live :=
          frozen_sdiff_liftContext_subset hfresh hs hfrz (by rw [hfrz_i])
        have hfep_all : BC.LftCtx.FrozenElimPreserved (liftContext Γ_bc a.1 σ.applyLft) Γ_rt
            (liftContext Γ_bc c.1 σ.applyLft) Γ_rt_f :=
          BC.LftCtx.ConservativeExt.frozenElimPreserved_trans hfep_i hfep_f
            (by rw [hlift_frz_i]) hdiff_i
        refine ⟨⟨C, hbc.trans hbc', hbC,
          Γ_rt_f, E_f, ν_f, hrt.trans hrt', hi_f, hcons_f, hfrz_f.trans hfrz_i, hfep_all,
          hiso_f, hval_f, hn_f, ha_f, hbf, hv_f,
          hf_i.trans (by rw [hfrz_i] at hf_f; exact hf_f),
          fun L hL hΦ hP3 =>
            have h₁ := hk_i L hL hΦ hP3
            have h₂ := hk_f L (fun k _ ha => by rw [hfrz_i]; exact hL k ha) hΦ h₁.2
            ⟨h₁.1.trans h₂.1, h₂.2⟩,
          hN_i.trans (by rw [hfrz_i] at hN_f; exact hN_f),
          hR_i.trans_m342 hN_i (by rw [hfrz_i] at hR_f; exact hR_f),
          hS_i.trans (by rw [hfrz_i] at hS_f; exact hS_f)⟩,
          ?_, LLBCA.Call.directReorg_wellFormed_full hD hstep hw_i,
          (directReorg_frozen_eq hstep).trans hfrz_bc_i⟩
        intro α hα
        rw [directReorg_frozen_eq hstep]
        exact hs_i α hα
  obtain ⟨h1, h2, h3, -⟩ :=
    key he.toRTG hsig hwΩ Γ_rt E ν hν hagree hcons hfrz_rt hiso hvalid_bc houter hi hb hv
  exact ⟨h1, h2, h3⟩

theorem callee_runtime_reorg
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ_l Γ_rt Ξ Ξ' : BC.LftCtx}
    {Φ : Nat → Finset Lifetime}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved E : Env} {Ω Ω' : BC.Env}
    {ν₀ ν : SymbolicId → SymbolicId} {S : Finset SymbolicId}
    (η : Equiv.Perm SymbolicId) (θ : SymbolicId → SymbolicId)
    (hD : D.WellFormed)
    (hcons_caller : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ_l αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ_bc)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ_bc)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ_bc ∅ false τ)
    (hσ : ∀ τ : BC.Ty, τ.WellFormed D f_d.tyVarCtx → (τ.subst σ).WellFormed D Δ.toBC)
    (hΓ₀ : Γ₀.frozen ⊆ Γ_l.live)
    (hθ : Function.Injective θ)
    (himages : ∀ a, (σ.applyTy a).symbolicIds ⊆ S)
    (hη : NamespaceAgrees S ν₀ η)
    (havoid : ∀ s, η (θ s) ∉ S.image ν₀)
    (hν : Function.Injective ν) (hagree : NamespaceAgrees S ν₀ ν)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hcons : BC.LftCtx.ConservativeExt (liftContext Γ_bc Ξ σ.applyLft) Γ_rt)
    (hfrz_rt : Γ_rt.frozen = Γ_l.live ∪ (liftContext Γ_bc Ξ σ.applyLft).frozen)
    (hiso : Env.UpIsolated (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E)
    (hvalid_bc : BC.Env.ValidLifetimes (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν))
    (houter : ∀ x v, (BC.Binder.named x, v) ∈ E.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live)
    (hi : Env.SimInvariant D Δ Γ_rt [] E)
    (hb : BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (runtimeSourceEnv η θ σ Ω))
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (he : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
        (liftContext Γ_bc Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E
        (liftContext Γ_bc Ξ' σ.applyLft) Ω_a' ν₀ S :=
  (callee_reorg_realization η θ hD hcons_caller hσlft hσty hfallback hfresh hfull hsig hw hl
    heargs hf hσ hΓ₀ hθ himages hη havoid hν hagree hwΩ hcons hfrz_rt hiso hvalid_bc houter
    hi hb hv he).1

end BorrowCheck.LLBCA.Call
