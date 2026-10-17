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
    (η θ : SymbolId → SymbolId) (hD : D.WellFormed)
    (hσ : ∀ τ : BC.Value, τ.WellFormed D Δ_s → (τ.subst σ).WellFormed D Δ)
    {Ω : BC.Env} (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s) :
    ∀ p ∈ (runtimeSourceEnv η θ σ Ω).bindings, p.2.WellFormedV D Δ := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  exact (subst_wellFormedV_of_full hD hσ _ ((hw s hs).substSymbols θ)).substSymbols η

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
    {σ : BC.Subst} {saved E : Env} {Ω : BC.Env} {ν : SymbolId → SymbolId}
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
    (hcompat : LftSubstCompat ρ' (liftContext Γ Ξ σ.applyLft))
    (hfixed : ∀ α ∈ (liftContext Γ Ξ σ.applyLft).frozen, ρ' α = α)
    (hsaved : FrameTransport saved E.outFrames) (hretained : saved.substLifetimes ρ' = saved)
    (hrt : DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) E
      ((liftContext Γ Ξ σ.applyLft).substLifetimes ρ') (E.substLifetimes ρ'))
    (hbc : BC.DirectReorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbols ν)
      ((liftContext Γ Ξ σ.applyLft).substLifetimes ρ')
      ((E.toBCWithSymbols ν).substLifetimes ρ')) :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbols ν)
        (liftContext Γ (Ξ.substLifetimes ρ) σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ (Ω.substLifetimes ρ)) ∧
      PreparedReorgFrameResult D Δ Γ₀ (liftContext Γ Ξ σ.applyLft) E
        (liftContext Γ (Ξ.substLifetimes ρ) σ.applyLft) Ω_a' ν S := by
  have hctx := liftContext_substLifetimes Γ Ξ σ.applyLft ρ ρ' hc hcaller
  have hfr := runtime_lifetime_framed S hi hν hf hv hcompat hfixed hsaved hretained hrt
  have hrel := hb.substLifetimes hD ρ'
    (bindings_toBCWithSymbols_wellFormed hi.core.wellFormedAndLive ν) (fun p hp => (hw p hp).toL)
  rw [runtimeSource_lifetimes η θ Ω hc ht] at hrel
  rw [hctx] at hfr hbc
  exact ⟨_, .single hbc, hrel, hfr⟩

end BorrowCheck.LLBCA.Call
