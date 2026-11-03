module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedRuntimeReorganization

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Execute one actual source step after its checking identities have been
    separated from inserted caller images. The runtime namespace may already
    differ from the entry namespace, but still agrees on the caller support. -/
theorem callee_directReorg_realization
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
      BC.Reorg D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν)
        (liftContext Γ.toBC Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
        (Γ.lift Ξ' σ.applyLft) Ω_a' ν₀ S :=
  callee_runtime_direct η θ hD hσlft hσty hfallback hfresh hsig hw hl heargs hf hlV heargsV hfV
    hσ hΓ₀ hΓ₀h hΓh hσhid hθ himages hη havoid hν hagree hwΩ hi hb hv hsaved he

/-- Compose the actual prepared source trace through arbitrary intermediate
    runtime namespaces. Every step retains the full invariant, exact selected
    checking image, frozen payloads, caller frames and fixed support agreement. -/
theorem callee_reorg_realization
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
    (he : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    (∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν)
        (liftContext Γ.toBC Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
        (Γ.lift Ξ' σ.applyLft) Ω_a' ν₀ S) ∧
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
    (∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
  have key : ∀ {a b : BC.LftCtx × BC.Env},
      Relation.ReflTransGen (fun a b : BC.LftCtx × BC.Env =>
        BC.DirectReorg D f_d.tyVarCtx a.1 a.2 b.1 b.2) a b →
      (∀ α ∈ f_d.lifetimes, α ∈ a.1.frozen) →
      (∀ p ∈ a.2.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      ∀ (E : Env) (ν : SymbolId → SymbolId),
      Function.Injective ν → NamespaceAgrees S ν₀ ν →
      Env.SimInvariant D Δ (Γ.lift a.1 σ.applyLft) [] E →
      BC.Env.LayoutEquivalent D (E.toBCWithSymbols ν) (runtimeSourceEnv η θ σ a.2) →
      (∀ p ∈ E.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ₀) →
      FrameTransport saved E.outFrames →
      (∃ Ω_a',
        BC.Reorg D Δ.toBC (liftContext Γ.toBC a.1 σ.applyLft) (E.toBCWithSymbols ν)
          (liftContext Γ.toBC b.1 σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ b.2) ∧
        PreparedReorgFrameResult D Δ Γ₀ (Γ.lift a.1 σ.applyLft) E
          (Γ.lift b.1 σ.applyLft) Ω_a' ν₀ S) ∧
      (∀ α ∈ f_d.lifetimes, α ∈ b.1.frozen) ∧
      (∀ p ∈ b.2.bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
    intro a b hr
    induction hr with
    | refl =>
        intro hs hw E ν hn ha hi hb hv hf
        exact ⟨⟨E.toBCWithSymbols ν, .refl, hb,
          E, ν, .refl, hi, hn, ha, rfl, hv, .refl _⟩, hs, hw⟩
    | @tail b c hpre hstep ih =>
        intro hs hws E ν hn ha hi hb hv hframe
        obtain ⟨⟨B, hbc, hbB, E_i, ν_i, hrt, hi_i, hn_i, ha_i, hbi, hv_i, hf_i⟩,
          hs_i, hw_i⟩ := ih hs hws E ν hn ha hi hb hv hframe
        rw [← hbi] at hbB
        obtain ⟨C, hbc', hbC, E_f, ν_f, hrt', hi_f, hn_f, ha_f, hbf, hv_f, hf_f⟩ :=
          callee_directReorg_realization η θ hD hσlft hσty hfallback hfresh hs_i hw hl heargs hf hlV heargsV hfV
            hσ hΓ₀ hΓ₀h hΓh hσhid hθ himages hη havoid hn_i ha_i hw_i hi_i hbB hv_i
            (hframe.trans hf_i) hstep
        rw [hbi] at hbc'
        refine ⟨⟨C, hbc.trans hbc', hbC,
          E_f, ν_f, hrt.trans hrt', hi_f, hn_f, ha_f, hbf, hv_f, hf_i.trans hf_f⟩,
          ?_, LLBCA.Call.directReorg_wellFormed_full hD hstep hw_i⟩
        intro α hα
        rw [directReorg_frozen_eq hstep]
        exact hs_i α hα
  exact key he hsig hwΩ E ν hν hagree hi hb hv hsaved

theorem callee_runtime_reorg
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
    (he : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν)
        (liftContext Γ.toBC Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
        (Γ.lift Ξ' σ.applyLft) Ω_a' ν₀ S :=
  (callee_reorg_realization η θ hD hσlft hσty hfallback hfresh hsig hw hl heargs hf hlV heargsV hfV
    hσ hΓ₀ hΓ₀h hΓh hσhid hθ himages hη havoid hν hagree hwΩ hi hb hv hsaved he).1

end BorrowCheck.LLBCA.Call
