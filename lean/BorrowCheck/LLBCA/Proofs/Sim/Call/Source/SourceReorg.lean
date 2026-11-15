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
        (Γ'.lift Ξ' σ.applyLft) Ω_a' ν₀ S (Γ.toBC.live ∪ saved.lifetimeSet) :=
  callee_runtime_direct η θ hD hσlft hσty hfallback hfresh hsig hw hl heargs hf hlV heargsV hfV
    hσ hΓ₀ hΓh hσhid hpool hθ himages hη havoid hν hagree hwΩ hi hb hv hsaved he

/-- The hypotheses of the runtime realization over a caller `Γ` hold over each caller variant
    `Γ'` of `Γ`: they depend on `Γ` only through its BC view, the instantiation's freshness and
    the frozen lifetimes. -/
theorem CallerVariant.calleePremises
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ' : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value} {saved : Env}
    (hvar : CallerVariant Γ₀ Γ Γ' σ) (hD : D.WellFormed) (hΓw : Γ.HiddenCtxWf)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hlV : ∀ τ ∈ τs, τ.AllValidLifetimes Γ.toBC)
    (heargsV : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ.toBC)
    (hfV : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ.toBC ∅ false τ)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.frozen) :
    SubstFresh σ f_d Γ' αs τs saved ∧
    (∀ τ ∈ τs, τ.AllValidLifetimes Γ') ∧
    (∀ τ ∈ τs, τ.Endable D Δ.toBC Γ') ∧
    (∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ' ∅ false τ) ∧
    Γ₀.frozen ⊆ Γ'.frozen ∧ Γ'.hidden ⊆ Γ'.live := by
  have hcw := hvar.hiddenCtxWf
  have hl' : ∀ τ ∈ τs, τ.AllValidLifetimes Γ'.toBC := by
    rw [hvar.toBC]
    exact hlV
  refine ⟨⟨hfresh.1, fun β hβ => ⟨fun hlive => ?_, (hfresh.2 β hβ).2⟩⟩,
    fun τ hτ => hcw.allValid (hl' τ hτ), fun τ hτ => ?_, fun j τ hj hc => ?_, ?_, hcw.1⟩
  · change σ.applyLft β ∈ Γ'.live at hlive
    by_cases hh : σ.applyLft β ∈ Γ'.hidden
    · exact hvar.substHidden β hh
    · have hm := LftCtx.mem_toBC_live hlive hh
      rw [hvar.toBC] at hm
      exact (hfresh.2 β hβ).1 (LftCtx.toBC_live_subset Γ hm)
  · have he : τ.Endable D Δ.toBC Γ'.toBC := by
      rw [hvar.toBC]
      exact heargsV τ hτ
    refine bcEndable_of_leExcept hD hcw.leExcept hcw.hidden_not_toBC_live (fun a hd => ?_) he
      (hw τ hτ).toL (hw τ hτ).closed (hcw.avoids_of_allValid (hl' τ hτ))
    cases hd with
    | empty => exact .empty
    | mem hx => exact .mem fun hl => hx (hcw.live hl)
  · have hτ := List.mem_of_getElem? hj
    have hf' : BC.Forgettable D Δ.toBC Γ'.toBC ∅ false τ := by
      rw [hvar.toBC]
      exact hfV j τ hj hc
    exact hcw.forgettable hD hf' (hw τ hτ).toL (hw τ hτ).closed
      (hcw.avoids_of_allValid (hl' τ hτ)) BC.LftSet.lifetimes_empty
  · rw [hvar.frozen_eq hΓw]
    exact hΓ₀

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
    (he : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    (∃ Γ' : LftCtx, CallerVariant Γ₀ Γ Γ' σ ∧ (∀ x ∈ Γ'.hidden, x ∈ Γ.hidden ∨ x ∈ hidePool) ∧
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν)
        (liftContext Γ.toBC Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
        (Γ'.lift Ξ' σ.applyLft) Ω_a' ν₀ S (Γ.toBC.live ∪ saved.lifetimeSet)) ∧
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
    (∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
  have hΓw : Γ.HiddenCtxWf := hi.hiddenCtxWf.of_lift hΓh
  have key : ∀ {a b : BC.LftCtx × BC.Env},
      Relation.ReflTransGen (fun a b : BC.LftCtx × BC.Env =>
        BC.DirectReorg D f_d.tyVarCtx a.1 a.2 b.1 b.2) a b →
      (∀ α ∈ f_d.lifetimes, α ∈ a.1.frozen) →
      (∀ p ∈ a.2.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      ∀ (Γc : LftCtx) (E : Env) (ν : SymbolId → SymbolId),
      CallerVariant Γ₀ Γ Γc σ → (∀ x ∈ Γc.hidden, x ∈ Γ.hidden ∨ x ∈ hidePool) →
      Function.Injective ν → NamespaceAgrees S ν₀ ν →
      Env.SimInvariant D Δ (Γc.lift a.1 σ.applyLft) [] E →
      BC.Env.LayoutEquivalent D (E.toBCWithSymbols ν) (runtimeSourceEnv η θ σ a.2) →
      (∀ p ∈ E.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.FrozenValue Γ₀) →
      (∃ ρ : Equiv.Perm Lifetime, FrameTransport (saved.substLifetimes ρ) E.outFrames) →
      (∃ Γ' : LftCtx, CallerVariant Γ₀ Γ Γ' σ ∧
        (∀ x ∈ Γ'.hidden, x ∈ Γ.hidden ∨ x ∈ hidePool) ∧
      ∃ Ω_a',
        BC.Reorg D Δ.toBC (liftContext Γ.toBC a.1 σ.applyLft) (E.toBCWithSymbols ν)
          (liftContext Γ.toBC b.1 σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ b.2) ∧
        PreparedReorgFrameResult D Δ Γ₀ (Γc.lift a.1 σ.applyLft) E
          (Γ'.lift b.1 σ.applyLft) Ω_a' ν₀ S (Γ.toBC.live ∪ saved.lifetimeSet)) ∧
      (∀ α ∈ f_d.lifetimes, α ∈ b.1.frozen) ∧
      (∀ p ∈ b.2.bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
    intro a b hr
    induction hr with
    | refl =>
        intro hs hw Γc E ν hvar hH hn ha hi hb hv hf
        exact ⟨⟨Γc, hvar, hH, E.toBCWithSymbols ν, .refl, hb,
          E, ν, .refl, hi, hn, ha, rfl, hv, .refl _⟩, hs, hw⟩
    | @tail b c hpre hstep ih =>
        intro hs hws Γc E ν hvar hH hn ha hi hb hv hframe
        obtain ⟨⟨Γ_i, hvar_i, hH_i, B, hbc, hbB, E_i, ν_i, hrt, hi_i, hn_i, ha_i, hbi, hv_i,
          hf_i⟩, hs_i, hw_i⟩ := ih hs hws Γc E ν hvar hH hn ha hi hb hv hframe
        rw [← hbi] at hbB
        obtain ⟨hfresh_i, hl_i, heargs_i, hf_i', hΓ₀_i, hΓh_i⟩ :=
          hvar_i.calleePremises hD hΓw hfresh hw hlV heargsV hfV hΓ₀
        obtain ⟨Γ_f, hvar_f, hH_f, C, hbc', hbC, E_f, ν_f, hrt', hi_f, hn_f, ha_f, hbf, hv_f,
            hf_f⟩ :=
          callee_directReorg_realization η θ hD hσlft hσty hfallback hfresh_i hs_i hw hl_i
            heargs_i hf_i' (by rw [hvar_i.toBC]; exact hlV) (by rw [hvar_i.toBC]; exact heargsV)
            (by rw [hvar_i.toBC]; exact hfV) hσ hΓ₀_i hΓh_i hvar_i.substHidden hpool hθ himages hη
            havoid hn_i ha_i hw_i hi_i hbB hv_i (FrameStep.permuted hframe hf_i) hstep
        rw [hbi] at hbc'
        rw [hvar_i.toBC] at hbc' hf_f
        refine ⟨⟨Γ_f, hvar_i.trans hvar_f, fun x hx => ?_, C, hbc.trans hbc', hbC,
          E_f, ν_f, hrt.trans hrt', hi_f, hn_f, ha_f, hbf, hv_f, hf_i.trans hf_f⟩,
          ?_, LLBCA.Call.directReorg_wellFormed_full hD hstep hw_i⟩
        · rcases hH_f x hx with hx | hx
          · exact hH_i x hx
          · exact .inr hx
        intro α hα
        rw [directReorg_frozen_eq hstep]
        exact hs_i α hα
  exact key he hsig hwΩ Γ E ν (.refl hΓw hσhid) (fun _ hx => .inl hx) hν hagree hi hb hv hsaved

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
    (he : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ Γ' : LftCtx, CallerVariant Γ₀ Γ Γ' σ ∧ (∀ x ∈ Γ'.hidden, x ∈ Γ.hidden ∨ x ∈ hidePool) ∧
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν)
        (liftContext Γ.toBC Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ (Γ.lift Ξ σ.applyLft) E
        (Γ'.lift Ξ' σ.applyLft) Ω_a' ν₀ S (Γ.toBC.live ∪ saved.lifetimeSet) :=
  (callee_reorg_realization η θ hD hσlft hσty hfallback hfresh hsig hw hlV heargsV hfV
    hσ hΓ₀ hΓh hσhid hpool hθ himages hη havoid hν hagree hwΩ hi hb hv hsaved he).1

end BorrowCheck.LLBCA.Call
