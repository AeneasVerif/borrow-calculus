/-
  The undo of the twist at the callee's exit (`reports/callee-o9-design.md` §4,
  `reports/report-reveal.md` Checkpoints 38–39). At the end of the body every visible live
  lifetime of the callee context is visible in the caller, so the permutation of
  `SavedTwist.exists_undo` moves only lifetimes invisible to BC; one Reorg-SubstLifetimes by it
  restores the saved caller frames exactly, keeps the BC context and changes the BC view of the
  environment only in its layout annotations.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceResult
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceMatchReveal
public import BorrowCheck.LLBCA.Proofs.Sim.Core.AppendReorg

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- **The undo of a twist.** A non-unit source result whose context shows only lifetimes
    visible in the caller is reorganized into a source result whose outer frames are an exact
    frame transport of the saved caller frames. -/
theorem SourceResult.untwist {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {ν₀ : SymbolId → SymbolId}
    {imported protectedSymbols sourceSymbols : Finset SymbolId} {saved : Env}
    {Out : Set BC.Outcome} {r : BC.Result} {Γ_b : LftCtx} {Ω_b : Env}
    (hD : D.WellFormed)
    (h : SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols
      (↑Γ.hidden ∪ hidePool) saved Out (.state r Γ_b Ω_b))
    (hr : r ≠ .unit)
    (hvis : ∀ x, BC.LftLive Γ_b.toBC x → x ∈ Γ.toBC.live)
    (hΓ₀ : ∀ α ∈ Γ₀.frozen, α ∈ Γ.toBC.live) :
    ∃ (Γ_b' : LftCtx) (Ω_b' : Env), Reorg D Δ Γ_b Ω_b Γ_b' Ω_b' ∧
      SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols
        (↑Γ.hidden ∪ hidePool) saved Out (.state r Γ_b' Ω_b') ∧
      FrameTransport saved Ω_b'.outFrames := by
  obtain ⟨ρc, hρc, ⟨hseal, hi, ν, hν, hm⟩, ⟨μ, hμ, hag, hm'⟩, ⟨⟨ρ, hadm, hft⟩, hv⟩, hhid⟩ := h
  have hctx := hi.hiddenCtxWf
  obtain ⟨π, hback, hπB, hπA⟩ := hadm.exists_undo Γ_b.hidden hidePool hidePool_infinite
    Set.subset_union_right
  have hfixV : ∀ x, BC.LftLive Γ_b.toBC x → π x = x := fun x hx => hπB x (hvis x hx)
  have hfixF : ∀ x ∈ Γ_b.frozen, π x = x := by
    intro x hx
    refine hfixV x (hctx.toBC_live_iff.mpr ⟨Γ_b.frozenLive hx, fun hh => ?_⟩)
    have hm₀ : x ∈ Γ_b.hidden ∩ Γ_b.frozen := Finset.mem_inter.mpr ⟨hh, hx⟩
    rw [hctx.2.1] at hm₀
    exact Finset.notMem_empty x hm₀
  -- Reorg-SubstLifetimes `π`
  have hr₁ : Reorg D Δ Γ_b Ω_b (LftCtx.substLifetimes π Γ_b) (Ω_b.substLifetimes π) :=
    Reorg.single (.substLifetimes π.injective hfixF rfl rfl)
  have hi₁ : Env.SimInvariant D Δ (LftCtx.substLifetimes π Γ_b) [] (Ω_b.substLifetimes π) :=
    hi.substLifetimes π (LftSubstCompat.of_injective π.injective) hfixF
      (fun _ _ h _ => π.injective h)
  have hΓ₁BC : (LftCtx.substLifetimes π Γ_b).toBC = Γ_b.toBC := by
    rw [hctx.toBC_substLifetimes π.injective]
    exact BC.LftCtx.substLifetimes_eq_self π fun x hx =>
      hfixV x (BC.LftCtx.lifetimes_sub_live _ x hx)
  -- the BC view is renamed up to layout
  have hlay (ξ : SymbolId → SymbolId) :
      BC.Env.LayoutEquivalent D ((Ω_b.substLifetimes π).toBCWithSymbols ξ)
        (Ω_b.toBCWithSymbols ξ) := by
    have hwf := hi.core.wellFormedAndLive
    simp only [Env.consAnonList_nil] at hwf
    have he : (Ω_b.substLifetimes π).toBCWithSymbols ξ =
        (Ω_b.toBCWithSymbols ξ).substLifetimes π := by
      rw [Env.toBCWithSymbols, Env.toBC_substLifetimes]
      exact env_substSymbols_substLifetimes ξ π Ω_b.toBC
    rw [he]
    refine (bcEnv_layout_substLifetimes hD (fun q hq => hwf.toBCWithSymbols_wellFormedL ξ q hq)
      fun q hq x hx => hfixV x ?_).symm
    exact BC.Value.AllValidLifetimes.live_of_mem _ (image_allValid_toBC hi ξ q hq) hx
  have hmem (ξ : SymbolId → SymbolId)
      (hm₀ : SourceOutcomeWithSymbols D Δ.toBC f_d Γ.toBC σ ν₀ ρc
        (imported.image ν₀) (protectedSymbols.image ν₀) Out
        (.state r Γ_b.toBC (Ω_b.toBCWithSymbols ξ))) :
      SourceOutcomeWithSymbols D Δ.toBC f_d Γ.toBC σ ν₀ ρc
        (imported.image ν₀) (protectedSymbols.image ν₀) Out
        (.state r (LftCtx.substLifetimes π Γ_b).toBC
          ((Ω_b.substLifetimes π).toBCWithSymbols ξ)) := by
    obtain ⟨o₀, ho₀, hl, hgood⟩ := hm₀
    refine ⟨o₀, ho₀, ?_, hgood⟩
    cases o₀ with
    | state r₀ Ξ₀ Ω₀ =>
        obtain ⟨h₁, h₂, h₃⟩ := hl
        refine ⟨h₁, by rw [hΓ₁BC]; exact h₂, .inl ?_⟩
        exact (hlay ξ).trans (h₃.resolve_right fun h => hr h.1)
  refine ⟨_, _, hr₁, ⟨ρc, hρc, ⟨rfl, hi₁, ν, hν, hmem ν hm⟩, ⟨μ, hμ, hag, hmem μ hm'⟩,
    ⟨.of_transport ?_, rename_env_var_frozen (fun α ha => hπB α (hΓ₀ α ha)) hv⟩, ?_⟩, ?_⟩
  · have h' := FrameTransport.substLifetimes π hft
    rwa [Env.substLifetimes_comp, Env.substLifetimes_eq_self_of_fixed (ρ := ⇑π ∘ ⇑ρ) (fun x hx => hback x hx),
      ← rename_outFrames] at h'
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    by_cases hfa : π a = a
    · rw [hfa]
      exact hhid a ha
    · rcases hπA a ha hfa with h' | h'
      · exact .inl h'
      · exact .inr h'
  · have h' := FrameTransport.substLifetimes π hft
    rwa [Env.substLifetimes_comp, Env.substLifetimes_eq_self_of_fixed (ρ := ⇑π ∘ ⇑ρ) (fun x hx => hback x hx),
      ← rename_outFrames] at h'

/-- The undo appended to the evaluation of a block (`EvalBlock.appendReorg`). -/
theorem SourceResult.untwist_exec {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γc : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {ν₀ : SymbolId → SymbolId}
    {imported protectedSymbols sourceSymbols : Finset SymbolId} {saved Ec : Env}
    {Out : Set BC.Outcome} {r : BC.Result} {Γ_b : LftCtx} {Ω_b : Env} {n : Nat}
    {b : BC.Block}
    (hD : D.WellFormed) (he : EvalBlock D Δ Γc Ec n b (.state r Γ_b Ω_b))
    (h : SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols
      (↑Γ.hidden ∪ hidePool) saved Out (.state r Γ_b Ω_b))
    (hr : r ≠ .unit)
    (hvis : ∀ x, BC.LftLive Γ_b.toBC x → x ∈ Γ.toBC.live)
    (hΓ₀ : ∀ α ∈ Γ₀.frozen, α ∈ Γ.toBC.live) :
    ∃ (Γ_b' : LftCtx) (Ω_b' : Env), EvalBlock D Δ Γc Ec n b (.state r Γ_b' Ω_b') ∧
      SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols sourceSymbols
        (↑Γ.hidden ∪ hidePool) saved Out (.state r Γ_b' Ω_b') ∧
      FrameTransport saved Ω_b'.outFrames := by
  obtain ⟨Γ_b', Ω_b', hreo, hres, hft⟩ := SourceResult.untwist hD h hr hvis hΓ₀
  exact ⟨Γ_b', Ω_b', he.appendReorg hreo, hres, hft⟩

end BorrowCheck.LLBCA.Call

end
