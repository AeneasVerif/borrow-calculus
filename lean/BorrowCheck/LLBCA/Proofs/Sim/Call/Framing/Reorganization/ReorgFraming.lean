module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RenamingFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RuntimeFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OpaquePayloads
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Additional evidence for a selected real reorganization endpoint, whose BC view
is `Γ'_bc` (the LLBCα endpoint `Γ'` may have hidden lifetimes BC does not see). -/
def ReorgFrameResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Γ : LftCtx)
    (Ω : Env) (Γ'_bc : BC.LftCtx) (Ω_r' : BC.Env) : Prop :=
  ∃ Γ' Ω', Γ'.toBC = Γ'_bc ∧ Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
    (∃ σ' : SymbolId → SymbolId, Function.Injective σ' ∧
      Ω'.toBCWithSymbols σ' = Ω_r') ∧
    (∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ'.hidden)) ∧
    HFrameTransport Γ.hidden Γ'.hidden Ω.outFrames Ω'.outFrames

theorem reorganization_subtype_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsub : BC.EnvSubtype D Δ.toBC Γ.toBC Ω.toBC Ω_r')
    (hvalid : BC.Env.AllValidLifetimes Γ.toBC Ω_r') :
    ReorgFrameResult D Δ Γ₀ Γ Ω Γ.toBC Ω_r' := by
  have hsub' : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_r' := by
    have h := EnvSubtype.of_toBC (σ := id) hinv hvalid
      (by rw [Env.toBCWithSymbols_id]; exact hsub)
    rwa [Env.toBCWithSymbols_id] at h
  obtain ⟨bs, hr, hs, hi, hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hinv hsub' (envAllValidLifetimes_of_toBC hvalid)
      hinv.core.wellFormedAndLive.declsWf
  have hout : (Ω.withCurFrame bs).outFrames = Ω.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω bs)
  have hf : FrameTransport Ω.outFrames (Ω.withCurFrame bs).outFrames := by
    rw [hout]
    exact FrameTransport.refl _
  exact ⟨Γ, Ω.withCurFrame bs, rfl,
    Reorg.single (.subtype rfl hs hi.core.wellFormedAndLive.allLive),
    hi, ⟨id, Function.injective_id, (Env.toBCWithSymbols_id _).trans hb⟩,
    envSubtype_preserves_var_frozen hs hvars, HFrameTransport.of_plain hf (subset_refl _)⟩

theorem reorganization_equiv_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Γ'_bc : BC.LftCtx}
    {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hle : Γ.toBC.Le Γ'_bc) (hge : Γ'_bc.Le Γ.toBC) :
    ReorgFrameResult D Δ Γ₀ Γ Ω Γ'_bc Ω.toBC := by
  obtain ⟨Γ', hΓ', hle', hge', hi'⟩ := hinv.equiv_of_toBC hle hge
  exact ⟨Γ', Ω, hΓ', Reorg.single (.equiv hle' hge' rfl), hi',
    ⟨id, Function.injective_id, Env.toBCWithSymbols_id _⟩,
    payloads_frozen_hidden_mono hle'.2.subset hvars,
    HFrameTransport.of_plain (FrameTransport.refl _) hle'.2.subset⟩

theorem reorganization_freshLifetime_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {α : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hfresh : Γ.toBC.fresh α) :
    ReorgFrameResult D Δ Γ₀ Γ Ω (Γ.toBC.addLive α) Ω.toBC := by
  by_cases hα : α ∈ Γ.hidden ∨ α ∈ Ω.lifetimesNL
  · -- TODO(exadt-w3): the BC-fresh lifetime `α` is hidden in `Γ` or occurs outside the
    -- layout annotations of `Ω`: rename it first with Reorg-RenameHidden as in
    -- `freshLifetime_prepareNL` (`α ↔ α'`, `α'` fresh), then add it as below. The payloads
    -- follow by a `substLifetimesNL` version of `rename_env_var_frozen_hidden` (missing:
    -- `Value.Frozen` and the `var` reads under `substLifetimesNL`). The caller frames follow
    -- by `rename_hframeTransport` for `substLifetimesNL`, once `HFrameTransport` compares the
    -- BC images of the *named* bindings only (`Env.toBC` reads only those; an anonymous
    -- caller binding may mention the hidden `α` in its BC image, which the renaming changes;
    -- named ones may mention it only in layout annotations, which `substLifetimesNL` keeps).
    sorry
  · obtain ⟨hαh, hαΩ⟩ := not_or.mp hα
    have hfresh' := LftCtx.fresh_of_toBC hfresh hαh
    exact ⟨Γ.addLive α, Ω, LftCtx.toBC_addLive hαh,
      Reorg.single (.freshLifetime hfresh' hαΩ rfl rfl), hinv.addLive hfresh' hαΩ,
      ⟨id, Function.injective_id, Env.toBCWithSymbols_id _⟩, hvars,
      HFrameTransport.of_plain (FrameTransport.refl _) (fun _ h => h)⟩

theorem reorganization_addConstraint_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hα : BC.LftLive Γ.toBC α) (hβ : BC.LftLive Γ.toBC β) :
    ReorgFrameResult D Δ Γ₀ Γ Ω (Γ.toBC.addConstraint ⟨α, β⟩) Ω.toBC :=
  ⟨_, Ω, LftCtx.toBC_addConstraint hα hβ, Reorg.single (.addConstraint hα hβ rfl rfl),
    hinv.addConstraint hα hβ,
    ⟨id, Function.injective_id, Env.toBCWithSymbols_id _⟩, hvars,
    HFrameTransport.of_plain (FrameTransport.refl _) (fun _ h => h)⟩

theorem reorganization_rename_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx}
    {saved Ω : Env} {σ : Lifetime → Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinj : Function.Injective σ) (hfixed : ∀ α ∈ Γ.frozen, σ α = α)
    {Hs : Finset Lifetime} (hsaved : HFrameTransport Hs Γ.hidden saved Ω.outFrames)
    (hsavedFixed : saved.substLifetimes σ = saved) :
    ReorgFrameResult D Δ Γ₀ Γ Ω (Γ.toBC.substLifetimes σ) (Ω.toBC.substLifetimes σ) := by
  -- Reorg-SubstLifetimes, as in `reorganization_step_sim`: the hidden lifetimes are renamed
  -- with the others (`LftCtx.substInj`).
  have hsub := LftCtx.isSubst_substInj σ hinj Γ
  refine ⟨Γ.substInj σ hinj, Ω.substLifetimes σ, LftCtx.toBC_substInj σ hinj Γ,
    Reorg.single (DirectReorg.substLifetimes hinj hfixed hsub rfl),
    Env.SimInvariant.substLifetimes σ hinj (LftSubstCompat.of_injective hinj) hfixed hsub hinv,
    ⟨id, Function.injective_id, ?_⟩,
    rename_env_var_frozen_hidden (fun α hα => hfixed α (hf hα))
      (fun α hα => Finset.mem_image_of_mem σ hα) hvars,
    rename_caller_hframeTransport hinv hfixed hsaved hsavedFixed⟩
  rw [Env.toBCWithSymbols_id, Env.toBC_substLifetimes]

theorem reorganization_collapse_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx}
    {saved Ω : Env} {σ : Lifetime → Lifetime} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hσ : σ α = β) (heq : BC.LftEq Γ.toBC (some α) (some β))
    (hn : α ∉ Γ.frozen) (hfix : ∀ γ ≠ α, σ γ = γ)
    {Hs : Finset Lifetime} (hsaved : HFrameTransport Hs Γ.hidden saved Ω.outFrames)
    (hsavedFixed : saved.substLifetimes σ = saved) :
    ReorgFrameResult D Δ Γ₀ Γ Ω (Γ.toBC.substLifetimes σ) (Ω.toBC.substLifetimes σ) := by
  -- TODO(exadt-w3): Reorg-CollapseLifetimes with hidden lifetimes (as in
  -- `reorganization_step_sim`): the LLBCα context `Γ'` with `LftCtx.IsSubst σ Γ Γ'` and
  -- `toBC(Γ') = σ(toBC(Γ))`; the invariant by `Env.SimInvariant.substLifetimes`
  -- (`LftSubstCompat.of_collapse`), the payload provenance by `rename_env_var_frozen`, the
  -- caller frames by `rename_caller_hframeTransport`.
  sorry

end BorrowCheck.LLBCA.Call
