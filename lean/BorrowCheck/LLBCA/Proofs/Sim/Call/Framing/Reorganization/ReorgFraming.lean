module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RenamingFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RenameHiddenFrame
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
      (BCEnvHiddenFree.of_toBC hvalid)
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
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hfresh : Γ.toBC.fresh α) :
    ReorgFrameResult D Δ Γ₀ Γ Ω (Γ.toBC.addLive α) Ω.toBC := by
  obtain ⟨Γ₁, Ω₁, hΓ₁, hr₁, hi₁, hΩ₁, hαh, hfresh₁, hαΩ, hv₁, hft₁, -, -⟩ :=
    freshLifetime_frame_prepare hinv hf hvars hfresh ∅
  refine ⟨Γ₁.addLive α, Ω₁, ?_,
    Reorg.trans hr₁ (Reorg.single (.freshLifetime hfresh₁ hαΩ rfl rfl)), hi₁.addLive hfresh₁ hαΩ,
    ⟨id, Function.injective_id, ?_⟩, hv₁,
    hft₁.trans (HFrameTransport.of_plain (FrameTransport.refl _) (fun _ h => h))⟩
  · rw [LftCtx.toBC_addLive hαh, hΓ₁]
  · rw [hΩ₁ id, Env.toBCWithSymbols_id]

theorem reorganization_addConstraint_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hα : BC.LftLive Γ.toBC α) (hβ : BC.LftLive Γ.toBC β) :
    ReorgFrameResult D Δ Γ₀ Γ Ω (Γ.toBC.addConstraint ⟨α, β⟩) Ω.toBC := by
  obtain ⟨Γ'', hr, hh, hbc, hi⟩ := hinv.addConstraint_sat hα hβ
  exact ⟨Γ'', Ω, hbc, hr, hi, ⟨id, Function.injective_id, Env.toBCWithSymbols_id _⟩,
    payloads_frozen_hidden_mono hh.symm.subset hvars,
    HFrameTransport.of_plain (FrameTransport.refl _) hh.symm.subset⟩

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

/-- Renaming a lifetime `η` away when it is hidden (`freshLifetime_frame_prepare`), keeping the
    lifetimes of `A` which are not hidden not hidden. -/
private theorem unhide_reorg_frame_prepare {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Γ : LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (η : Lifetime) (A : Finset Lifetime) :
    ∃ Γ₁ Ω₁, Γ₁.toBC = Γ.toBC ∧ Reorg D Δ Γ Ω Γ₁ Ω₁ ∧ Env.SimInvariant D Δ Γ₁ [] Ω₁ ∧
      (∀ ν, Ω₁.toBCWithSymbols ν = Ω.toBCWithSymbols ν) ∧ η ∉ Γ₁.hidden ∧
      (∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
        w.Frozen (payloadBase Γ₀ Γ₁.hidden)) ∧
      HFrameTransport Γ.hidden Γ₁.hidden Ω.outFrames Ω₁.outFrames ∧
      Γ₁.frozen = Γ.frozen ∧ (∀ x ∈ A, x ∉ Γ.hidden → x ∉ Γ₁.hidden) := by
  by_cases hη : η ∈ Γ.hidden
  case pos =>
    obtain ⟨Γ₁, Ω₁, h₁, h₂, h₃, h₄, h₅, -, -, h₈, h₉, h₁₀, h₁₁⟩ :=
      freshLifetime_frame_prepare hinv hf hvars (LftCtx.toBC_fresh_of_hidden hη) A
    exact ⟨Γ₁, Ω₁, h₁, h₂, h₃, h₄, h₅, h₈, h₉, h₁₀, h₁₁⟩
  case neg =>
    exact ⟨Γ, Ω, rfl, Reorg.refl, hinv, fun _ => rfl, hη, hvars, HFrameTransport.refl _ _, rfl,
      fun _ _ h => h⟩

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
  -- Reorg-CollapseLifetimes, as in `collapse_sim`: the hidden ones among `α` and `β` are
  -- renamed away first (Reorg-RenameHidden), then neither is hidden.
  obtain ⟨Γ₁, Ω₁, hΓ₁, hr₁, hi₁, hΩ₁, hα₁, hv₁, hft₁, hF₁, -⟩ :=
    unhide_reorg_frame_prepare hinv hf hvars α ∅
  obtain ⟨Γ₂, Ω₂, hΓ₂, hr₂, hi₂, hΩ₂, hβ₂, hv₂, hft₂, hF₂, hα₂⟩ :=
    unhide_reorg_frame_prepare hi₁ (hF₁ ▸ hf) hv₁ β {α}
  have hα₂' : α ∉ Γ₂.hidden := hα₂ α (Finset.mem_singleton_self α) hα₁
  have hctx : Γ₂.toBC = Γ.toBC := hΓ₂.trans hΓ₁
  have hF : Γ₂.frozen = Γ.frozen := hF₂.trans hF₁
  rw [← hctx] at heq
  have hn₂ : α ∉ Γ₂.frozen := hF ▸ hn
  obtain ⟨Γ', hΓ', hH', -, hr, hi'⟩ := collapse_sim_visible hi₂ hα₂' hβ₂ hσ heq hn₂ hfix
  have hfixed₂ : ∀ x ∈ Γ₂.frozen, σ x = x := fun x hx => hfix x (fun he => hn₂ (he ▸ hx))
  have hH : ∀ x ∈ Γ₂.hidden, σ x = x := fun x hx => hfix x (fun he => hα₂' (he ▸ hx))
  have himage : Γ₂.hidden.image σ = Γ'.hidden := by
    rw [hH']
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [hH y hy]
      exact hy
    · intro hx
      exact Finset.mem_image.mpr ⟨x, hx, hH x hx⟩
  have hframes := rename_caller_hframeTransport hi₂ hfixed₂
    (hsaved.trans (hft₁.trans hft₂)) hsavedFixed
  rw [himage] at hframes
  refine ⟨Γ', Ω₂.substLifetimes σ, by rw [hΓ', hctx], Reorg.trans hr₁ (Reorg.trans hr₂ hr), hi',
    ⟨id, Function.injective_id, ?_⟩, ?_, (hft₁.trans hft₂).trans hframes⟩
  · rw [Env.toBCWithSymbols_substLifetimes, hΩ₂, hΩ₁, Env.toBCWithSymbols_id]
  · exact rename_env_var_frozen_hidden (fun x hx => hfixed₂ x (hF ▸ hf hx))
      (fun x hx => himage ▸ Finset.mem_image_of_mem σ hx) hv₂

end BorrowCheck.LLBCA.Call
