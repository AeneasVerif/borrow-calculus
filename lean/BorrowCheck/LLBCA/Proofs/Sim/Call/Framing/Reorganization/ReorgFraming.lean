module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RenamingFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RuntimeFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OpaquePayloads
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Additional evidence for a selected real reorganization endpoint. -/
def ReorgFrameResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω_r' : BC.Env) : Prop :=
  ∃ Ω', Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
    (∃ σ' : SymbolId → SymbolId, Function.Injective σ' ∧
      Ω'.toBCWithSymbols σ' = Ω_r') ∧
    (∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
    FrameTransport Ω.outFrames Ω'.outFrames

theorem reorganization_subtype_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx} {Ω : Env} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hsub : BC.EnvSubtype D Δ.toBC Γ Ω.toBC Ω_r')
    (hvalid : BC.Env.AllValidLifetimes Γ Ω_r')
    (havoid : ∀ p ∈ Ω_r'.bindings, ∀ z ∈ Γ.hidden, z ∉ p.2.lifetimes) :
    ReorgFrameResult D Δ Γ₀ Γ Ω Γ Ω_r' := by
  obtain ⟨bs, hr, hs, hi, hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hinv hsub hvalid havoid
      hinv.core.wellFormedAndLive.declsWf
  have hout : (Ω.withCurFrame bs).outFrames = Ω.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω bs)
  have hf : FrameTransport Ω.outFrames (Ω.withCurFrame bs).outFrames := by
    rw [hout]
    exact FrameTransport.refl _
  exact ⟨Ω.withCurFrame bs, Reorg.single (.subtype rfl hs hi.core.wellFormedAndLive.allLive),
    hi, ⟨id, Function.injective_id, (Env.toBCWithSymbols_id _).trans hb⟩,
    envSubtype_preserves_var_frozen hs hvars, hf⟩

theorem reorganization_equiv_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ' : LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hle : Γ.Le Γ') (hge : Γ'.Le Γ)
    (hcons : ∀ a b, (⟨a, b⟩ : BC.LftConstraint) ∈ Γ'.constraints →
      a ∉ Γ'.hidden ∧ b ∉ Γ'.hidden) :
    ReorgFrameResult D Δ Γ₀ Γ Ω Γ' Ω.toBC :=
  ⟨Ω, Reorg.single (.equiv hle hge rfl), hinv.equiv hle hge hcons,
    ⟨id, Function.injective_id, Env.toBCWithSymbols_id _⟩, hvars, FrameTransport.refl _⟩

theorem reorganization_freshLifetime_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx} {Ω : Env} {α : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hfresh : Γ.fresh α) :
    ReorgFrameResult D Δ Γ₀ Γ Ω (Γ.addLive α) Ω.toBC :=
  ⟨Ω, Reorg.single (.freshLifetime hfresh rfl rfl), hinv.addLive hfresh,
    ⟨id, Function.injective_id, Env.toBCWithSymbols_id _⟩, hvars, FrameTransport.refl _⟩

theorem reorganization_addConstraint_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx} {Ω : Env} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hα : BC.LftLive Γ.toBC α) (hβ : BC.LftLive Γ.toBC β) :
    ReorgFrameResult D Δ Γ₀ Γ Ω (Γ.addConstraint ⟨α, β⟩ hα hβ) Ω.toBC :=
  ⟨Ω, Reorg.single (.addConstraint hα hβ rfl rfl), hinv.addConstraint hα hβ,
    ⟨id, Function.injective_id, Env.toBCWithSymbols_id _⟩, hvars, FrameTransport.refl _⟩

theorem reorganization_rename_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {saved Ω : Env} {σ : Lifetime → Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hf : Γ₀.hiddenFrozen.frozen ⊆ Γ.hiddenFrozen.frozen)
    (hinj : Function.Injective σ) (hfixed : ∀ α ∈ Γ.frozen, σ α = α)
    (hfixHid : ∀ α ∈ Γ.hidden, σ α = α)
    (hsaved : FrameTransport saved Ω.outFrames)
    (hsavedFixed : saved.substLifetimes σ = saved) :
    ReorgFrameResult D Δ Γ₀ Γ Ω (LftCtx.substLifetimes σ Γ) (Ω.toBC.substLifetimes σ) := by
  have hi := hinv.substLifetimes σ (LftSubstCompat.of_injective hinj) hfixed
    (fun _ _ h _ => hinj h)
  have hb := Env.toBC_substLifetimes σ Ω
  have hfixHF : ∀ α ∈ Γ.hiddenFrozen.frozen, σ α = α := by
    intro α ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hfixed α ha
    · exact hfixHid α ha
  exact ⟨Ω.substLifetimes σ, Reorg.single (.substLifetimes hinj hfixed rfl rfl), hi,
    ⟨id, Function.injective_id, (Env.toBCWithSymbols_id _).trans hb⟩,
    rename_env_var_frozen (fun α ha => hfixHF α (hf ha)) hvars,
    rename_caller_frameTransport hinv hfixHF hsaved hsavedFixed⟩

theorem reorganization_collapse_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {saved Ω : Env} {σ : Lifetime → Lifetime} {α β : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hf : Γ₀.hiddenFrozen.frozen ⊆ Γ.hiddenFrozen.frozen)
    (hσ : σ α = β) (heq : BC.LftEq Γ (some α) (some β))
    (hn : α ∉ Γ.frozen) (hfix : ∀ γ ≠ α, σ γ = γ)
    (hsaved : FrameTransport saved Ω.outFrames)
    (hsavedFixed : saved.substLifetimes σ = saved) :
    ReorgFrameResult D Δ Γ₀ Γ Ω (LftCtx.substLifetimes σ Γ) (Ω.toBC.substLifetimes σ) := by
  have hfixed : ∀ γ ∈ Γ.frozen, σ γ = γ :=
    fun γ hγ => hfix γ (fun he => hn (he ▸ hγ))
  have hhid := hinv.core.hiddenWf.1
  have hi := hinv.substLifetimes σ (LftSubstCompat.of_collapse hσ heq hfix) hfixed
    (collapse_hidden_inj hhid hσ heq hfix)
  have hb := Env.toBC_substLifetimes σ Ω
  /- A hidden lifetime is equivalent to no other lifetime, so the collapse fixes it. -/
  have hfixHF : ∀ γ ∈ Γ.hiddenFrozen.frozen, σ γ = γ := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with hγ | hγ
    · exact hfixed γ hγ
    · by_cases hγα : γ = α
      · subst hγα
        rw [hσ]
        exact (LftCtx.hidden_le_eq hhid hγ heq.1).symm
      · exact hfix γ hγα
  exact ⟨Ω.substLifetimes σ, Reorg.single (.collapseLifetimes hσ heq hn hfix rfl rfl), hi,
    ⟨id, Function.injective_id, (Env.toBCWithSymbols_id _).trans hb⟩,
    rename_env_var_frozen (fun γ hγ => hfixHF γ (hf hγ)) hvars,
    rename_caller_frameTransport hinv hfixHF hsaved hsavedFixed⟩

end BorrowCheck.LLBCA.Call
