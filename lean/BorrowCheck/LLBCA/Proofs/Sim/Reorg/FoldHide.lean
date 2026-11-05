module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPins

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **(a) Policy P's pins before a hide.** Before Reorg-Fold hides `γ⃗`, every visible dead
    mutable borrow of the current frame whose initial lifetime is in `γ⃗` is pinned
    (Reorg-PinDeadMutableBorrow, premise from BC's `endable(Γ, Ω)`, dead clause `τ_c ≤ τ_p`);
    the pins keep `sim_inv` and the BC view. (`init_lfts` after the fold, (b), follows in
    `fold_hide_sim` from `Env.initLfts_avoid`.) -/
theorem fold_hide_pins {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {σ : SymbolId → SymbolId} {γs : List Lifetime} (hinjective : Function.Injective σ)
    (hh : HideCtx Γ γs)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hend : BC.Endable D Δ.toBC Γ (Ω.toBCWithSymbols σ)) :
    ∃ Ω₁, Reorg D Δ (hideBase Γ γs) Ω (hideBase Γ γs) Ω₁ ∧
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
      Env.DeadVisiblePinned γs Ω₁ := by
  have hcons : ∀ Ω₀ : Env, Env.consAnonList [] Ω₀ = Ω₀ := fun _ => by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons Ω ▸ hinv.core.wellFormedAndLive
  exact fold_hide_pins_aux hh _ Ω rfl hinv
    (Env.endable_toBC_of_withSymbols hinjective hwf.declsWf
      (fun q hq => ((hwf.bindingsWf q hq).weak hwf.declsWf).toBCWF) hend)

/-- **(c) `frozen_kill_steps` after the fold**, in `kill(Γ, γ⃗)`, for an environment where the
    pins of policy P have been applied. -/
theorem fold_hide_frozenKillSteps {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₁ : Env}
    {σ : SymbolId → SymbolId} {γs : List Lifetime} (hh : HideCtx Γ γs)
    (hinv₁ : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁)
    (hend₁ : BC.Endable D Δ.toBC Γ (Ω₁.toBCWithSymbols σ))
    (hdvp : Env.DeadVisiblePinned γs Ω₁)
    {π : Path} {T : String} {n : Nat} {τs τs' : List BC.Value}
    {αs' : List (Option Lifetime)} {υs : List Value} {Ω' : Env}
    (hm : Ω₁.MutablePath π (.adt T n true none τs υs [] none false))
    (hu : Ω₁.UnfoldedPath π) (hn : PathElem.bot ∉ π.projs)
    (hfv : FoldValue D Δ (hideBase Γ γs) none γs (.adt T n true none τs υs [] none false)
      (.adt T n false (some αs') τs' υs γs none false))
    (hw : EnvWrite Ω₁ π (.adt T n false (some αs') τs' υs γs none false) Ω') :
    Env.FrozenKillSteps D Δ (Γ.killSet γs.toFinset) Ω' := by
  /- TODO(selfref): `frozen_kill_steps` after a hide (`reports/bc3-r2w2-reorg.md`, Round 4,
     Checkpoint 11, case table). Settled: borrows above the fold path are visible; entries
     disjoint from it are transported (`EnvWrite.insideFoldedHiding_iff`, `visiblePath_iff`,
     `HideCtx.kill_extend` gives the same context); live MBs with `α₀ ∈ γ⃗` in the folded value
     are exempt (option (A′)); visible dead ones were pinned (`hdvp`). Open: invisible
     current-frame MBs with `α₀ ∈ γ⃗` (newly subject to the conjunct, since `α₀` becomes hidden)
     below a bottom, in CMB/PMB/CRL content, in another folded value, or in an anonymous
     binding. -/
  sorry

/-- **Reorg-Fold hiding `γ⃗ ≠ []`, from the base context `Γ₀ = hideBase(Γ, γ⃗)`.** The caller
    has already moved the invariant from `Γ` to the equivalent `Γ₀` (Reorg-Equiv), whose
    killing of `γ⃗` is BC's `kill(Γ, γ⃗)` (`HideCtx.base_kill`): policy P's pins
    (`fold_hide_pins`), the transfer of BC's fold to LLBCα (`fold_transfer`), and LLBCα
    Reorg-Fold with the move of `sim_inv` to `kill(Γ, γ⃗)` (`fold_hide_sim`). -/
theorem reorganization_fold_hide_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Ω_r' : BC.Env} {σ : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path} {τ τ' : BC.Value}
    {γs : List Lifetime}
    (hinjective : Function.Injective σ) (hh : HideCtx Γ γs)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols σ) p .mut τ π)
    (hfold : BC.Fold D Δ.toBC Γ γs τ τ')
    (hend : BC.Endable D Δ.toBC Γ (Ω.toBCWithSymbols σ))
    (hwrite : BC.EnvWrite (Ω.toBCWithSymbols σ) π τ' Ω_r')
    (hvalid : BC.Env.AllValidLifetimes (Γ.killSet γs.toFinset) Ω_r') :
    ∃ Ω', Reorg D Δ (hideBase Γ γs) Ω (Γ.killSet γs.toFinset) Ω' ∧
      Env.SimInvariant D Δ (Γ.killSet γs.toFinset) [] Ω' ∧
      (∃ σ' : SymbolId → SymbolId, Function.Injective σ' ∧
        Ω'.toBCWithSymbols σ' = Ω_r') := by
  obtain ⟨Ω₁, hr₁, hinv₁, hto₁, hdvp⟩ := fold_hide_pins hinjective hh hinv hend
  have hend₁ : BC.Endable D Δ.toBC Γ (Ω₁.toBCWithSymbols σ) := by
    simpa only [Env.toBCWithSymbols, hto₁] using hend
  have hσ₁ : Ω₁.toBCWithSymbols σ = Ω.toBCWithSymbols σ := by
    simp only [Env.toBCWithSymbols, hto₁]
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinjective Ω₁.symbols
  have hη₁ : Ω₁.toBCWithSymbols η = Ω.toBCWithSymbols σ :=
    (Ω₁.toBCWithSymbols_congr_of_symbols hη).trans hσ₁
  rw [← hη₁] at hacc hwrite
  obtain ⟨π_l, T, n, τs, τs', αs', υs, Ω', hpl, hm, hu, hn, hfv, hw, hυv, hτ'v, hτs', hres⟩ :=
    fold_transfer η hh hinv₁ hacc hfold hwrite hvalid
  have hviews : ∀ x w, (BC.Binder.named x, w) ∈ Ω'.curFrame.bindings →
      ∀ a ∈ w.toBC.lifetimes, a ∉ γs := by
    intro x w hm' a ha hγ
    have hmem : (x, w.toBC.substSymbols η) ∈ Ω_r'.bindings := by
      rw [← hres]
      simp only [Env.toBCWithSymbols, Env.toBC, BC.Env.substSymbols, bindingsToBC]
      exact List.mem_map.mpr ⟨(x, w.toBC), List.mem_filterMap.mpr ⟨_, hm', rfl⟩, rfl⟩
    have hv := (allValidLifetimes_substSymbols _ _ _).mp (hvalid _ hmem)
    exact hh.not_live_kill hγ (BC.Value.lifetimes_allLive hv a ha)
  have hfks := fold_hide_frozenKillSteps hh hinv₁ hend₁ hdvp hm hu hn hfv hw
  obtain ⟨hr₂, hinv₂⟩ := fold_hide_sim hh hinv₁ hpl hm hu hn hfv hw hυv hτ'v hτs' hviews hdvp
    hfks
  exact ⟨Ω', hr₁.trans hr₂, hinv₂, η, η.injective, hres⟩

end BorrowCheck.LLBCA
