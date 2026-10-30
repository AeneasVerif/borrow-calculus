/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.ConeWeakening — one-way transport of the simulation
  invariant along a weakening of the lifetime context which kills nothing, keeps the hidden
  lifetimes and gives them no new upper bound (Lean-only simulation structure).

  The mutual-weakening transport `Env.SimInvariant.mono` does not apply when the target context
  entails new orderings between lifetimes which are not hidden (a loop context, an added
  constraint). The one-way transport takes `hidden_constraints_valid` and `shc_closed` at the
  target as hypotheses; the latter is obtained by saturating the target
  (`LftCtx.exists_hiddenSaturated`, `ShcClosed.of_saturated`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Saturate

@[expose] public section

namespace BorrowCheck.LLBCA

theorem ConeOn.trans {E : Finset Lifetime} {Γ₁ Γ₂ Γ₃ : BC.LftCtx} (h₁₂ : ConeOn E Γ₁ Γ₂)
    (h₂₃ : ConeOn E Γ₂ Γ₃) : ConeOn E Γ₁ Γ₃ :=
  fun γ hγ δ hδ => h₁₂ γ hγ δ (h₂₃ γ hγ δ hδ)

/-- A weakening with the same hidden lifetimes whose hidden constraints are hidden constraints
    of the source gives the hidden lifetimes no new upper bound: a derivation from a hidden
    lifetime only crosses hidden constraints (`LftCtx.hiddenConstraints`; a hidden lifetime is
    live). -/
theorem LftCtx.coneOn_of_hconstraints {Γ Γ' : LftCtx} (hh : Γ'.hidden = Γ.hidden)
    (hhc : Γ'.hconstraints ⊆ Γ.hconstraints) : ConeOn Γ.hidden Γ Γ' := by
  have key : ∀ {x y : Option Lifetime}, BC.LftLe Γ' x y → ∀ a, x = some a → a ∈ Γ.hidden →
      BC.LftLe Γ x y ∧ ∃ b, y = some b ∧ b ∈ Γ.hidden := by
    intro x y hxy
    induction hxy with
    | refl heq =>
        intro a hx ha
        exact ⟨.refl heq, a, heq ▸ hx, ha⟩
    | assum hc =>
        intro a hx ha
        cases hx
        rename_i a b
        have hb : b ∈ Γ'.hidden := Γ'.hiddenConstraints _ hc (by rw [hh]; exact ha)
        have hc' : (⟨a, b⟩ : BC.LftConstraint) ∈ Γ.hconstraints :=
          hhc (Finset.mem_filter.mpr ⟨hc, hb⟩)
        exact ⟨.assum (Finset.mem_filter.mp hc').1, b, rfl, by rw [← hh]; exact hb⟩
    | trans _ _ ih₁ ih₂ =>
        intro a hx ha
        obtain ⟨h₁, b, hb, hbh⟩ := ih₁ a hx ha
        obtain ⟨h₂, c, hc, hch⟩ := ih₂ b hb hbh
        exact ⟨.trans h₁ h₂, c, hc, hch⟩
    | deadLe hd =>
        intro a hx ha
        subst hx
        cases hd with
        | mem hn => exact absurd (Γ'.hiddenLive (by rw [hh]; exact ha)) hn
  intro γ hγ δ hδ
  exact (key hδ γ rfl hγ).1

/-- Lean-only: the bounded shared views up to saturation are kept by a one-way weakening which
    kills nothing and gives the hidden lifetimes no new upper bound. -/
theorem SharedSubtypeVTB.UpToSat.mono_cone {U : List (Option Lifetime)} {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ Γ₁ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTB.UpToSat U D Δ Γ m v τ) (hle : BC.Ctx.Le Γ Γ₁)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ₁ α) (hcone : ConeOn Γ.hidden Γ Γ₁)
    (hh : Γ₁.hidden = Γ.hidden) : SharedSubtypeVTB.UpToSat U D Δ Γ₁ m v τ := by
  -- TODO(exadt-w3): (w1, shared views) one-way weakening of the bounded views up to saturation
  -- with new orderings between lifetimes which are not hidden (loop contexts,
  -- Reorg-AddConstraint). Route: for `Γ' ≥ Γ₁` with `NewHiddenFacts Γ₁ Γ'` and the saturation
  -- hypotheses at `Γ'`, apply `h` at `Γ''` = `Γ` plus the orderings `λ ≤ η` (`λ` not hidden,
  -- `η` hidden) of `Γ'` (a hidden extension of `Γ`, saturated as `Γ'`), then transport the
  -- view from `Γ''` to `Γ'` by `SharedSubtypeVTB.mono` with the cone condition instead of
  -- `NewHiddenFacts`: its new `cross` case is `shared-exists(γ)` in `Γ''` becoming
  -- `shared-exists(ρ)` in `Γ'` with `Γ' ⊢ ρ ≡ γ` (a mode-congruence lemma for equivalent mode
  -- lifetimes); the strict-to-exists case is the existing `liftStrict` one.
  sorry

/-- **One-way transport of the full invariant** along a weakening which kills nothing, keeps
    the hidden lifetimes and gives them no new upper bound, given `hidden_constraints_valid`
    and `shc_closed` at the target (the counterpart of `Env.SimInvariant.mono` without the
    reverse weakening). -/
theorem Env.SimInvariant.mono_cone {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {held : List Value} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hcone : ConeOn Γ.hidden Γ Γ')
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) (hhidden : Γ'.hidden = Γ.hidden)
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (htyVarsFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (htyVarsForget : ∀ {name : String},
      TyVarForget Δ name →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty Γ'.frozenOnly ∅ false τ)
    (hhcv : HiddenConstraintsValid Γ' (Env.consAnonList held Ω))
    (hshc : ShcClosed Γ' (Env.consAnonList held Ω))
    (h : Env.SimInvariant D Δ Γ held Ω) : Env.SimInvariant D Δ Γ' held Ω := by
  have hD := h.core.wellFormedAndLive.declsWf
  have hwfΓ := h.core.wellFormedAndLive
  have hH : (Env.consAnonList held Ω).hiddenOf.toFinset ⊆ Γ.hidden := h.hiddenWf.2.1.2.2
  have hanon : Env.AnonDroppable D Δ Γ' Ω := by
    intro b v hmem hb
    have hmem' : (b, v) ∈ (Env.consAnonList held Ω).bindings := by
      simp [Env.bindings_consAnonList, hmem]
    have hvH : ∀ x ∈ v.hiddenOf, x ∈ Γ.hidden := fun x hx =>
      hH (Multiset.mem_toFinset.mpr (Env.mem_hiddenOf_bindings.mpr ⟨(b, v), hmem', hx⟩))
    exact Forgettable.mono_cone hD (h.core.anonDroppable hmem hb) (Γ' := .ext Γ')
      ⟨rfl, rfl, rfl, hΓΓ', hcone⟩ (LftSet.Retarget.refl' _) hvH hvH
      ⟨_, _, _, hwfΓ.bindingsWf _ hmem'⟩
  refine ⟨⟨hwfΓ.mono_cone hΓΓ' hcone hfrozen hhidden.symm.subset hDeadBack hlive htyVarsFrozen
      htyVarsForget hH (fun hs => hs.mono_cone hΓΓ' hlive hcone hhidden),
    hanon, Env.OuterFramesFrozen.mono hfrozen hhidden.symm.subset h.core.outerFrozen⟩,
    h.closedCycles, h.borrowDepAcyclic, h.hiddenWf.mono hhidden, hhcv,
    h.cyclicSetsCovered.mono hΓΓ' hhidden hDeadBack hlive, hshc⟩

end BorrowCheck.LLBCA

end
