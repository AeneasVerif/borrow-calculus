module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Pin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPins

/-!
# Policy P's pins after Reorg-EndLifetimes

A give-back of the lifetime-ending phase may lower to `∅` the current lifetime of a mutable
borrow whose initial lifetime is hidden, and write it at a visible position of a named binding
(CE-A2-MB, `reports/bc3-cea2mb.md`). After the phase, while a visible dead mutable borrow of the
current frame has a hidden initial lifetime, it is pinned (Reorg-PinDeadMutableBorrow). The
premise of each pin is the dead clause of BC's `endable(kill(Γ, Α), Ω')` at the borrow, where
`Ω'` is the ended BC environment (`BC.Endable.endLifetimes`), read along its visible path; the
pins terminate because each one replaces a dead mutable borrow by a pinned one.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The premise of a post-phase pin**: a dead mutable borrow at a visible path of the current
    frame has its content typed at its promise in `Γ ∪ {hidden(Ω), ∅}`, from the dead clause of
    BC's `endable(Γ, Ω)`. -/
theorem Env.SimInvariantPending.endPinPremise {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hend : BC.Endable D Δ.toBC Γ Ω.toBC)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c)) (hvis : Ω.VisiblePath π)
    (hcur : ¬ Ω.OutsideCurFrame π) :
    BC.Subtype D Δ.toBC (Γ.extend Ω.hidden []) ∅ v_c.toBC τ_p := by
  obtain ⟨x, root, hget, hva⟩ := hvis
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrr : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hlt : π.pos < Ω.curFrame.bindings.length := by
    unfold Env.OutsideCurFrame at hcur
    omega
  have hcurget : Ω.curFrame.bindings[π.pos]? = some (.named x, root) := by
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget
    exact hget
  have hendr : root.toBC.Endable D Δ.toBC Γ := by
    apply hend (x, root.toBC)
    simp only [Env.toBC, bindingsToBC]
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
  have hsubΓ := Value.endable_deadMutBorrow hva hrr hendr
  obtain ⟨-, -, -, hcw, hτ⟩ := (hwf.bindingsWf _ hmem).read_at hrr hD
  have hlts := hrr.toBC_lifetimes_subset hva
  have hdisj := hinv.hiddenWf.2.2.1 x root hmem
  have hnot : ∀ τ : BC.Value,
      τ.lifetimes ⊆ (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC.lifetimes →
      ∀ a ∈ Ω.hidden, a ∉ τ.lifetimes := by
    intro τ hτs a ha hat
    have h : a ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hlts (hτs hat)⟩
    rw [hdisj] at h
    simp at h
  exact BC.Subtype.extend_nil_of_not_mem hD
    (hnot _ (fun a ha => by simp [Value.toBC, BC.Value.lifetimes, ha]))
    (hnot _ (fun a ha => by simp [Value.toBC, BC.Value.lifetimes, ha]))
    (hcw.weak hD).toBCWF.toL (hcw.weak hD).toBC_closed hτ.closed hsubΓ

/-- **Policy P's pins after Reorg-EndLifetimes**, by induction on the number of dead mutable
    borrows: while a visible dead mutable borrow of the current frame has a hidden initial
    lifetime, pin it; then no pin is pending and `sim_inv` holds. -/
theorem end_pins_aux {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (n : Nat) (Ω : Env), Ω.deadMbCount = n →
      Env.SimInvariantPending D Δ Γ Ω → BC.Endable D Δ.toBC Γ Ω.toBC →
      ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Ω hn hinv hend
  by_cases hdone : Env.DeadVisiblePinned Ω.hidden Ω
  · exact ⟨Ω, .refl, hinv.toSimInvariant (hinv.hiddenPinnedPending.hiddenPinned hdone), rfl⟩
  · simp only [Env.DeadVisiblePinned, not_forall, not_not] at hdone
    obtain ⟨π, ℓ, α₀, τ_p_0, τ_p, v_c, hr, hvis, hcur, -⟩ := hdone
    have hsub := hinv.endPinPremise hend hr hvis hcur
    obtain ⟨x, root, hget, hva⟩ := hvis
    have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
    have hrr : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
      cases hr with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact hr'
    obtain ⟨out, hwv⟩ := read_write_exists hrr (.pinnedMutBorrow ℓ α₀ τ_p_0 τ_p v_c.toBC v_c)
    have hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ τ_p_0 τ_p v_c.toBC v_c)
        (Ω.update π.pos out) := .base hl hwv rfl
    obtain ⟨hr₁, hinv₁, hto₁⟩ :=
      hinv.pinDeadMutBorrow hget hrr (.of_visibleAlong hva) hsub hw
        (fun π_b ℓ' a₀ p₀ p w hrb hvb ha => by
          obtain ⟨hcb, -⟩ := hinv.hiddenPinnedPending π_b _ hrb hvb a₀
            (by simp [Value.ownInitLfts]) ha
          exact hinv.endPinPremise hend hrb hvb hcb)
    have hlt' := EnvWrite.deadMbCount_pin hget hrr hw
    obtain ⟨Ω₁, hr₂, hinv₂, hto₂⟩ := ih _ (hn ▸ hlt') _ rfl hinv₁ (hto₁ ▸ hend)
    exact ⟨Ω₁, hr₁.trans hr₂, hinv₂, hto₂.trans hto₁⟩

end BorrowCheck.LLBCA

end
