module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HeaderClosed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PinHeaderGood

@[expose] public section

namespace BorrowCheck.LLBCA

/-!
# The End-exit kit across a pin (KI-b)

`reports/bc3-w3-carry-run554.md` Checkpoint 4, `reports/bc3-inv-pin-anon.md` §1. A pin
(Reorg-PinDeadMutableBorrow) replaces one dead mutable borrow `M` by a pinned one with the same
content and BC view (`pin_childAt`), and keeps `Γ`, the hidden lifetimes and the anchor pairs.
* A pin keeps the header status of the positions not below it (`Env.BCHeaderAt.pin_fwd`).
* The kit carries no dead-form conjunct (R27.26 R2b), so a pin needs no form below it.

(Moved here from `ExitKit.lean`, which is upstream of the header transport.)
-/

/-- A pin keeps the header status of every position not extending the pin position. -/
theorem Env.BCHeaderAt.pin_fwd {D : BC.DeclCtx} {Ω Ω' : Env} {π : Path} {old nt : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω') (hbc : nt.toBC = old.toBC) {ρ : Path}
    (hρ : ρ.pos = π.pos → ∀ T, ρ.projs ≠ π.projs ++ T) {β : Option Lifetime} {P C : BC.Value}
    (h : Ω.BCHeaderAt D ρ β P C) : ∃ C', Ω'.BCHeaderAt D ρ β P C' := by
  obtain ⟨b, v, hb, hh⟩ := Env.bcHeaderAt_iff_value.mp h
  by_cases hpos : ρ.pos = π.pos
  · obtain ⟨hl, hwr, hΩ⟩ := hw
    rename_i root out
    subst hΩ
    have hl' : Ω.lookup π.pos = some v := by simp [Env.lookup, ← hpos, hb]
    obtain rfl := Option.some.inj (hl.symm.trans hl')
    have hro : Read root π.projs old := by
      cases hr with
      | base hl₂ hr₂ =>
          rw [hl] at hl₂
          cases hl₂
          exact hr₂
    obtain ⟨C', hh'⟩ := hh.retype_fwd hwr hro
      (Value.RetypeViews.of_toBC_eq (D := D) (Δ := TyVarCtx.empty) (K := BC.LftCtx.empty) hro hbc)
      (hρ hpos)
    refine ⟨C', Env.bcHeaderAt_iff_value.mpr ⟨b, out, ?_, hh'⟩⟩
    rw [hpos, Env.bindings_update Ω π.pos out (by rw [← hpos]; exact hb),
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp (by rw [← hpos]; exact hb)).1]
  · exact ⟨C, Env.bcHeaderAt_iff_value.mpr ⟨b, v, by rw [hw.bindings_getElem?_ne hpos]; exact hb,
      hh⟩⟩

/-- **A pin keeps the End-exit kit**: `pmb_anchors_hidden` is
    `Env.PmbAnchorsHidden.pinDeadMutBorrow`, and the pinned borrow is no fold. -/
theorem Env.ExitKit.pin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Value} {v_c : Value} (h : Env.ExitKit D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hm : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c)) (hpa : root.PinAlong π.projs)
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω') :
    Env.ExitKit D Δ Γ Ω' := by
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hm
  exact ⟨h.pmbAnchorsHidden.pinDeadMutBorrow hhw hr hw (hpa.bot_not_mem),
    Env.PhiFoldExists.envWrite_sameChildren h.phiFoldExists hr hw (fun e => (pin_childAt e).symm)
      (fun he => by cases he)⟩

/-- **The End-exit kit is kept by the pins of policy P**, with no open obligation
    (`Env.ExitKit.pin`). -/
theorem Env.ExitKit.pinStable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Env.PinStable Γ (Env.ExitKit D Δ Γ) :=
  fun hhw hget hm hpa hw h => h.pin hhw hget hm hpa hw

end BorrowCheck.LLBCA

end
