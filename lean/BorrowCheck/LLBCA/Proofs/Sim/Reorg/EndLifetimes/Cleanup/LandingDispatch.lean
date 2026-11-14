module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapVShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.EvidenceBase

/-!
# The landing-site dispatch at a two-phase reserved loan (round 40)

`reports/bc3-atk-walkspine.md` §1.3 (crate `AtkWS.act_bot`): a live `RL(true)` value, whose BC view
is `resLoan α τ_p τ_c β τ_f`, may be typed down to a type-level `mut_loan ρ τ'` by
Subtype-ReservedLoan-Activate (`resLoanLeft`, trans-free form), so `Value.StructAtD` crosses it and
the outermost ⊥ of the field type lies strictly below it. The landing-site dispatch
(`Env.postWalk_progress_TODO`'s route) must then stop with `leafVml` **at the RL**. The inversion
`BC.SubtypeTF.structHead_mutLoan_inv_wvs` does not apply (a `resLoan` is no structural head);
`BC.SubtypeTF.resLoan_mutLoan_inv_ws` is its reserved-loan head case: Subtype-MutableLoan-Right,
-RightForget, or the activation, whose premises give the VML leaf's (`Forgettable(true, RL)` from
the activation guard; `kill ρ ⊢ RL ≤ τ'` for the self re-check). Proof-only. The inversion lives in
`Reorg/WrapVShared.lean` (F6″ WP-1, `reports/bc3-design-f6b.md` §9.1 D4).

Round 45 (F6″ §9.3.2): the dispatch at an activation no longer writes a VML at the RL; it
de-reserves it (`Value.RaiseWrap.leafRes`, `Env.PostWalkStepR`; `leafArl` when `filterLe ≠ ∅`).
`Forgettable.resLoan_of_activation_ws` is therefore no longer used at the leaf; it is kept for the
record of the Q1 question (`reports/bc3-w3-r41.md` §2).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **`Forgettable(true, RL)` from the activation guard** (round 41, the leaf premise of the
    landing-site dispatch at an `RL(true)` typed by Subtype-ReservedLoan-Activate,
    `BC.SubtypeTF.resLoan_mutLoan_inv_ws`'s third case): Forgettable-ReservedLoan's content premises
    from the guard `Forgettable(false, &none mut (τ_p | e))` (BC's Forgettable-MutableBorrow
    inverted: `e ≤ τ_p` and `Forgettable(true, e)`) and the relaxation `toBC v_c ≤ e` at the
    reservation's filter — `kill α ⊢ toBC v_c ≤ τ_p` at `∅` because the filter dies with `α`
    (`BC.Subtype.kill_filterLe`); the value-level forgettability of `v_c` from its BC view
    (`hfc`, e.g. `Forgettable.of_toBC_inside_folds`). The loan premise `hβ`
    (`Forgettable(true, mut_loan β τ_f)`) is **not** given by the guard: it is the open question
    of `reports/bc3-w3-r41.md` §2. -/
theorem Forgettable.resLoan_of_activation_ws {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f e : BC.Value}
    {τs : List BC.Value} {v_c : Value} {vis : Bool} (hD : D.WellFormed)
    (hs : BC.Subtype D Δ.toBC Γ (BC.LftSet.filterLe Γ α Α) v_c.toBC e)
    (hwm : BC.Value.WellFormedL D Δ.toBC (.mutBorrow none τ_p e))
    (hcl : (BC.Value.mutBorrow none τ_p e).Closed)
    (hf : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow none τ_p e))
    (hfc : BC.Forgettable D Δ.toBC Γ (BC.LftSet.filterLe Γ α Α) true v_c.toBC →
      Forgettable D Δ Γ (BC.LftSet.filterLe Γ α Α) true v_c)
    (hβ : BC.Forgettable D Δ.toBC Γ Α true (.mutLoan β (latestFuture τ_f τs))) :
    Forgettable D Δ Γ Α true (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) := by
  obtain ⟨hep, hfe⟩ := BC.Forgettable.mutBorrow_inv' hD hwm hcl hf
  have hep' : BC.Subtype D Δ.toBC Γ ∅ e τ_p := hep
  have h1 : BC.Subtype D Δ.toBC (Γ.kill α) ∅ v_c.toBC τ_p :=
    BC.Subtype.kill_filterLe (Γ₀ := Γ) (fun h => h)
      ((hs.mono (BC.Ctx.Le.kill_self Γ α)).trans
        ((hep'.mono (BC.Ctx.Le.kill_self Γ α)).mono_alpha (Finset.empty_subset _)))
  exact .resLoan rfl h1 (hfc (.subtype hs hfe.change_alpha_inside)) hβ

end BorrowCheck.LLBCA

end
