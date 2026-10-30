/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropResaturate — the closing steps
  of the lifetime-ending phase: the drop of the hidden shared loans at `∅` (one
  `Reorg-Subtype`), then `Reorg-AddHiddenConstraint` steps re-saturating the hidden
  constraints.

  The lifetime-ending phase does not keep `shc_closed`: `ReorgEnd-MutableBorrow-Kill` may move a
  value holding folded ADT values below a live shared loan, and the shared borrows of that loan
  then require constraints `λ ≤ η` that the context does not entail. The reference discharges
  them by Reorg-AddHiddenConstraint (`doc/Proofs/llbca.typ`, § Lifetime contexts, after the
  definition of `shc_closed`). The re-saturation only needs `hidden_constraints_valid`, and the
  saturated context satisfies `shc_closed` (`ShcClosed.of_saturated`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Resaturate

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- The drop of the hidden shared loans at `∅` keeps `hidden(Ω)`. -/
theorem Env.hiddenOf_dropDeadHidden_subset (Ω : Env) :
    Ω.dropDeadHidden.hiddenOf.toFinset ⊆ Ω.hiddenOf.toFinset := by
  intro x hx
  obtain ⟨bv, hbv, hx⟩ := Env.mem_hiddenOf_bindings.mp (Multiset.mem_toFinset.mp hx)
  rw [Env.bindings_dropDeadHidden] at hbv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hbv
  rw [Value.hiddenOf_dropDeadHidden] at hx
  exact Multiset.mem_toFinset.mpr (Env.mem_hiddenOf_bindings.mpr ⟨p, hp, hx⟩)

/-- The simulation invariant at a hidden extension `Γ'` of `Γ`, from its conjuncts at `Γ`
    other than the validity and the closure of the hidden constraints, which are given at
    `Γ'` (as `Env.SimInvariant.addHidden`, without the closure at `Γ`). -/
theorem Env.SimInvariant.of_parts_addHidden {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    (hext : Γ.HiddenExt Γ')
    (hcore : Env.CoreSimInvariant D Δ Γ [] Ω)
    (hcc : Env.ClosedCycles (Env.consAnonList [] Ω))
    (hac : (Env.consAnonList [] Ω).BorrowDepAcyclic)
    (hhwf : HiddenWf D Γ (Env.consAnonList [] Ω))
    (hcov : CyclicSetsCovered Γ (Env.consAnonList [] Ω))
    (hhcv : HiddenConstraintsValid Γ' (Env.consAnonList [] Ω))
    (hshc : ShcClosed Γ' (Env.consAnonList [] Ω)) :
    Env.SimInvariant D Δ Γ' [] Ω := by
  have hle := hext.ctxLe
  have hlive : Γ'.live = Γ.live := hext.1
  have hhidden : Γ'.hidden = Γ.hidden := hext.2.2.1
  have hDeadBack : ∀ γ : Option Lifetime, BC.LftDead Γ' γ → BC.LftDead Γ γ := by
    intro γ hdead
    cases γ with
    | none => exact BC.LftDead.empty
    | some x =>
        refine BC.LftDead.mem (fun hl => hdead.not_live ?_)
        show x ∈ Γ'.live
        rw [hlive]
        exact hl
  have hliveF : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α := by
    intro α hα
    show α ∈ Γ'.live
    rw [hlive]
    exact hα
  exact ⟨hcore.addHiddenConstraints hext hhwf, hcc, hac, hhwf.mono hhidden, hhcv,
    hcov.mono hle hhidden hDeadBack hliveF, hshc⟩

/-- **The closing steps of `Reorg-EndLifetimes`.** One `Reorg-Subtype` drops every hidden
    shared loan of the empty lifetime (`Env.dropDeadHidden_sim`), then finitely many
    `Reorg-AddHiddenConstraint` steps re-saturate the hidden constraints
    (`HiddenConstraintsValid.resaturate`): the output context is a hidden extension of `Γ`
    (same BC view), and satisfies `shc_closed` by saturation. Only the validity of the hidden
    constraints is needed from the ending phase. -/
theorem Env.dropDeadHidden_resaturate_sim (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hdrop : Env.AnonDroppable D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hH : Ω.hiddenOf.toFinset ⊆ Γ.hidden)
    (hhcv : HiddenConstraintsValid Γ Ω) :
    ∃ Γ', Γ.HiddenExt Γ' ∧ Reorg D Δ Γ Ω Γ' Ω.dropDeadHidden ∧
      Env.SimInvariant D Δ Γ' [] Ω.dropDeadHidden := by
  have hbindings := Env.dropDeadHidden_retargets hwf
  have hfrozen' : Env.OuterFramesFrozen Γ Ω.dropDeadHidden := by
    intro p hp
    rw [Env.outFrames_bindings_dropDeadHidden] at hp
    obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hp
    subst hpq
    exact Value.AllValidLifetimes.erase_dropDeadHidden (hfrozen q hq)
  obtain ⟨hcore, hcc, hac, hhwf, hhcv', hcov⟩ :=
    hbindings.simInvariantParts_of_permissive hD hwf hdrop hclosed hacyc hfrozen' hhcv
  have hhcv₀ : HiddenConstraintsValid Γ Ω.dropDeadHidden := by
    simpa only [Env.consAnonList_nil] using hhcv'
  obtain ⟨Γs, hrs, hext, hhcvs, hsat⟩ := hhcv₀.resaturate (D := D) (Δ := Δ)
  have hsb₀ : Env.SharedBorrowsBelowLoans Γ (Env.consAnonList [] Ω.dropDeadHidden) :=
    hcore.wellFormedAndLive.toWellFormed.sharedBorrowsBelowLoans
  rw [Env.consAnonList_nil] at hsb₀
  have hHs : Ω.dropDeadHidden.hiddenOf.toFinset ⊆ Γs.hidden := by
    rw [hext.2.2.1]
    exact (Env.hiddenOf_dropDeadHidden_subset Ω).trans hH
  have hshc : ShcClosed Γs Ω.dropDeadHidden :=
    ShcClosed.of_saturated (hsb₀.mono hext.ctxLe) hHs hsat
  refine ⟨Γs, hext,
    (Reorg.single (DirectReorg.subtype rfl
      (hbindings.envSubtype (Env.frames_dropDeadHidden Ω).symm)
      (Env.AllValidLifetimes.dropDeadHidden hwf.allLive))).trans hrs, ?_⟩
  exact Env.SimInvariant.of_parts_addHidden hext hcore hcc hac hhwf hcov
    (by simpa only [Env.consAnonList_nil] using hhcvs)
    (by simpa only [Env.consAnonList_nil] using hshc)

end BorrowCheck.LLBCA

end
