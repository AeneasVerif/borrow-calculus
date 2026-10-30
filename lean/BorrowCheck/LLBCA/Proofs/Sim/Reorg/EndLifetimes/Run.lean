module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsEndpoint
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.HiddenValidSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Initialize
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.DissolveStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndableDying
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ClosedCyclesSimple
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropResaturate

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The lifetime-ending phase of reorganization, in five steps:

1. **`endHardShrBorrows`** — kill every *hard* shared borrow in one batch;
2. **`runHard`** — discharge remaining hard ordinary and reserved obligations,
   activating pending reservations and returning cyclic reservations as needed;
3. **`simpleEndRun`** — clear the remaining target-dead runtime lifetimes;
4. **`dissolveRun`** — dissolve every *broken* cycle with
   `ReorgEnd-CyclicMutableBorrow` or `ReorgEnd-CyclicReservedBorrow`, so that
   `Env.ClosedCycles` holds again;
5. **`simpleEndRun`** once more — a dissolve writes back a value that may carry
   target-dead lifetimes, so `noLifetimeFor` has to be re-established;
   `SimpleReorgEnd` moves no cyclic loan or borrow, so closedness survives
   (`SimpleReorgEnd.closedCycles`).

Steps 4 and 5 *re-establish* `Env.ClosedCycles` rather than transporting it: the
phase does not preserve closedness, because `ReorgEnd-MutableBorrow-Kill` moves
a cyclic mutable loan out of its partner borrow whenever the loan sits inside
the value being given back. The environment's closedness at entry establishes
local closedness of each Var payload, which is maintained during cleanup;
whole-environment closedness is re-established later.

The step is followed by the drop of the hidden shared loans at `∅` (one
`Reorg-Subtype`) and by `Reorg-AddHiddenConstraint` steps: the phase may move a
value holding folded ADT values below a live shared loan
(`ReorgEnd-MutableBorrow-Kill`), and the constraints `shc_closed` then requires are
recorded by these steps. The output context is therefore a hidden extension of
`kill(Γ, Α)`, with the same BC view. -/
theorem reorganization_endLifetimes_sim_of {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r) :
    ∃ Γ' Ω', (Γ.killSet Alpha).HiddenExt Γ' ∧
      Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      Ω'.toBC = Ω'_r := by
  have hreorgInv :=
    hinv.toReorgInvariantOf hgroup hhid hendable hend
  have hdead : ∀ α, ¬ BC.LftLive (Γ.killSet Alpha) α →
      BC.LftDead (Γ.killSet Alpha) (some α) :=
    fun _ hα => BC.LftDead.mem hα
  have hendBatch :
      BC.Env.EndLifetimes D (Γ.killSet Alpha)
        (Ω.endHardShrBorrows (Γ.killSet Alpha)).toBC Ω'_r :=
    BC.Env.EndLifetimes.endHardShrBorrows_left
      hdead
      hreorgInv.allValid hreorgInv.wellFormed
      hend
  have hreorgInvBatch :=
    hreorgInv.endHardShrTarget hendBatch
  have hbatchSteps :
      ReorgEnd D Δ (Γ.killSet Alpha) Ω
        (Ω.endHardShrBorrows (Γ.killSet Alpha)) :=
    Env.endHardShrBorrows_reorg hdead Ω
  have hbatchNoShr :
      (Ω.endHardShrBorrows (Γ.killSet Alpha)).NoHardShrBorrow (Γ.killSet Alpha) :=
    Env.endHardShrBorrows_noHardShr
  have hpayloadBatch : ∀ {π name payload},
      EnvRead (Ω.endHardShrBorrows (Γ.killSet Alpha)) π (.var name payload) → payload.ClosedCycles :=
    Call.endHardShrBorrows_payload_property hreorgInv.wellFormed
      (fun hr => hr.var_payload_closed hreorgInv.wellFormed hinv.closedCycles)
  obtain ⟨Ω_h, hhardSteps, hreorgInvHard,
      hhardNoShr, hnoHard⟩ :=
    hreorgInvBatch.runHard_checked hhid hbatchNoShr
  have hpayloadHard : ∀ {π name payload}, EnvRead Ω_h π (.var name payload) → payload.ClosedCycles :=
    (hhardSteps.var_payload_property hpayloadBatch hpayloadBatch
      Value.ClosedCycles.hiddenShrLoanEnd (fun _ _ hc => hc)).1
  obtain ⟨Ω_e, hsimpleSteps, -,
      hnoHardEnd, -⟩ :=
    Env.simpleEndRun hreorgInvHard.allValid hnoHard
      (hnoHard.pendingFuturesValid hreorgInvHard.wellFormed)
  obtain ⟨hreorgInvEnd, hsimpleNoShr⟩ :=
    hsimpleSteps.preserve hreorgInvHard hhid hhardNoShr
  have hpayloadEnd : ∀ {π name payload}, EnvRead Ω_e π (.var name payload) → payload.ClosedCycles :=
    ((hsimpleSteps.checked hreorgInvHard hhid hhardNoShr).var_payload_property hpayloadHard hpayloadHard
      Value.ClosedCycles.hiddenShrLoanEnd (fun _ _ hc => hc)).1
  /- **Phase 3a** — dissolve every broken cycle. -/
  obtain ⟨Ω_c, hdissolveChecked, hreorgInvCyc,
      hnoShrCyc, hnoHardCyc, hclosedCyc⟩ :=
    Env.dissolveRun_checked hreorgInvEnd hhid hsimpleNoShr hnoHardEnd hpayloadEnd
  have hdissolve := hdissolveChecked.toReorgEnd
  /- **Phase 3b** — one more simple-end run. -/
  obtain ⟨Ω_f, hsimpleSteps₂, -,
      -, hnoneFin⟩ :=
    Env.simpleEndRun hreorgInvCyc.allValid hnoHardCyc
      (hnoHardCyc.pendingFuturesValid hreorgInvCyc.wellFormed)
  obtain ⟨hreorgInvFin, _⟩ :=
    hsimpleSteps₂.preserve hreorgInvCyc hhid hnoShrCyc
  have hclosedFin : Ω_f.ClosedCycles :=
    SimpleReorgEnd.closedCycles hclosedCyc hsimpleSteps₂
  have hendingSteps :
      ReorgEnd D Δ (Γ.killSet Alpha) Ω Ω_f :=
    hbatchSteps.trans
      (hhardSteps.toReorgEnd.trans
        (hsimpleSteps.toReorgEnd.trans
          (hdissolve.trans hsimpleSteps₂.toReorgEnd)))
  /- **Phase 4 — the exit is at the permissive mode**
     (`Env.ReorgInvariant.finish`): `ReorgEnd-SharedLoan` retargets a shared loan
     of a dead lifetime to `∅` preserving its visibility, so the phase
     necessarily exits with hidden shared loans at `∅` whose only enclosing
     justifier is dead — a shape the strict mode rejects, and one no retargeting
     can repair. One further `Reorg-Subtype` step **drops** every such loan
     (`Subtype-SharedLoan-Dead-Left` at `Lft-Empty-Dead`); it leaves `Ω.toBC`
     unchanged because `toBC`'s hidden-SL case erases a hidden loan outright,
     so the BC image pinned by `Env.ReorgInvariant` survives. Reorg-AddHiddenConstraint
     steps then re-saturate the hidden constraints (`Env.dropDeadHidden_resaturate_sim`). -/
  obtain ⟨Ω', hendLift, hinv', hdrop', hclosed', hto⟩ :=
    hreorgInvFin.finish hhid hnoneFin hclosedFin
  have hH' : Ω'.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden :=
    (hendLift.hiddenOf_subset.trans hreorgInvFin.hiddenInv.hiddenSub).trans
      (LftCtx.hidden_subset_killSet hhid)
  have hhcv' : HiddenConstraintsValid (Γ.killSet Alpha) Ω' := by
    have hhcv : HiddenConstraintsValid Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenConstraintsValid
    have hbatch := (hhcv.killSet (Α := Alpha)).of_hcvPositions
      (Env.hcvPositions_endHardShrBorrows (Ξ := Γ.killSet Alpha) Ω)
    have hhard := hhardSteps.hiddenConstraintsValid hbatch
    have hsimple :=
      (hsimpleSteps.checked hreorgInvHard hhid hhardNoShr).hiddenConstraintsValid hhard
    have hcyc := hdissolveChecked.hiddenConstraintsValid hsimple
    have hfin := (hsimpleSteps₂.checked hreorgInvCyc hhid hnoShrCyc).hiddenConstraintsValid hcyc
    exact hfin.of_hcvPositions hendLift.hcvPositions
  obtain ⟨Γ', hext, hdropSteps, hsim''⟩ :=
    Env.dropDeadHidden_resaturate_sim hinv.core.wellFormedAndLive.declsWf hinv' hdrop' hclosed'
      (hendLift.borrowDepAcyclic hreorgInvFin.borrowDepAcyclic)
      (hreorgInvFin.outerFrozen.endLifetimes hreorgInvFin.group hhid hnoneFin hendLift)
      hH' hhcv'
  exact ⟨Γ', Ω'.dropDeadHidden, hext,
    (Reorg.single (.endLifetimes hgroup hhid
      (hreorgInv.endableDying hhid) rfl hendingSteps hnoneFin hclosedFin
      hendLift)).trans
      hdropSteps,
    hsim'', by rw [Env.toBC_dropDeadHidden, hto]⟩

/-- The regular entry: BC's own `Reorg-EndLifetimes` premise makes every named
    binding endable. -/
theorem reorganization_endLifetimes_sim {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) Ω.toBC)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r) :
    ∃ Γ' Ω', (Γ.killSet Alpha).HiddenExt Γ' ∧
      Reorg D Δ Γ Ω Γ' Ω' ∧
      Env.SimInvariant D Δ Γ' [] Ω' ∧
      Ω'.toBC = Ω'_r :=
  reorganization_endLifetimes_sim_of hinv hgroup hhid
    (hinv.toReorgInvariant hgroup hhid hall hend).endable hend

end BorrowCheck.LLBCA

end
