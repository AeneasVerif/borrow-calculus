import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndShrBorrowsEndpoint
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Initialize

namespace BorrowCheck.LLBCA

/-- **KNOWN GAP — WF-CYCLE at the exit of `Reorg-EndLifetimes`.**

    `DirectReorg.endLifetimes` requires the final environment `Ωe` of the
    lifetime-ending phase to satisfy `Env.ClosedCycles`: *no cycle may be left
    broken when the phase ends*.  Nothing in the schedule established by
    `Env.ReorgInvariant.runHard` and `Env.simpleEndRun` produces that fact, and
    `Env.ReorgInvariant` deliberately does not carry it, because breaking a
    cycle is a legitimate intermediate state.

    **The statement is FALSE as it stands for the schedule this file runs.**
    `ReorgEnd-MutableBorrow-Kill` (`DirectReorgEnd.mutBorrowKill`) empties the
    borrow at `π_b` and writes the restored value at the disjoint `π_l`.  If a
    `CML` sat inside the borrowed value while its matching `CMB` sat *above*
    `π_b` — i.e. `π_b` is itself reached through that `CMB`'s `cycle` step —
    then after the kill the `CML` lives under `π_l`, which need not be under
    the `CMB` any more.  The pair is broken, and nothing in the remainder of the
    run dissolves it: `Value.NoHardPending` only constrains a `CML`'s optional
    current lifetime and `Value.pendingCount` charges a `CMB` with `β = ∅`
    nothing at all, so both the hard run and the simple-end run terminate with
    the broken pair in place.

    **What must change.**  The schedule must be extended with a
    *cycle-dissolution* cleanup that applies
    `ReorgEnd-CyclicMutableBorrow` (`DirectReorgEnd.cyclicMutBorrow`) to every
    broken pair.  Its hardest premise,
    `subtypedValSequence D Δ Γ Ω.loanSet v_c (τ_f :: τs) v_f`, is *already*
    reachable: `Env.WellFormed.cmbToCml` hands out both the matching `CML` and
    `HasType D Δ Γ v_c τ_f`, and `transportSubtypeSequenceBackward` then builds
    the sequence exactly as `Env.ReorgInvariant.restore_mutBorrow` does for an
    ordinary mutable borrow (a `restore_cyclicMutBorrow` is a near-copy of it).
    What is missing is (a) the invariant-preservation transport for that write
    pair — the dual of `Env.cyclicPairCreated_wellFormed`, itself still open —
    and (b) a combined termination measure, since the value written back at
    `π_l` may carry fresh pending obligations that re-enter the hard/simple
    runs, which may in turn break further cycles.

    See `reports/BLOCKERS-endlifetimes-closed-cycles.md`.  This is the same
    casualty of the deleted borrow-graph acyclicity as
    `Schedule.lean`'s `hpred`, and the `# TODO: cycles` section of `TODO.md`
    (graded `BorrowDep`) is the owner's plan for both. -/
private theorem Env.closedCyclesAtEndLifetimesExit {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_e : Env} {Ω'_r : BC.Env}
    (_hstart : Env.ClosedCycles Ω)
    (_hsteps : ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω Ω_e)
    (_hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_e)
    (_hhard : Ω_e.AllNoHard Alpha)
    (_hnone : Ω_e.noLifetimeFor Alpha) :
    Ω_e.ClosedCycles := by
  sorry

theorem reorganization_endLifetimes_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hall : BC.Endable D Δ.toBC Γ Alpha Ω.toBC)
    (hend : BC.Env.EndLifetimes D Alpha Ω.toBC Ω'_r) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧
      Ω'.toBC = Ω'_r := by
  have hreorgInv :=
    hinv.toReorgInvariant hgroup hall hend
  have hkillWf :
      LftCtxWellFormed (Γ.killSet Alpha) :=
    BC.IsEndableLftGroup.killSet_wellFormed
      hgroup hreorgInv.1
  have hdead : ∀ α ∈ Alpha,
      BC.LftDead (Γ.killSet Alpha) (some α) :=
    fun α hα => BC.LftCtx.dead_killSet hα
  have hendBatch :
      BC.Env.EndLifetimes D Alpha
        (Ω.endHardShrBorrows Alpha).toBC Ω'_r :=
    BC.Env.EndLifetimes.endHardShrBorrows_left
      hkillWf hdead
      hreorgInv.2.2.2.1 hreorgInv.2.2.2.2.2.1
      hend
  have hreorgInvBatch :=
    hreorgInv.endHardShrTarget hendBatch
  have hbatchSteps :
      ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω
        (Ω.endHardShrBorrows Alpha) :=
    Env.endHardShrBorrows_reorg hdead Ω
  have hbatchNoShr :
      (Ω.endHardShrBorrows Alpha).NoHardShrBorrow Alpha :=
    Env.endHardShrBorrows_noHardShr
  obtain ⟨Ω_h, hhardSteps, hreorgInvHard,
      hhardNoShr, hnoHard⟩ :=
    hreorgInvBatch.runHard hbatchNoShr
  obtain ⟨Ω_e, hsimpleSteps, hvalidEnd,
      hnoHardEnd, hnone⟩ :=
    Env.simpleEndRun hreorgInvHard.2.2.2.1 hnoHard
  obtain ⟨hreorgInvEnd, hsimpleNoShr⟩ :=
    hsimpleSteps.preserve hreorgInvHard hhardNoShr
  have hendingSteps :
      ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω Ω_e :=
    hbatchSteps.trans
      (hhardSteps.trans hsimpleSteps.toReorgEnd)
  have hclosedEnd : Ω_e.ClosedCycles :=
    Env.closedCyclesAtEndLifetimesExit
      (Env.consAnonList_nil Ω ▸ hinv.2)
      hendingSteps hreorgInvEnd hnoHardEnd hnone
  obtain ⟨Ω', hendLift, hinv', hto⟩ :=
    hreorgInvEnd.finish hnone hclosedEnd
  exact ⟨Ω',
    Reorg.single (.endLifetimes hgroup
      hreorgInv.2.2.1 rfl hendingSteps hnone hclosedEnd hendLift),
    hinv', hto⟩

end BorrowCheck.LLBCA
