import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndShrBorrowsEndpoint
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Initialize
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DissolveStep
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ClosedCyclesSimple

namespace BorrowCheck.LLBCA

/-- The lifetime-ending phase of reorganization, in five steps:

1. **`endHardShrBorrows`** — kill every *hard* shared borrow in one batch;
2. **`runHard`** — kill every remaining hard obligation, one
   `ReorgEnd-MutableBorrow-Kill` / `-Cyclic` at a time;
3. **`simpleEndRun`** — clear the remaining pending lifetimes of `Alpha`;
4. **`dissolveRun`** — dissolve every *broken* cycle with
   `ReorgEnd-CyclicMutableBorrow`, so that `Env.ClosedCycles` holds again;
5. **`simpleEndRun`** once more — a dissolve writes back a value that may carry
   dead lifetimes of `Alpha`, so `noLifetimeFor` has to be re-established;
   `SimpleReorgEnd` moves no cyclic loan or borrow, so closedness survives
   (`SimpleReorgEnd.closedCycles`).

Steps 4 and 5 replace the former `Env.closedCyclesAtEndLifetimesExit`, which
claimed `Env.ClosedCycles` was *preserved* by the phase.  It is not:
`ReorgEnd-MutableBorrow-Kill` moves a cyclic mutable loan out of its partner
borrow whenever the loan sits inside the value being given back
(`lean/witness/S7BrokenCycle.lean` exhibits a two-binding environment where
exactly that happens).  Closedness is therefore *re-established*, not
transported, and the environment's closedness at entry is not used. -/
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
  obtain ⟨Ω_e, hsimpleSteps, _hvalidEnd,
      hnoHardEnd, _hnoneEnd⟩ :=
    Env.simpleEndRun hreorgInvHard.2.2.2.1 hnoHard
  obtain ⟨hreorgInvEnd, hsimpleNoShr⟩ :=
    hsimpleSteps.preserve hreorgInvHard hhardNoShr
  /- **Phase 3a** — dissolve every broken cycle. -/
  obtain ⟨Ω_c, hdissolve, hreorgInvCyc,
      hnoShrCyc, hnoHardCyc, hclosedCyc⟩ :=
    Env.dissolveRun hreorgInvEnd hsimpleNoShr hnoHardEnd
  /- **Phase 3b** — one more simple-end run. -/
  obtain ⟨Ω_f, hsimpleSteps₂, _hvalidFin,
      _hnoHardFin, hnoneFin⟩ :=
    Env.simpleEndRun hreorgInvCyc.2.2.2.1 hnoHardCyc
  obtain ⟨hreorgInvFin, _⟩ :=
    hsimpleSteps₂.preserve hreorgInvCyc hnoShrCyc
  have hclosedFin : Ω_f.ClosedCycles :=
    SimpleReorgEnd.closedCycles hclosedCyc hsimpleSteps₂
  have hendingSteps :
      ReorgEnd D Δ (Γ.killSet Alpha) Alpha Ω Ω_f :=
    hbatchSteps.trans
      (hhardSteps.trans
        (hsimpleSteps.toReorgEnd.trans
          (hdissolve.trans hsimpleSteps₂.toReorgEnd)))
  obtain ⟨Ω', hendLift, hinv', hto⟩ :=
    hreorgInvFin.finish hnoneFin hclosedFin
  exact ⟨Ω',
    Reorg.single (.endLifetimes hgroup
      hreorgInv.2.2.1 rfl hendingSteps hnoneFin hclosedFin hendLift),
    hinv', hto⟩

end BorrowCheck.LLBCA
