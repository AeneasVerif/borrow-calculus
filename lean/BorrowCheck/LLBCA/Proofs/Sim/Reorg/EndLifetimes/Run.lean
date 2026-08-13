import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndShrBorrowsEndpoint
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Initialize

namespace BorrowCheck.LLBCA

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
  obtain ⟨Ω', hendLift, hinv', hto⟩ :=
    hreorgInvEnd.finish hnone
  exact ⟨Ω',
    Reorg.single (.endLifetimes hgroup
      hreorgInv.2.2.1 rfl hendingSteps hnone hendLift),
    hinv', hto⟩

end BorrowCheck.LLBCA
