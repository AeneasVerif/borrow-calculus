module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsEndpoint
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Initialize
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.DissolveStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndableDying
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ClosedCyclesSimple
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden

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
whole-environment closedness is re-established later. -/
theorem reorganization_endLifetimes_sim_of {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha)
      ((Γ.killSet Alpha).extend Ω.hidden []) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧
      Ω'.toBC = Ω'_r := by
  have hreorgInv :=
    hinv.toReorgInvariantOf hgroup hendable hend
  have hX := Env.HiddenWfEnd.not_live_killSet hreorgInv.hiddenWf Alpha
  have hdead : ∀ α, ¬ BC.LftLive (Γ.killSet Alpha) α →
      BC.LftDead (Γ.killSet Alpha) (some α) :=
    fun _ hα => BC.LftDead.mem hα
  have hdeadΞ : ∀ α, ¬ BC.LftLive ((Γ.killSet Alpha).extend Ω.hidden []) α →
      BC.LftDead ((Γ.killSet Alpha).extend Ω.hidden []) (some α) :=
    fun _ hα => BC.LftDead.mem hα
  have hwfΞ : Env.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω true :=
    (Env.WellFormed.extend_hidden_iff hX).mpr hreorgInv.wellFormed
  /- **Phase 1** — end the hard shared borrows in one batch, deciding deadness in
     `Ξh = kill(Γ, Α) ∪ {hidden(Ω), ∅}`. -/
  have hendBatch :=
    BC.Env.EndLifetimes.endHardShrBorrows_left hdead hreorgInv.allValid hreorgInv.wellFormed hend
  have hreorgInvBatch := hreorgInv.endHardShrTarget hendBatch
  have hbatchSteps :
      ReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω
        (Ω.endHardShrBorrows ((Γ.killSet Alpha).extend Ω.hidden [])) :=
    Env.endHardShrBorrows_reorg hdeadΞ Ω
  have hbatchNoShr :
      (Ω.endHardShrBorrows ((Γ.killSet Alpha).extend Ω.hidden [])).NoHardShrBorrow
        ((Γ.killSet Alpha).extend Ω.hidden []) :=
    Env.endHardShrBorrows_noHardShr
  have hctxB : (Γ.killSet Alpha).extend
        (Ω.endHardShrBorrows ((Γ.killSet Alpha).extend Ω.hidden [])).hidden [] =
      (Γ.killSet Alpha).extend Ω.hidden [] :=
    BC.LftCtx.extend_nil_congr _
      (Env.HiddenWfEnd.reorgEnd_selfref hbatchSteps hreorgInv.hiddenWf).1
  have hpayloadBatch : ∀ {π name payload},
      EnvRead (Ω.endHardShrBorrows ((Γ.killSet Alpha).extend Ω.hidden [])) π
        (.var name payload) → payload.ClosedCycles :=
    Call.endHardShrBorrows_payload_property hwfΞ
      (fun hr => hr.var_payload_closed hreorgInv.wellFormed hinv.closedCycles)
  /- **Phase 2** — the hard obligations. -/
  obtain ⟨Ω_h, hhardSteps, hreorgInvHard, hhardNoShr, hnoHard⟩ :=
    hreorgInvBatch.runHard_checked (by rw [hctxB]; exact hbatchNoShr)
  have hctxH : (Γ.killSet Alpha).extend Ω_h.hidden [] = (Γ.killSet Alpha).extend Ω.hidden [] :=
    (BC.LftCtx.extend_nil_congr _
      (Env.HiddenWfEnd.reorgEnd_selfref hhardSteps.toReorgEnd hreorgInvBatch.hiddenWf).1).trans
      hctxB
  rw [hctxB] at hhardSteps hnoHard
  have hpayloadHard : ∀ {π name payload}, EnvRead Ω_h π (.var name payload) →
      payload.ClosedCycles :=
    (hhardSteps.var_payload_property hpayloadBatch hpayloadBatch
      Value.ClosedCycles.hiddenShrLoanEnd (fun _ _ hc => hc)).1
  /- **Phase 3** — the simple ends. -/
  have hfutureOf : ∀ {Ω₁ : Env} {Ω₁'_r : BC.Env},
      Env.ReorgInvariant D Δ Γ Alpha Ω₁'_r Ω₁ →
      Ω₁.AllNoHard ((Γ.killSet Alpha).extend Ω₁.hidden []) →
      Ω₁.PendingFuturesValid ((Γ.killSet Alpha).extend Ω₁.hidden []) := by
    intro Ω₁ Ω₁'_r hi hn
    have hX₁ := Env.HiddenWfEnd.not_live_killSet hi.hiddenWf Alpha
    have hlive₁ : ∀ x ∈ Ω₁.hidden, x ∈ ((Γ.killSet Alpha).extend Ω₁.hidden []).live :=
      fun x hx => (BC.LftCtx.extend_nil_live _ _ x).2 (Or.inr hx)
    have h : Ω₁.PendingFuturesValid
        (((Γ.killSet Alpha).extend Ω₁.hidden []).extend Ω₁.hidden []) :=
      Env.AllNoHard.pendingFuturesValid hn
      ((Env.WellFormed.extend_hidden_iff hX₁).mpr hi.wellFormed)
    rwa [BC.LftCtx.extend_nil_of_live hlive₁] at h
  rw [← hctxH] at hnoHard
  obtain ⟨Ω_e, hsimpleSteps, -, hnoHardEnd, -⟩ :=
    Env.simpleEndRun hreorgInvHard.allValid hnoHard (hfutureOf hreorgInvHard hnoHard)
  obtain ⟨hreorgInvEnd, hsimpleNoShr⟩ :=
    hsimpleSteps.preserve hreorgInvHard hhardNoShr
  have hpayloadEnd : ∀ {π name payload}, EnvRead Ω_e π (.var name payload) →
      payload.ClosedCycles :=
    ((hsimpleSteps.checked hreorgInvHard hhardNoShr).var_payload_property hpayloadHard
      hpayloadHard Value.ClosedCycles.hiddenShrLoanEnd (fun _ _ hc => hc)).1
  have hhidE := SimpleReorgEnd.hidden_eq hsimpleSteps
  /- **Phase 3a** — dissolve every broken cycle. -/
  obtain ⟨Ω_c, hdissolve, hreorgInvCyc, hnoShrCyc, hnoHardCyc, hclosedCyc⟩ :=
    Env.dissolveRun_checked hreorgInvEnd hsimpleNoShr (by rw [hhidE]; exact hnoHardEnd)
      hpayloadEnd
  have hctxC : (Γ.killSet Alpha).extend Ω_c.hidden [] =
      (Γ.killSet Alpha).extend Ω_e.hidden [] :=
    BC.LftCtx.extend_nil_congr _
      (Env.HiddenWfEnd.reorgEnd_selfref hdissolve.toReorgEnd hreorgInvEnd.hiddenWf).1
  rw [← hctxC] at hnoHardCyc
  /- **Phase 3b** — one more simple-end run. -/
  obtain ⟨Ω_f, hsimpleSteps₂, -, -, hnoneFin⟩ :=
    Env.simpleEndRun hreorgInvCyc.allValid hnoHardCyc (hfutureOf hreorgInvCyc hnoHardCyc)
  obtain ⟨hreorgInvFin, _⟩ :=
    hsimpleSteps₂.preserve hreorgInvCyc hnoShrCyc
  have hhidF := SimpleReorgEnd.hidden_eq hsimpleSteps₂
  rw [← hhidF, Env.pendingCount_eq_zero] at hnoneFin
  have hclosedFin : Ω_f.ClosedCycles :=
    SimpleReorgEnd.closedCycles hclosedCyc hsimpleSteps₂
  have hsimpleE : ReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω_h Ω_e := by
    have h := hsimpleSteps.toReorgEnd (D := D) (Δ := Δ)
    rwa [hctxH] at h
  have hdissolveE : ReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω_e Ω_c := by
    have h := hdissolve.toReorgEnd
    rwa [hhidE, hctxH] at h
  have hsimpleE₂ : ReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω_c Ω_f := by
    have h := hsimpleSteps₂.toReorgEnd (D := D) (Δ := Δ)
    rwa [hctxC, hhidE, hctxH] at h
  have hendingSteps :
      ReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω_f :=
    hbatchSteps.trans
      (hhardSteps.toReorgEnd.trans
        (hsimpleE.trans (hdissolveE.trans hsimpleE₂)))
  /- **Phase 4 — the exit is at the permissive mode**
     (`Env.ReorgInvariant.finish`): `ReorgEnd-SharedLoan` retargets a shared loan
     of a dead lifetime to `∅` preserving its visibility, so the phase
     necessarily exits with hidden shared loans at `∅` whose only enclosing
     justifier is dead — a shape the strict mode rejects, and one no retargeting
     can repair. One further `Reorg-Subtype` step **drops** every such loan
     (`Subtype-SharedLoan-Dead-Left` at `Lft-Empty-Dead`); it leaves `Ω.toBC`
     unchanged because `toBC`'s hidden-SL case erases a hidden loan outright,
     so the BC image pinned by `Env.ReorgInvariant` survives. -/
  obtain ⟨Ω', hendLift, hinv', hdrop', hclosed', hhw', hto⟩ :=
    hreorgInvFin.finish hnoneFin hclosedFin
  obtain ⟨Ω'', hdropStep, hsim'', hto''⟩ :=
    Env.dropDeadHidden_sim hinv.core.wellFormedAndLive.declsWf hinv' hdrop' hclosed'
      (hendLift.borrowDepAcyclic hreorgInvFin.borrowDepAcyclic) hhw'
      ((Env.OuterFramesFrozen.reorgEnd_exit hgroup
          (by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen)
          (by simpa only [Env.consAnonList_nil] using hinv.closedCycles)
          hendingSteps).endLifetimes hreorgInvFin.group hnoneFin hendLift)
  exact ⟨Ω'',
    (Reorg.single (.endLifetimes hgroup
      hreorgInv.endableDying rfl hendingSteps hnoneFin hclosedFin
      hendLift)).trans
      hdropStep,
    hsim'', by rw [hto'', hto]⟩

/-- The regular entry: BC's own `Reorg-EndLifetimes` premise makes every named
    binding endable. -/
theorem reorganization_endLifetimes_sim {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hall : BC.Endable D Δ.toBC (Γ.killSet Alpha) Ω.toBC)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧
      Ω'.toBC = Ω'_r :=
  reorganization_endLifetimes_sim_of hinv hgroup
    (hinv.toReorgInvariant hgroup hall hend).endable hend

end BorrowCheck.LLBCA

end
