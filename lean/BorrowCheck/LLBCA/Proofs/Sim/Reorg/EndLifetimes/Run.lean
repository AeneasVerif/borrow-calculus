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
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.KillStepsOuter
public import BorrowCheck.BC.Proofs.EndableEnd

@[expose] public section

namespace BorrowCheck.LLBCA

/-- TODO(selfref): case N (`reports/bc3-callerloan-reveal.md` §5, `reports/bc3-r22w1-caseN.md`).
    `Env.OuterContentCovered` at the entry `Ω` of the lifetime-ending phase and at every state of
    its checked run after the batch of hard shared borrows. It is not a consequence of the state:
    in `Ξh` the hard lifetime of the node is dead, so the typing `Ξh ⊢ v_c : τ_c` of the content
    of the pinned or cyclic mutable borrow also holds with `mut_loan β'' L''` (resp. the borrow
    type) at the node's path, the callee having added `α₀ ≤ β''`. Missing: a framing certificate
    (`Call/**`, carried through `FrameTransport` like the kill-step carry) recorded when the callee
    reveals a caller lifetime `h` (Reorg-Unfold, Eval-Match): every non-MB node of a caller
    pinned or cyclic mutable borrow content at a visible named path whose hard initial lifetime is
    `h` lies strictly below a `⊥` of the stored type `τ_c` (`h` is live and unconstrained, the
    node's view mentions `h` by its local well-formedness, `τ_c` is `h`-free by `hidden_wf`);
    `τ_c` and the path stay fixed (named outer views are frozen), and the current typing
    `has_type(v_c, τ_c)` inverted at that `⊥` (Subtype-Bot) gives the forgettable ancestor, at the
    entry and along the run (a give-back into an outer loan targets a loan whose initial lifetime
    dies, hence a revealed one, below the same `⊥`). -/
theorem Env.SimInvariant.outerContentCovered {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) {s : Env}
    (hs : s = Ω ∨ ∃ Ω'_r : BC.Env, ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
        (Ω.endHardShrBorrows ((Γ.killSet Alpha).extend Ω.hidden [])) s ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r s) :
    Env.OuterContentCovered D Δ ((Γ.killSet Alpha).extend s.hidden []) s := by
  sorry

/-- The outer-frame facts at the entry of the lifetime-ending phase: `frozen_kill_steps` lowered
    to `kill(Γ, Α)` (`Env.FrozenKillSteps.killSet`), `outer_frozen`, the absence of outer
    cycle entries (`closed_cycles`), and `Env.OuterContentCovered`. -/
theorem Env.SimInvariant.phaseOuterFacts_entry {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) : Env.PhaseOuterFacts D Δ Γ Alpha Ω := by
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hfks : Env.FrozenKillSteps D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.frozenKillSteps.1
  exact ⟨hfks.killSet hgroup hhw.not_live,
    by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen,
    Env.ClosedCycles.outerCycleFree (by simpa only [Env.consAnonList_nil] using hinv.closedCycles),
    hinv.outerContentCovered hgroup (.inl rfl)⟩

/-- The outer-frame facts along the runtime phase, after the batch of hard shared borrows:
    `frozen_kill_steps` by `ReorgEnd.frozenKillSteps`, `outer_frozen` and the absence of outer
    cycle entries by `Env.OuterFramesFrozen.reorgEnd_exit_cycleFree`. -/
theorem Env.SimInvariant.phaseOuterFacts_batch {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) :
    ∀ s, ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
        (Ω.endHardShrBorrows ((Γ.killSet Alpha).extend Ω.hidden [])) s →
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r s → Env.PhaseOuterFacts D Δ Γ Alpha s := by
  intro s hs hri
  have hdeadΞ : ∀ α, ¬ BC.LftLive ((Γ.killSet Alpha).extend Ω.hidden []) α →
      BC.LftDead ((Γ.killSet Alpha).extend Ω.hidden []) (some α) :=
    fun _ hα => BC.LftDead.mem hα
  obtain ⟨hof, hcf⟩ := Env.OuterFramesFrozen.reorgEnd_exit_cycleFree hgroup
    (by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen)
    (by simpa only [Env.consAnonList_nil] using hinv.closedCycles)
    ((Env.endHardShrBorrows_reorg hdeadΞ Ω).trans hs.toReorgEnd)
  exact ⟨ReorgEnd.frozenKillSteps hinv hgroup (Env.endHardShrBorrows_shr hdeadΞ Ω) hs hri,
    hof, hcf, hinv.outerContentCovered hgroup (.inr ⟨Ω'_r, hs, hri⟩)⟩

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

The phase exits at the permissive mode; the closing drop of the hidden shared loans at `∅`
(`Env.dropDeadHidden_sim`, `Env.dropDeadHidden_simPending`) is left to the callers. -/
theorem reorganization_endLifetimes_phase {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha)
      ((Γ.killSet Alpha).extend Ω.hidden []) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω' true ∧
      Env.AnonDroppable D Δ ((Γ.endLifetimes Alpha).extend Ω'.hidden []) Ω' ∧
      Env.ClosedCycles Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Env.HiddenWf (Γ.endLifetimes Alpha) Ω' ∧
      Env.OuterFramesFrozen (Γ.endLifetimes Alpha) Ω' ∧
      Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω' ∧
      Env.FrozenKillSteps D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden ∧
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
      (by rw [hctxB]; exact hinv.phaseOuterFacts_batch hgroup)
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
  have hcheckedSteps : ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
      (Ω.endHardShrBorrows ((Γ.killSet Alpha).extend Ω.hidden [])) Ω_f := by
    have hsimpleC := hsimpleSteps.checked hreorgInvHard hhardNoShr
    have hsimpleC₂ := hsimpleSteps₂.checked hreorgInvCyc hnoShrCyc
    rw [hctxH] at hsimpleC
    rw [hctxC, hhidE, hctxH] at hsimpleC₂
    have hdissolveC := hdissolve
    rw [hhidE, hctxH] at hdissolveC
    exact hhardSteps.trans (hsimpleC.trans (hdissolveC.trans hsimpleC₂))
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
  exact ⟨Ω',
    Reorg.single (.endLifetimes hgroup
      (hreorgInv.endableDying (hinv.phaseOuterFacts_entry hgroup)) rfl hendingSteps hnoneFin
      hclosedFin hendLift),
    hinv', hdrop', hclosed', hendLift.borrowDepAcyclic hreorgInvFin.borrowDepAcyclic, hhw',
    (Env.OuterFramesFrozen.reorgEnd_exit hgroup
        (by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen)
        (by simpa only [Env.consAnonList_nil] using hinv.closedCycles)
        hendingSteps).endLifetimes hreorgInvFin.group hnoneFin hendLift,
    hreorgInvFin.pinnedLinks_endLifetimes hendLift,
    Env.FrozenKillSteps.reorgEnd_exit hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hcheckedSteps
      hreorgInvFin hendLift, hto⟩

/-- The lifetime-ending phase (`reorganization_endLifetimes_phase`) closed by the drop of the
    hidden shared loans at `∅`, from the relaxed endability of the fresh-lifetime end of
    Eval-CallPtr-Body-Return. It appends no pin of policy P
    (`RetargetedBindings.pinFacts_selfref`, CE-A2-MB); the regular entry
    `reorganization_endLifetimes_sim` does. -/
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
  obtain ⟨Ω', hreorg, hwf', hdrop', hclosed', hacyc', hhw', hfrozen', -, -, hto⟩ :=
    reorganization_endLifetimes_phase hinv hgroup hendable hend
  obtain ⟨Ω'', hdropStep, hsim'', hto''⟩ :=
    Env.dropDeadHidden_sim hinv.core.wellFormedAndLive.declsWf hwf' hdrop' hclosed' hacyc' hhw'
      hfrozen'
  exact ⟨Ω'', hreorg.trans hdropStep, hsim'', by rw [hto'', hto]⟩

/-- The regular entry: BC's own `Reorg-EndLifetimes` premise makes every named
    binding endable. After the phase and its closing drop, policy P pins every visible dead
    mutable borrow of the current frame with a hidden initial lifetime (CE-A2-MB,
    `reports/bc3-cea2mb.md`), with the premise of BC's `endable(kill(Γ, Α), Ω)` carried through
    End (`BC.Endable.endLifetimes`). -/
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
      Ω'.toBC = Ω'_r := by
  have hwf := hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  obtain ⟨Ω', hreorg, hwf', hdrop', hclosed', hacyc', hhw', hfrozen', hpl', hfks', hto⟩ :=
    reorganization_endLifetimes_phase hinv hgroup
      (hinv.toReorgInvariant hgroup hall hend).endable hend
  obtain ⟨Ω'', hdropStep, hpend, hto''⟩ :=
    Env.dropDeadHidden_simPending hD hwf' hdrop' hclosed' hacyc' hhw' hfrozen' hpl' hfks'
  have hwfBC : ∀ p ∈ Ω.toBC.bindings, p.2.WellFormed D Δ.toBC := by
    intro p hp
    obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
    have hv := ((hwf.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)).weak hD).toBCWF
    cases b with
    | anon => simp at he
    | named x =>
        simp only [Option.some.injEq] at he
        exact he ▸ hv
  have hallEnd : BC.Endable D Δ.toBC (Γ.endLifetimes Alpha) Ω''.toBC := by
    rw [hto'', hto]
    exact BC.Endable.endLifetimes hD hall hwfBC hend
  obtain ⟨Ω₁, hpins, hsim, hto₁⟩ := end_pins_aux _ Ω'' rfl hpend hallEnd
  exact ⟨Ω₁, (hreorg.trans hdropStep).trans hpins, hsim, by rw [hto₁, hto'', hto]⟩

end BorrowCheck.LLBCA

end
