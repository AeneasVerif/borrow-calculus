module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsEndpoint
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.EndingFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Initialize
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.DissolveStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndableDying
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ClosedCyclesSimple
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKillCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Wrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.EvidenceAt
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterProt
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLive
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.KillStepsOuter
public import BorrowCheck.BC.Proofs.EndableEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterRevealedExit

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `outer_revealed_covered` lowered to `kill(Γ, Α)`: `Α` kills no frozen lifetime
    (`no_outlive_frozen`), and the covers lower to the killed context. -/
theorem Env.OuterRevealedCovered.killSet {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (h : Env.OuterRevealedCovered D Δ Γ Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) :
    Env.OuterRevealedCovered D Δ (Γ.killSet Alpha) Ω := by
  have heq := Env.hctx_killSet_filter (Ω := Ω) hX hgroup
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.killSet Alpha) Ω) :=
    heq ▸ BC.Ctx.Le.killSet_self _ _
  exact h.of_outFrames (fun p hp => hp) (by rw [hgroup.killSet_frozen])
    (fun a ha => .inl ha) hle

/-- The closing End of Reorg-EndLifetimes keeps `outer_revealed_covered`: the dead lifetimes of
    the covers' BC views become `∅` (`Env.OuterRevealedCovered.endLifetimes`), and the drop of the
    hidden shared loans at `∅` removes nodes with the BC view of their content
    (`Env.OuterRevealedCovered.dropDeadHidden`). -/
theorem Env.OuterRevealedCovered.closingEnd {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω_f Ω' : Env} {Ω'_r : BC.Env}
    (h : Env.OuterRevealedCovered D Δ (Γ.killSet Alpha) Ω_f)
    (hri : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hnone : Ω_f.noLifetimeFor (Γ.killSet Alpha))
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω') :
    Env.OuterRevealedCovered D Δ (Γ.killSet Alpha) Ω'.dropDeadHidden :=
  (h.endLifetimes hri.wellFormed hnone hend).dropDeadHidden

/-- **Reorg-EndLifetimes keeps `outer_revealed_covered`** (`reports/bc3-assess-outer-bot.md` §3,
    row Reorg-EndLifetimes; `reports/bc3-r26w1-orc.md`, `reports/bc3-r27w1-orc.md`): at every
    state of the checked run after the batch of hard shared borrows, in `kill(Γ, Α)`, and at the
    exit after the closing drop of the hidden shared loans at `∅`. The entry is
    `Env.OuterRevealedCovered.killSet` with `closed_cycles` (`Env.OuterRevealedCovered.at`: no
    escaped cycle entry), the batch `ShrEnvEnd.outerRevealedCoveredAt`, the run
    `ReorgEnd.Checked.outerRevealedCoveredAt`, rule by rule (`DirectReorgEnd.outerRevealedCoveredAt`,
    with the exemption set of the phase entry and the escaped cycle entries covered, a proof-only
    strengthening, `reports/bc3-assess-orc-cyclic.md` option B), and the exit
    `Env.OuterRevealedCovered.closingEnd`. -/
theorem Env.SimInvariant.outerRevealed_endLifetimes {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) :
    (∀ (s : Env) (Ω'_r : BC.Env), ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.killSet Alpha) Ω)) s →
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r s → Env.OuterRevealedCovered D Δ (Γ.killSet Alpha) s) ∧
    (∀ (Ω_f Ω' : Env) (Ω'_r : BC.Env), ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.killSet Alpha) Ω)) Ω_f →
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f →
      Ω_f.noLifetimeFor (Γ.killSet Alpha) → Ω_f.ClosedCycles →
      Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω' →
      Env.OuterRevealedCovered D Δ (Γ.killSet Alpha) Ω'.dropDeadHidden) := by
  classical
  set Ξ := Env.hctx (Γ.killSet Alpha) Ω
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hrun : ∀ s, ReorgEnd.Checked D Δ Ξ (Ω.endHardShrBorrows Ξ) s →
      Env.OuterRevealedCovered D Δ (Γ.killSet Alpha) s := by
    intro s hs
    have h0 : Env.OuterRevealedCovered D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered
    have hF : Env.OuterFramesFrozen (Env.hctx Γ Ω) Ω :=
      (show Env.OuterFrozen Γ Ω by
        simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen).stored
    have hfl : ∀ a ∈ (Env.hctx Γ Ω).frozen, a ∈ Γ.frozen ∨ a ∈ Ω.hidden := fun a ha =>
      (Finset.mem_union.mp (show a ∈ Γ.frozen ∪ Env.frz Γ Ω from ha)).imp id
        fun h => List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω h)
    have hcc : Ω.ClosedCycles := by simpa only [Env.consAnonList_nil] using hinv.closedCycles
    have hC : Ω.OuterCycleFree := hcc.outerCycleFree
    have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
    have hle : BC.Ctx.Le (Env.hctx Γ Ω) Ξ :=
      Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
        (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
    have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
        BC.LftLe Ξ α (some α₀) := by
      intro ρ ℓ α₀ τ₀ α τ hr
      obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
      exact hle.lftLe hv.1
    obtain ⟨hb, hFb, hCb, hhb⟩ := ShrEnvEnd.outerRevealedCoveredAt hgroup
      (Env.endHardShrBorrows_shr (fun _ h => .mem h) Ω) hF hC (fun _ => Iff.rfl)
      ((h0.killSet hgroup hhw.not_live).at hcc) hsb (hfl := hfl)
    obtain ⟨hs', -, -, hhs⟩ := ReorgEnd.Checked.outerRevealedCoveredAt hgroup hs hFb hCb hhb hb
      (hfl := hfl)
    have hW : Env.hctx (Γ.killSet Alpha) s = Ξ := id (ReorgEnd.hctx_eq
      ((Env.endHardShrBorrows_reorg (D := D) (Δ := Δ) (fun _ h => .mem h) Ω).trans hs.toReorgEnd))
    exact hs'.covered hhs (by simp only [hW]; exact BC.Ctx.Le.refl _)
  exact ⟨fun s _ hs _ => hrun s hs, fun Ω_f Ω' _ hs hri hnone _ hend =>
    (hrun Ω_f hs).closingEnd hri hnone hend⟩

/-- A node other than a mutable borrow whose hard head is not live has a hard initial lifetime
    that is not live. -/
theorem Value.exists_hardInitLfts_of_not_hardHeadLive {Γh : BC.LftCtx} {u : Value}
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (h : ¬ u.HardHeadLive Γh) : ∃ a ∈ u.hardInitLfts, ¬ BC.LftLive Γh a := by
  cases u with
  | mutLoan _ _ α₀ => exact ⟨α₀, by simp [Value.hardInitLfts], h⟩
  | resLoan res _ α₀ _ _ _ _ β₀ =>
      simp only [Value.HardHeadLive, not_and_or] at h
      cases res with
      | true =>
          rcases h with h | h
          · exact ⟨α₀, by simp [Value.hardInitLfts], fun hl => h fun _ => hl⟩
          · exact ⟨β₀, by simp [Value.hardInitLfts], h⟩
      | false =>
          rcases h with h | h
          · exact absurd (fun hf => absurd hf Bool.false_ne_true) h
          · exact ⟨β₀, by simp [Value.hardInitLfts], h⟩
  | resBorrow _ _ α₀ _ _ _ β₀ =>
      simp only [Value.HardHeadLive, not_and_or] at h
      rcases h with h | h
      · exact ⟨α₀, by simp [Value.hardInitLfts], h⟩
      · exact ⟨β₀, by simp [Value.hardInitLfts], h⟩
  | cyclicResLoan _ _ _ β₀ => exact ⟨β₀, by simp [Value.hardInitLfts], h⟩
  | cyclicResBorrow _ _ β₀ => exact ⟨β₀, by simp [Value.hardInitLfts], h⟩
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w => exact absurd rfl (hmb ℓ α₀ α τ_p_0 τ_p w)
  | lit | var | tuple | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResLoan | activatedResBorrow | box | adt | bot | fnPtr | ifThenElse =>
      exact absurd trivial h

/-- Case N (`reports/bc3-callerloan-reveal.md` §5, `reports/bc3-r22w1-caseN.md`):
    `Env.OuterContentCovered` at the entry `Ω` of the lifetime-ending phase and at every state of
    its checked run after the batch of hard shared borrows, from `outer_revealed_covered`
    (`Env.SimInvariant.outerRevealed_endLifetimes`): a hard head not live in
    `Ξh = kill(Γ, Α) ∪ {hidden(s), ∅}` has a hard initial lifetime neither frozen nor hidden. -/
theorem Env.SimInvariant.outerContentCovered {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) {s : Env}
    (hs : s = Ω ∨ ∃ Ω'_r : BC.Env, ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.killSet Alpha) Ω)) s ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r s) :
    Env.OuterContentCovered D Δ (Env.hctx (Γ.killSet Alpha) s) s := by
  have horc : Env.OuterRevealedCovered D Δ (Γ.killSet Alpha) s := by
    rcases hs with rfl | ⟨Ω'_r, hs, hri⟩
    · have h : Env.OuterRevealedCovered D Δ Γ s := by
        simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered
      have hhw : Env.HiddenWf Γ s := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
      exact h.killSet hgroup hhw.not_live
    · exact (hinv.outerRevealed_endLifetimes hgroup).1 s Ω'_r hs hri
  intro pos x root Q₀ e R y c u hpos hget hvis hy hct hyc hu hfree hmb hhard
  obtain ⟨a, ha, hna⟩ := Value.exists_hardInitLfts_of_not_hardHeadLive hmb hhard
  exact horc x root Q₀ e R y c u (Env.mem_outFrames_of_ge hpos hget) hvis hy hct hyc hu hfree hmb
    ⟨a, ha, fun hf => hna ((Env.hctx_live_mem_iff _ _ a).2 (.inl ((Γ.killSet Alpha).frozenLive hf))),
      fun hh => hna ((Env.hctx_live_mem_iff _ _ a).2 (.inr hh))⟩

/-- The outer-frame facts at the entry of the lifetime-ending phase: `frozen_kill_steps` lowered
    to `kill(Γ, Α)` (`Env.OuterKillSteps.killSet`, its outer part), `outer_frozen`, the absence of outer
    cycle entries (`closed_cycles`), and `Env.OuterContentCovered`. -/
theorem Env.SimInvariant.phaseOuterFacts_entry {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) : Env.PhaseOuterFacts D Δ Γ Alpha Ω := by
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hfks : Env.FrozenKillStepsV1 D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.frozenKillSteps.1
  exact ⟨hfks.outer.killSet hgroup hhw.not_live,
    by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen,
    Env.ClosedCycles.outerCycleFree (by simpa only [Env.consAnonList_nil] using hinv.closedCycles),
    hinv.outerContentCovered hgroup (.inl rfl)⟩

/-- The outer-frame facts along the runtime phase, after the batch of hard shared borrows:
    `frozen_kill_steps` by `ReorgEnd.frozenKillSteps`, `outer_frozen` and the absence of outer
    cycle entries by `Env.OuterFrozen.reorgEnd_exit_cycleFree`. -/
theorem Env.SimInvariant.phaseOuterFacts_batch {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) :
    ∀ s, ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.killSet Alpha) Ω)) s →
      Env.ReorgInvariant D Δ Γ Alpha Ω'_r s → Env.PhaseOuterFacts D Δ Γ Alpha s := by
  intro s hs hri
  have hdeadΞ : ∀ α, ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α →
      BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α) :=
    fun _ hα => BC.LftDead.mem hα
  obtain ⟨hof, hcf⟩ := Env.OuterFrozen.reorgEnd_exit_cycleFree hgroup
    (by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen)
    (by simpa only [Env.consAnonList_nil] using hinv.closedCycles)
    ((Env.endHardShrBorrows_reorg hdeadΞ Ω).trans hs.toReorgEnd)
  exact ⟨(ReorgEnd.frozenKillSteps hinv hgroup (Env.endHardShrBorrows_shr hdeadΞ Ω) hs hri
      Env.SourceAt.empty (ReorgEnd.tckResidual_of_trace hinv (Env.endHardShrBorrows_shr hdeadΞ Ω)
        hs hri ∅)).outer,
    hof, hcf, hinv.outerContentCovered hgroup (.inr ⟨Ω'_r, hs, hri⟩)⟩

/-- `var_frozen` across the metadata ending that closes the End phase: a frozen payload's
    lifetimes are live in `kill(Γ, Α)` (`NoOutliveFrozen`), so the ending keeps it frozen. -/
theorem Env.ReorgInvariant.varFrozen_endLifetimes {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω') :
    Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω' :=
  (show Env.VarPayloadsFrozen Γ Ω' from Call.envEnding_preserves_var_frozen
    (fun _ ha => hgroup.frozen_live ha) hend hinv.varFrozen).mono
    hgroup.killSet_frozen.symm.subset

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
(`Env.dropDeadHidden_simPending`) and policy P's pins (`end_pins_exit`) are left to the callers. -/
theorem reorganization_endLifetimes_phase {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha)
      (Env.hctx (Γ.killSet Alpha) Ω) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω' true ∧
      Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω') Ω' ∧
      Env.ClosedCycles Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Env.HiddenWf (Γ.endLifetimes Alpha) Ω' ∧
      Env.OuterFrozen (Γ.endLifetimes Alpha) Ω' ∧ Env.OuterPinned (Γ.endLifetimes Alpha) Ω' ∧
      Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω' ∧
      Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden ∧
      (Env.OuterViewMovingKept D Δ (Γ.killSet Alpha) (Env.hctx (Γ.killSet Alpha) Ω) Ω.hidden →
        Env.OuterCurKillSteps D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden) ∧
      Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden ∧
      Ω'.toBC = Ω'_r ∧
      ∃ Ω_f, ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω)
          (Ω.endHardShrBorrows (Env.hctx (Γ.killSet Alpha) Ω)) Ω_f ∧
        Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f ∧ Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω' := by
  set Ξ := Env.hctx (Γ.killSet Alpha) Ω with hΞ
  have hreorgInv :=
    hinv.toReorgInvariantOf hgroup hendable hend
  have hD := hreorgInv.wellFormed.declsWf
  have hdead : ∀ α, ¬ BC.LftLive (Γ.killSet Alpha) α →
      BC.LftDead (Γ.killSet Alpha) (some α) :=
    fun _ hα => BC.LftDead.mem hα
  have hdeadΞ : ∀ α, ¬ BC.LftLive Ξ α → BC.LftDead Ξ (some α) :=
    fun _ hα => BC.LftDead.mem hα
  /- **Phase 1** — end the hard shared borrows in one batch, deciding deadness in
     `Ξ = Env.hctx (kill(Γ, Α)) Ω`. -/
  have hendBatch :=
    BC.Env.EndLifetimes.endHardShrBorrows_left hdead hreorgInv.allValid hreorgInv.wellFormed
      hend
  have hreorgInvBatch := hreorgInv.endHardShrTarget hendBatch
  have hbatchSteps : ReorgEnd D Δ Ξ Ω (Ω.endHardShrBorrows Ξ) :=
    Env.endHardShrBorrows_reorg hdeadΞ Ω
  have hbatchNoShr : (Ω.endHardShrBorrows Ξ).NoHardShrBorrow Ξ :=
    Env.endHardShrBorrows_noHardShr
  have hctxB : Env.hctx (Γ.killSet Alpha) (Ω.endHardShrBorrows Ξ) = Ξ :=
    id (ReorgEnd.hctx_eq hbatchSteps)
  have hpayloadBatch : ∀ {π name payload},
      EnvRead (Ω.endHardShrBorrows Ξ) π (.var name payload) → payload.ClosedCycles :=
    Call.endHardShrBorrows_payload_property hreorgInv.varFrozen_hctx
      (fun hr => hr.var_payload_closed hreorgInv.wellFormed hinv.closedCycles)
  /- **Phase 2** — the hard obligations. -/
  obtain ⟨Ω_h, hhardSteps, hreorgInvHard, hhardNoShr, hnoHard⟩ :=
    hreorgInvBatch.runHard_checked (by rw [hctxB]; exact hbatchNoShr)
      (by rw [hctxB]; exact hinv.phaseOuterFacts_batch hgroup)
  have hctxH : Env.hctx (Γ.killSet Alpha) Ω_h = Ξ :=
    (id (ReorgEnd.hctx_eq hhardSteps.toReorgEnd)).trans hctxB
  rw [hctxB] at hhardSteps hnoHard
  have hpayloadHard : ∀ {π name payload}, EnvRead Ω_h π (.var name payload) →
      payload.ClosedCycles :=
    (hhardSteps.var_payload_property
      (hreorgInvBatch.varFrozen.mono
        (hreorgInv.group.killSet_frozen.symm.subset.trans (Env.frozen_subset_hctx _ Ω)))
      hpayloadBatch hpayloadBatch
      Value.ClosedCycles.hiddenShrLoanEnd (fun _ _ hc => hc)).1
  /- **Phase 3** — the simple ends. -/
  have hfutureOf : ∀ {Ω₁ : Env} {Ω₁'_r : BC.Env},
      Env.ReorgInvariant D Δ Γ Alpha Ω₁'_r Ω₁ →
      Ω₁.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω₁) →
      Ω₁.PendingFuturesValid (Env.hctx (Γ.killSet Alpha) Ω₁) := by
    intro Ω₁ Ω₁'_r hi hn
    have hX₁ := Env.HiddenWfEnd.not_live_killSet hi.hiddenWf Alpha
    have h : Ω₁.PendingFuturesValid
        (Env.hctx (Env.hctx (Γ.killSet Alpha) Ω₁) Ω₁) := Env.AllNoHard.pendingFuturesValid hn
      (hi.wellFormed.congr_hctx (Env.hctx_idem _ _).symm
        (TyVarCtx.WellFormed.hctx_of_declsWf hD hX₁ hi.wellFormed.tyVarsWf))
    rwa [Env.hctx_idem] at h
  rw [← hctxH] at hnoHard
  obtain ⟨Ω_e, hsimpleSteps, -, hnoHardEnd, -⟩ :=
    Env.simpleEndRun hreorgInvHard.allValid hnoHard (hfutureOf hreorgInvHard hnoHard)
  obtain ⟨hreorgInvEnd, hsimpleNoShr⟩ :=
    hsimpleSteps.preserve hreorgInvHard hhardNoShr
  have hpayloadEnd : ∀ {π name payload}, EnvRead Ω_e π (.var name payload) →
      payload.ClosedCycles :=
    ((hsimpleSteps.checked hreorgInvHard hhardNoShr).var_payload_property
      hreorgInvHard.varFrozen_hctx hpayloadHard
      hpayloadHard Value.ClosedCycles.hiddenShrLoanEnd (fun _ _ hc => hc)).1
  have hctxE : Env.hctx (Γ.killSet Alpha) Ω_e = Env.hctx (Γ.killSet Alpha) Ω_h :=
    id (ReorgEnd.hctx_eq (hsimpleSteps.toReorgEnd (D := D) (Δ := Δ)))
  /- **Phase 3a** — dissolve every broken cycle. -/
  obtain ⟨Ω_c, hdissolve, hreorgInvCyc, hnoShrCyc, hnoHardCyc, hclosedCyc⟩ :=
    Env.dissolveRun_checked hreorgInvEnd hsimpleNoShr (by rw [hctxE]; exact hnoHardEnd)
      hpayloadEnd
  have hctxC : Env.hctx (Γ.killSet Alpha) Ω_c = Env.hctx (Γ.killSet Alpha) Ω_e :=
    id (ReorgEnd.hctx_eq hdissolve.toReorgEnd)
  replace hnoHardCyc : Env.AllNoHard (Env.hctx (Γ.killSet Alpha) Ω_c) Ω_c := by
    rw [hctxC]; exact hnoHardCyc
  /- **Phase 3b** — one more simple-end run. -/
  obtain ⟨Ω_f, hsimpleSteps₂, -, -, hnoneFin⟩ :=
    Env.simpleEndRun hreorgInvCyc.allValid hnoHardCyc (hfutureOf hreorgInvCyc hnoHardCyc)
  obtain ⟨hreorgInvFin, _⟩ :=
    hsimpleSteps₂.preserve hreorgInvCyc hnoShrCyc
  have hctxF : Env.hctx (Γ.killSet Alpha) Ω_f = Env.hctx (Γ.killSet Alpha) Ω_c :=
    id (ReorgEnd.hctx_eq (hsimpleSteps₂.toReorgEnd (D := D) (Δ := Δ)))
  rw [← hctxF] at hnoneFin
  replace hnoneFin : Ω_f.noLifetimeFor (Γ.killSet Alpha) := fun p hp =>
    Value.noLifetimeFor.hctx_iff_hctx.mpr (Env.pendingCount_eq_zero_bindings.mp hnoneFin p hp)
  have hclosedFin : Ω_f.ClosedCycles :=
    SimpleReorgEnd.closedCycles hclosedCyc hsimpleSteps₂
  have hctxE' : Env.hctx (Γ.killSet Alpha) Ω_e = Ξ := hctxE.trans hctxH
  have hctxC' : Env.hctx (Γ.killSet Alpha) Ω_c = Ξ := hctxC.trans hctxE'
  have hsimpleE : ReorgEnd D Δ Ξ Ω_h Ω_e := by
    have h := hsimpleSteps.toReorgEnd (D := D) (Δ := Δ)
    rwa [hctxH] at h
  have hdissolveE : ReorgEnd D Δ Ξ Ω_e Ω_c := by
    have h := hdissolve.toReorgEnd
    rwa [hctxE'] at h
  have hsimpleE₂ : ReorgEnd D Δ Ξ Ω_c Ω_f := by
    have h := hsimpleSteps₂.toReorgEnd (D := D) (Δ := Δ)
    rwa [hctxC'] at h
  have hcheckedSteps : ReorgEnd.Checked D Δ Ξ (Ω.endHardShrBorrows Ξ) Ω_f := by
    have hsimpleC := hsimpleSteps.checked hreorgInvHard hhardNoShr
    have hsimpleC₂ := hsimpleSteps₂.checked hreorgInvCyc hnoShrCyc
    rw [hctxH] at hsimpleC
    rw [hctxC'] at hsimpleC₂
    have hdissolveC := hdissolve
    rw [hctxE'] at hdissolveC
    exact hhardSteps.trans (hsimpleC.trans (hdissolveC.trans hsimpleC₂))
  have hendingSteps : ReorgEnd D Δ Ξ Ω Ω_f :=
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
  /- The endable source of the named roots endable at the entry (every one, at the regular
     entry), carried across the batch (`Env.SourceAt`). -/
  have hsrc : Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden))
      {pos | ∃ x v, Ω.curFrame.bindings[pos]? = some (.named x, v) ∧ v.Endable D Δ Ξ}
      (Ω.endHardShrBorrows Ξ) := by
    have h₀ : Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden))
        {pos | ∃ x v, Ω.curFrame.bindings[pos]? = some (.named x, v) ∧ v.Endable D Δ Ξ} Ω := by
      refine hreorgInv.sourceAt_of_endable ?_
      intro pos x v hS hm
      obtain ⟨x', v', hm', hend⟩ := hS
      rw [hm] at hm'
      cases hm'
      exact hend
    intro pos x v hS hm
    exact Env.SourceAt.endHardShrBorrows hreorgInv.killSet_hidden
      (fun p hp => ⟨∅, hreorgInv.wellFormed.bindingsWf p (Env.mem_bindings_of_mem_curFrame hp)⟩)
      hdeadΞ h₀ hS hm
  exact ⟨Ω',
    Reorg.single (.endLifetimes hgroup
      (hreorgInv.endableDying (hinv.phaseOuterFacts_entry hgroup)) rfl hendingSteps hnoneFin
      hclosedFin hendLift),
    hinv', hdrop', hclosed', hendLift.borrowDepAcyclic hreorgInvFin.borrowDepAcyclic, hhw',
    (hinv.outerFrozenPinned_exit hgroup hendingSteps hnoneFin hendLift).1,
    (hinv.outerFrozenPinned_exit hgroup hendingSteps hnoneFin hendLift).2,
    hreorgInvFin.pinnedLinks_endLifetimes hendLift,
    Env.FrozenKillStepsPreWrap.reorgEnd_exit hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hcheckedSteps
      hreorgInvFin hendLift hsrc,
    fun hmove => Env.OuterCurKillSteps.reorgEnd_exit hinv (Env.endHardShrBorrows_shr hdeadΞ Ω)
      hcheckedSteps hreorgInvFin hendLift hmove,
    (hinv.outerRevealed_endLifetimes hgroup).2 Ω_f Ω' _ hcheckedSteps hreorgInvFin hnoneFin
      hclosedFin hendLift,
    hto, Ω_f, hcheckedSteps, hreorgInvFin, hendLift⟩

/-- TODO(selfref): V9 residual (`reports/bc3-cea2mb.md` §3.2 V9, §4; design v17.1 §3.4, lemma 23;
    `reports/bc3-audit-r1.md` §2). The premise of policy P's pin at one visible dead mutable
    borrow of the current frame with a hidden, unprotected initial lifetime after the
    lifetime-ending phase entered with the relaxed endability `Env.EndableOrNoHard` (the
    fresh-lifetime end of Eval-CallPtr-Body-Return), when its root is the End image of an entry
    root that is not endable but `Value.NoHardPendingIn` or `Value.HardCovered` (`hhard`), under
    R1′ at the entry (`hR1'`, `Env.VisibleHiddenProt`). Endable entry roots are closed in
    `Env.EndableOrNoHard.endPinPremises`.
    * **Visible at the entry (closed).** If the entry root `v` has a mutable borrow with the same
      initial lifetime at a visible path, R1′ protects that lifetime at the entry in
      `kill(Γ, Α)`, and the protection survives the phase (`Env.VisibleHiddenProt.prot_exit`),
      against `hnp`. Without `hR1'` the statement is false: CE-A1-MB at a regular End
      (`reports/bc3-audit-r1.md` §2.3).
    * **Made visible by the phase (open).** The initial lifetime is on no visible borrow of
      the entry root. Missing: for a `HardCovered` root, the decomposition of the endable source
      (`endable_source(latest(τ_f, τ_s))`) of each dying hard head down to the nested dead
      mutable borrow that the give-back exposes (extending
      `BCValueEndableSource_pending_mutBorrow`, `Schedule.lean`, which only handles the root);
      for a `NoHardPendingIn` root, which receives no mutable-loan give-back, the rows of a cyclic
      dissolve into a visible CML (V6) and of a reserved-borrow activation (V7).
    TRUE, argued: an open obligation, not a counterexample (`reports/bc3-assess-v9.md` §2–§3;
    `reports/bc3-audit-r1.md` §2.4: "case 3 … UNKNOWN, argued TRUE"; the audit's counterexample
    is a case-2 instance, which `hR1'` excludes). -/
theorem Env.EndableOrNoHard.endPinPremise_hard {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha)
      (Env.hctx (Γ.killSet Alpha) Ω) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.killSet Alpha) Ω)) Ω_f)
    (hri : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hmeta : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω')
    (hw : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω' true)
    (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω') (hto : Ω'.toBC = Ω'_r)
    {x : String} {root v : Value} {pos : Nat}
    (hget : Ω'.dropDeadHidden.curFrame.bindings[pos]? = some (.named x, root))
    (hv : (.named x, v) ∈ Ω.curFrame.bindings)
    (hvEnd : BC.Value.EndLifetimes D (Γ.killSet Alpha) v.toBC root.toBC)
    (hhard : v.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω) ∨
      v.HardCovered D Δ (Env.hctx (Γ.killSet Alpha) Ω))
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (hrr : Read root P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c)) (hva : root.VisibleAlong P)
    (hα₀ : α₀ ∈ Ω'.dropDeadHidden.hidden)
    (hnp : α₀ ∉ Env.prot (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
    (hR1' : Env.VisibleHiddenProt (Γ.killSet Alpha) Ω) :
    BC.Subtype D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden) ∅ v_c.toBC τ_p := by
  by_cases hentry : ∃ (P₀ : PathElems) (ℓ₀ : LoanId) (α : Option Lifetime) (σ_0 σ : BC.Value)
      (w₀ : Value), v.VisibleAlong P₀ ∧ Read v P₀ (.mutBorrow ℓ₀ α₀ α σ_0 σ w₀)
  · obtain ⟨P₀, ℓ₀, α, σ_0, σ, w₀, hva₀, hr₀⟩ := hentry
    have hdeadΞ : ∀ α, ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α →
        BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α) :=
      fun _ hα => BC.LftDead.mem hα
    exact absurd (hR1'.prot_exit (Env.endHardShrBorrows_shr hdeadΞ Ω) hsteps hmeta hv hva₀ hr₀
      hα₀) hnp
  · sorry

/-- **V9**: the premises of policy P's pins (P-NP, design v17.1 §3.4) after the lifetime-ending
    phase entered with the relaxed endability `Env.EndableOrNoHard` (the fresh-lifetime end of
    Eval-CallPtr-Body-Return), where BC's `endable(kill(Γ, Α), Ω)` over the whole frame is not
    available. Only borrows with an unprotected initial lifetime need a premise
    (`Env.EndPinPremises`). For a root that is the End image of an endable entry root, BC's
    `endable` of the entry root survives the End (`BC.Value.Endable.endLifetimes`), and its dead
    clause is the premise (`Env.endPinPremise_of_root`); the other roots are
    `Env.EndableOrNoHard.endPinPremise_hard`, under R1′ (`hR1'`, needed only when some root is
    not endable). -/
theorem Env.EndableOrNoHard.endPinPremises {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha)
      (Env.hctx (Γ.killSet Alpha) Ω) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.killSet Alpha) Ω)) Ω_f)
    (hri : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hmeta : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω')
    (hw : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω' true)
    (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω') (hto : Ω'.toBC = Ω'_r)
    (hR1' : Env.VisibleHiddenProtIfHard D Δ (Γ.killSet Alpha) Ω) :
    Env.EndPinPremises D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
  intro π ℓ α₀ τ_p_0 τ_p v_c hr hvis hcur hα₀ hnp
  have hD : D.WellFormed := hw.declsWf
  obtain ⟨x, root, hget, hva⟩ := hvis
  have hl : Ω'.dropDeadHidden.lookup π.pos = some root := by
    unfold Env.lookup
    rw [hget]
    rfl
  have hrr : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  have hlt : π.pos < Ω'.dropDeadHidden.curFrame.bindings.length := by
    unfold Env.OutsideCurFrame at hcur
    omega
  have hcurget : Ω'.dropDeadHidden.curFrame.bindings[π.pos]? = some (.named x, root) := by
    rw [Ω'.dropDeadHidden.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget
    exact hget
  have hmemdd : (BC.Binder.named x, root) ∈ Ω'.dropDeadHidden.bindings := List.mem_of_getElem? hget
  have hdisj := hhw.dropDeadHidden.2.2.1 x root hmemdd
  have hmem' := hmemdd
  rw [Env.bindings_dropDeadHidden] at hmem'
  obtain ⟨⟨b₀, v₀⟩, hm₀, he₀⟩ := List.mem_map.mp hmem'
  simp only [Prod.mk.injEq] at he₀
  obtain ⟨-, rfl⟩ := he₀
  have hwfr : v₀.dropDeadHidden.WellFormed D Δ
      (Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden) ∅ false := by
    rw [Env.hctx_dropDeadHidden]
    exact Value.WellFormed.dropDeadHidden hD v₀ (hw.allLive _ hm₀) (hw.bindingsWf _ hm₀)
  have hmemBC : (x, v₀.dropDeadHidden.toBC) ∈ Ω'_r.bindings := by
    rw [← hto, ← Env.toBC_dropDeadHidden]
    simp only [Env.toBC, bindingsToBC]
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
  obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hmemBC
  obtain ⟨hlen, hpt⟩ := List.forall₂_iff_get.mp hend
  have hi₀ : i < Ω.toBC.bindings.length := hlen ▸ hi
  obtain ⟨hxy, hE⟩ := hpt i hi₀ hi
  simp only [List.get_eq_getElem, hgi] at hxy hE
  have hmemE : Ω.toBC.bindings[i] ∈ Ω.toBC.bindings := List.getElem_mem hi₀
  generalize Ω.toBC.bindings[i] = q at hxy hE hmemE
  simp only [Env.toBC, bindingsToBC] at hmemE
  obtain ⟨⟨b, v⟩, hmv, hev⟩ := List.mem_filterMap.mp hmemE
  cases b with
  | anon => simp at hev
  | named y =>
      simp only [Option.some.injEq] at hev
      subst hev
      obtain rfl : y = x := hxy
      by_cases hendv : v.Endable D Δ (Γ.killSet Alpha)
      · have hwv := hinv.core.wellFormedAndLive.bindingsWf (.named y, v)
          (Env.mem_bindings_of_mem_curFrame hmv)
        have hτe := hendv.toBC hwv
        have hendr := BC.Value.Endable.endLifetimes hD hE hτe ((hwv.weak hD).toBCWF)
        exact Env.endPinPremise_of_root hD hwfr hdisj hendr hrr hva
      · exact Env.EndableOrNoHard.endPinPremise_hard hinv hgroup hendable hend hsteps hri hmeta
          hw hhw hto hcurget hmv hE ((hendable hmv).resolve_left hendv) hrr hva hα₀ hnp
          (hR1' ⟨y, v, hmv, hendv⟩)

/-- The lifetime-ending phase (`reorganization_endLifetimes_phase`) closed by the drop of the
    hidden shared loans at `∅`, from the relaxed endability of the fresh-lifetime end of
    Eval-CallPtr-Body-Return, then policy P's pins (CE-A2-MB, `reports/bc3-cea2mb.md`), whose
    premises are `Env.EndableOrNoHard.endPinPremises` (V9), under R1′ when a root is not endable
    (`hR1'`, `Env.VisibleHiddenProtIfHard`). -/
theorem reorganization_endLifetimes_sim_of {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha)
      (Env.hctx (Γ.killSet Alpha) Ω) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r)
    (hR1' : Env.VisibleHiddenProtIfHard D Δ (Γ.killSet Alpha) Ω) :
    ∃ Ω',
      Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧
      Ω'.toBC = Ω'_r := by
  obtain ⟨Ω', hreorg, hwf', hdrop', hclosed', hacyc', hhw', hfrozen', hpinned', hpl', -, -, horc',
      hto, Ω_f, hchecked, hri, hmeta⟩ :=
    reorganization_endLifetimes_phase hinv hgroup hendable hend
  have hdeadΞ : ∀ α, ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α →
      BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α) :=
    fun _ hα => BC.LftDead.mem hα
  obtain ⟨Ω_w, hwrap, hpend, htow, -, hpre, -⟩ :=
    Env.postPhaseWrap hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked hri hmeta hwf' hdrop'
      hclosed' hacyc' hhw' hfrozen' hpinned' hpl' horc' (hri.anchorsContained_finish hmeta)
      (hri.varFrozen_endLifetimes hgroup hmeta)
  obtain ⟨Ω₁, hpins, hsim, hto₁, -⟩ := end_pins_exit _ Ω_w rfl hpend
    (hpre (hendable.endPinPremises hinv hgroup hend hchecked hri hmeta hwf' hhw' hto hR1'))
  exact ⟨Ω₁, (hreorg.trans hwrap).trans hpins, hsim, by rw [hto₁, htow, hto]⟩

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
  obtain ⟨Ω', hreorg, hwf', hdrop', hclosed', hacyc', hhw', hfrozen', hpinned', hpl', -, -, horc',
      hto, Ω_f, hchecked, hri, hmeta⟩ :=
    reorganization_endLifetimes_phase hinv hgroup
      (hinv.endableOrNoHard_of_toBC hgroup hall) hend
  have hdeadΞ : ∀ α, ¬ BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α →
      BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some α) :=
    fun _ hα => BC.LftDead.mem hα
  obtain ⟨Ω'', hdropStep, hpend, hto'', -⟩ :=
    Env.postPhaseWrap hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked hri hmeta hwf' hdrop'
      hclosed' hacyc' hhw' hfrozen' hpinned' hpl' horc' (hri.anchorsContained_finish hmeta)
      (hri.varFrozen_endLifetimes hgroup hmeta)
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
  obtain ⟨Ω₁, hpins, hsim, hto₁, -⟩ := end_pins_exit _ Ω'' rfl hpend (hpend.endPinPremises hallEnd)
  exact ⟨Ω₁, (hreorg.trans hdropStep).trans hpins, hsim, by rw [hto₁, hto'', hto]⟩

end BorrowCheck.LLBCA

end
