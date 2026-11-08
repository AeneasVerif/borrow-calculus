module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealExitCarry
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem dropDeadHidden_outFrames (Ω : Env) :
    Ω.dropDeadHidden.outFrames = Ω.outFrames.dropDeadHidden := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

theorem dropDeadHidden_outer_frozen {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterFramesFrozen Γ Ω) : Env.OuterFramesFrozen Γ Ω.dropDeadHidden :=
  h.dropDeadHidden

theorem cleanup_caller_provenance {Ω Ω' : Env}
    (h : Ω'.outFrames = Ω.outFrames.dropDeadHidden) :
    Ω'.outFrames.toBC = Ω.outFrames.toBC ∧
      ∀ Γ₀, Env.OuterFramesFrozen Γ₀ Ω.outFrames →
        Env.OuterFramesFrozen Γ₀ Ω'.outFrames := by
  rw [h]
  exact ⟨Env.toBC_dropDeadHidden _, fun _ hf => dropDeadHidden_outer_frozen hf⟩

theorem iterate_outFrames_dropDeadHidden (k : Nat) (Ω : Env) :
    Env.outFrames^[k] Ω.dropDeadHidden = (Env.outFrames^[k] Ω).dropDeadHidden := by
  induction k generalizing Ω with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, dropDeadHidden_outFrames, ih]

/-- **The carry across the closing drop of the dead hidden loans.** -/
theorem Env.KillCarry.dropDeadHidden {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ξ : BC.LftCtx} (Ω : Env) : Env.KillCarry D Δ L Ξ Ω Ξ Ω.dropDeadHidden := by
  refine ⟨fun k F _ hk => ?_, fun k F _ hk => ?_⟩ <;>
    rw [Env.hidden_dropDeadHidden, iterate_outFrames_dropDeadHidden]
  · exact Env.KillStepsOutside.dropDeadHidden hk
  · exact hk.dropDeadHidden

theorem Env.EndRel.iterate_outFrames {D : BC.DeclCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndRel D Ξ Ω Ω') (k : Nat) :
    Env.EndRel D Ξ (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω') := by
  induction k generalizing Ω Ω' with
  | zero => exact h
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      exact ih h.outFrames

/-- **The carry across the metadata End of Reorg-EndLifetimes**, in the context of the run: the
    lifetimes it ends are dead there, and the contents it rewrites store no lifetime it ends. -/
theorem Env.KillCarry.endLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} {allowDead : Bool} (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Ξ.extend Ω.hidden []) ∅ allowDead)
    (hnone : Ω.noLifetimeFor Ξ) (hend : Env.EndLifetimes D Ξ Ω Ω') :
    Env.KillCarry D Δ L Ξ Ω Ξ Ω' := by
  refine ⟨fun k F _ hk => ?_, fun k F _ hk => ?_⟩ <;> rw [hend.hidden_eq]
  swap
  · exact hk.endRel hD (Env.EndRel.iterate_outFrames hend.endRel k)
      (fun p hp => hwf p (Env.mem_bindings_of_mem_iterate_outFrames _ hp))
      (fun p hp => Value.noLifetimeFor.hctx_iff.mp
        (hnone p (Env.mem_bindings_of_mem_iterate_outFrames _ hp)))
      (BC.Ctx.Le.thaw_extend Ξ Ω.hidden) (BC.Ctx.Le.extend_thaw Ξ Ω.hidden)
  refine Env.KillStepsOutside.endRel hD hk (Env.EndRel.iterate_outFrames hend.endRel k)
    (fun _ hd => lftDead_of_end (fun _ h => h) hd) ?_
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr
  obtain ⟨π', hr'⟩ := EnvRead.of_iterate_outFrames k hr
  have hn := Env.noLifetimeFor_read hnone hr'
  simp only [Value.noLifetimeFor] at hn
  have hv := Env.wellFormed_read_at hwf hr'
  exact ⟨hn.2.2, (hv.2.2.2.1.weak hD).toBCWF, hv.2.2.2.2⟩

/-- Actual lifetime-ending realization with caller-image preservation. The BC view and the
initial lifetimes of every named caller binding are kept by the runtime cleanup, by the metadata
ending (chosen to keep them, `select_metadata_named_outer`) and by the functional dead-hidden
cleanup. -/
theorem reorganization_endLifetimes_caller_framed_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha)
      (Env.wfCtx (Γ.killSet Alpha) Ω) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      ∀ L, L ⊆ Γ.frozen → Env.KillCarry D Δ L Γ Ω (Γ.endLifetimes Alpha) Ω' := by
  have hi := hinv.toReorgInvariantOf hgroup hendable hend
  have hclosed : Ω.ClosedCycles := hinv.closedCycles
  have houter : Env.OuterFramesFrozen Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerFrozenStored
  obtain ⟨Ω_f, hsteps, hchecked, hif, hnone, hclosedf, hvf, hframe, hkf⟩ :=
    cleanup_run_caller_framed hf hi hinv houter hclosed hvars
  have hFf : Env.OuterFramesFrozen Γ Ω_f :=
    Env.OuterFramesFrozen.reorgEnd_exit hgroup houter hclosed hsteps
  obtain ⟨Ω_m, hmetadata₀, hwm, hdm, hcm, -, htom⟩ := hif.finish hnone hclosedf
  have hD : D.WellFormed := hif.wellFormed.declsWf
  have hmemOut : ∀ {b}, b ∈ Ω_f.outFrames.bindings → b ∈ Ω_f.bindings := fun hb => by
    rw [Env.bindings_eq_curFrame_append]
    exact List.mem_append_right _ (by rwa [← Env.outFrames_bindings])
  obtain ⟨Ω', hmetadata', hcur, hmetaFrame⟩ := select_metadata_named_outer hD
    (Env.EndLifetimes.iff_extend.mp hmetadata₀)
    (fun b hb => (hif.wellFormed.bindingsWf b (hmemOut hb)).weak hD)
    (fun b hb => Value.noLifetimeFor.hctx_iff.mp (hnone b (hmemOut hb)))
    (fun x v hm a ha => (BC.LftCtx.extend_nil_live _ _ a).2
      (Or.inl (hgroup.frozen_live (hFf x v hm (Finset.mem_union_left _ ha)))))
  have hmetadata : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω' :=
    Env.EndLifetimes.iff_extend.mpr hmetadata'
  have hto' : Ω'.toBC = Ω_r := by
    simpa only [Env.toBC, hcur] using htom
  obtain ⟨hw', hd', hc', hhw'⟩ := hif.finish_chosen hnone hclosedf hmetadata
  have hv' := envEnding_preserves_var_frozen
    (fun _ ha => hgroup.frozen_live (hf ha)) hmetadata hvf
  have hf' := hFf.endLifetimes hif.group hnone hmetadata
  have hdeadΞ : ∀ α, ¬ BC.LftLive ((Γ.killSet Alpha).extend Ω.hidden []) α →
      BC.LftDead ((Γ.killSet Alpha).extend Ω.hidden []) (some α) :=
    fun _ hα => BC.LftDead.mem hα
  obtain ⟨hdrop, hpend, hbc, hvout⟩ :=
    dropDeadHidden_framed hw' hd' hc'
      (hmetadata.borrowDepAcyclic hif.borrowDepAcyclic) hhw' hf'
      (hif.pinnedLinks_endLifetimes hmetadata)
      (Env.FrozenKillSteps.reorgEnd_exit hinv (Env.endHardShrBorrows_shr hdeadΞ Ω) hchecked hif
        hmetadata) hv'
      ((hinv.outerRevealed_endLifetimes hgroup).2 Ω_f Ω' _ hchecked hif hnone hclosedf hmetadata)
      (hif.anchorsContained_finish hmetadata)
  obtain ⟨Ω₁, hpins, hsim, hto₁, hout₁, hhid₁, hv₁⟩ :=
    end_pins_framed hpend
      (hendable.endPinPremises hinv hgroup hend hchecked hif hmetadata) hvout
  have hrun : Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' :=
    Reorg.single (.endLifetimes hgroup (hi.endableDying (hinv.phaseOuterFacts_entry hgroup)) rfl
      hsteps hnone hclosedf hmetadata)
  refine ⟨Ω₁, (hrun.trans hdrop).trans hpins, hsim, hto₁.trans (hbc.trans hto'), hv₁,
    (hframe.trans hmetaFrame).trans ?_, fun L _ => ?_⟩
  · rw [hout₁, dropDeadHidden_outFrames Ω']
    exact FrameTransport.dropDeadHidden Ω'.outFrames
  · have hwff : ∀ p ∈ Ω_f.bindings,
        p.2.WellFormed D Δ ((Γ.killSet Alpha).extend Ω_f.hidden []) ∅ true :=
      hif.wellFormed.bindingsWf
    have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenWf.not_live
    have hctx : Env.KillCarry D Δ L Γ Ω (Γ.killSet Alpha) Ω :=
      Env.KillCarry.of_ctxLe (BC.Ctx.Le.killSet_self Γ Alpha) hX
        fun x hx hl => by
          cases (BC.Ctx.Le.killSet_self Γ Alpha).2 x (hX x hx) with
          | mem hn => exact hn hl
    exact ((hctx.trans (hkf L)).trans
      (Env.KillCarry.endLifetimes hD hwff hnone hmetadata)).trans
      ((Env.KillCarry.dropDeadHidden Ω').trans
        (Env.KillCarry.of_outFrames_eq hout₁ fun a ha => by rwa [hhid₁] at ha))

end BorrowCheck.LLBCA.Call
