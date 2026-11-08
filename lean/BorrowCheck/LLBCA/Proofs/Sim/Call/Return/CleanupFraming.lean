module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.NamedCleanupFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.MetadataFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndCarry

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The selected complete runtime cleanup keeps the BC view and the initial lifetimes of every
named caller binding (`FrameTransport`) and original opaque-payload provenance. The caller's
frozen views and closed roots come from the simulation invariant before beginning the real
cleanup. -/
theorem cleanup_run_caller_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hsim : Env.SimInvariant D Δ Γ [] Ω)
    (houter : Env.OuterFramesFrozen Γ Ω)
    (hclosed : Ω.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', ReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω' ∧
      ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
        (Ω.endHardShrBorrows ((Γ.killSet Alpha).extend Ω.hidden [])) Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.noLifetimeFor (Γ.killSet Alpha) ∧ Ω'.ClosedCycles ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧ FrameTransport Ω.outFrames Ω'.outFrames ∧
      ∀ L, Env.KillCarry D Δ L (Γ.killSet Alpha) Ω (Γ.killSet Alpha) Ω' := by
  have hX := Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha
  have hwfΞ : Env.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω true :=
    (Env.WellFormed.extend_hidden_iff hX).mpr hinv.wellFormed
  obtain ⟨hbatch, hibatch, hsbatch, hvbatch⟩ := endHardShrBorrows_framed hf hinv hvars
  rw [Env.wfCtx_eq_extend] at hbatch hibatch hsbatch hvbatch
  have hctxB : (Γ.killSet Alpha).extend
        (Ω.endHardShrBorrows ((Γ.killSet Alpha).extend Ω.hidden [])).hidden [] =
      (Γ.killSet Alpha).extend Ω.hidden [] :=
    BC.LftCtx.extend_nil_congr _ (Env.HiddenWfEnd.reorgEnd_selfref hbatch hinv.hiddenWf).1
  have hcBatch : ∀ {π name payload},
      EnvRead (Ω.endHardShrBorrows ((Γ.killSet Alpha).extend Ω.hidden [])) π
        (.var name payload) → payload.ClosedCycles :=
    endHardShrBorrows_payload_property hwfΞ
      (fun hr => hr.var_payload_closed hinv.wellFormed hclosed)
  have hbatchFrame : FrameTransport Ω.outFrames
      (Ω.endHardShrBorrows ((Γ.killSet Alpha).extend Ω.hidden [])).outFrames :=
    FrameTransport.endHardShrBorrows_outFrames hinv.group houter
  obtain ⟨hFbatch, hCbatch⟩ :=
    ReorgEnd.outerFramesFrozen_cycleFree hinv.group hbatch houter hclosed.outerCycleFree
  obtain ⟨Ω_h, hhard, hihard, hshard, hnohard⟩ :=
    hibatch.runHard_checked (by rw [hctxB]; exact hsbatch)
      (by rw [hctxB]; exact hsim.phaseOuterFacts_batch hinv.group)
  have hctxH : (Γ.killSet Alpha).extend Ω_h.hidden [] = (Γ.killSet Alpha).extend Ω.hidden [] :=
    (BC.LftCtx.extend_nil_congr _
      (Env.HiddenWfEnd.reorgEnd_selfref hhard.toReorgEnd hibatch.hiddenWf).1).trans hctxB
  rw [hctxB] at hhard hnohard
  rw [← hctxH] at hnohard
  have hardProps := checked_cleanup_payload_property hcBatch (binding_var_frozen_iff.mp hvbatch)
    Value.Frozen.hiddenShrLoanEnd Value.Frozen.stableErase hhard
  have hvhard := binding_var_frozen_iff.mpr hardProps.2
  obtain ⟨Ω_e, hsimple, hie, hse, hhe, -, hve⟩ :=
    simpleEndRun_framed hihard hshard hnohard hvhard
  have simpleProps := checked_cleanup_payload_property hardProps.1 hardProps.2
    Value.Frozen.hiddenShrLoanEnd Value.Frozen.stableErase (hsimple.checked hihard hshard)
  have hhidE := SimpleReorgEnd.hidden_eq hsimple
  obtain ⟨Ω_c, hcyclic, hic, hsc, hhc, hclosedc⟩ :=
    Env.dissolveRun_checked hie hse hhe simpleProps.1
  have hctxC : (Γ.killSet Alpha).extend Ω_c.hidden [] =
      (Γ.killSet Alpha).extend Ω_e.hidden [] :=
    BC.LftCtx.extend_nil_congr _
      (Env.HiddenWfEnd.reorgEnd_selfref hcyclic.toReorgEnd hie.hiddenWf).1
  rw [Env.wfCtx_eq_extend] at hhc
  rw [← hctxC] at hhc
  have hvc := checked_cleanup_var_frozen simpleProps.1 hve hcyclic
  obtain ⟨Ω_f, hsimple₂, hif, -, -, hnf, hvf⟩ :=
    simpleEndRun_framed hic hsc hhc hvc
  have hclosedf : Ω_f.ClosedCycles := SimpleReorgEnd.closedCycles hclosedc hsimple₂
  have hsimpleC : ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω_h Ω_e := by
    have h := hsimple.checked hihard hshard
    rw [Env.wfCtx_eq_extend] at h
    rwa [hctxH] at h
  have hcyclicC : ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω_e Ω_c := by
    have h := hcyclic
    rw [Env.wfCtx_eq_extend] at h
    rwa [hhidE, hctxH] at h
  have hsimpleC₂ : ReorgEnd.Checked D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω_c Ω_f := by
    have h := hsimple₂.checked hic hsc
    rw [Env.wfCtx_eq_extend] at h
    rwa [hctxC, hhidE, hctxH] at h
  have hchecked := hhard.trans (hsimpleC.trans (hcyclicC.trans hsimpleC₂))
  have hframe := (ReorgEnd.Checked.namedOuterFrame hinv.group hchecked hFbatch hCbatch).1
  refine ⟨Ω_f, hbatch.trans hchecked.toReorgEnd, hchecked, hif, Env.pendingCount_eq_zero.mp hnf, hclosedf,
    hvf, hbatchFrame.trans hframe, fun L => ?_⟩
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe ((Γ.killSet Alpha).extend Ω.hidden []) α (some α₀) := fun _ _ _ _ _ _ hr =>
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf).1
  obtain ⟨hkb, hhb⟩ := Env.KillCarry.shrEnvEnd (D := D) (Δ := Δ) (L := L)
    (Env.endHardShrBorrows_shr (fun _ hα => .mem hα) Ω) hsb
  /- the callee's own `outer_revealed_covered` of the run, after the batch of hard shared borrows
     (`Env.SimInvariant.outerRevealed_endLifetimes`): the covers of the loans given back into -/
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hsim.hiddenWf
  have h0 : Env.OuterRevealedCovered D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hsim.outerRevealedCovered
  obtain ⟨horcB, -, -, -⟩ := ShrEnvEnd.outerRevealedCoveredAt hinv.group
    (Env.endHardShrBorrows_shr (fun _ h => .mem h) Ω) houter hclosed.outerCycleFree
    (fun _ => Iff.rfl) ((h0.killSet hinv.group hhw.not_live).at hclosed) hsb
  exact hkb.trans (Env.KillCarry.reorgEndChecked hibatch.hiddenWf hhb hchecked hif hinv.group
    hFbatch hCbatch horcB)

end BorrowCheck.LLBCA.Call
