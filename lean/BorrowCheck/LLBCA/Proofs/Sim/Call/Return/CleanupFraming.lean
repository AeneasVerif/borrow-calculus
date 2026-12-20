module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.NamedCleanupFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.MetadataFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndCarry

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The selected complete runtime cleanup keeps the BC view and the initial lifetimes of every
named caller binding (`FrameTransport`) and original opaque-payload provenance. The caller's
frozen views and closed roots come from the simulation invariant before beginning the real
cleanup. -/
theorem cleanup_run_caller_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hsim : Env.SimInvariant D Δ Γ [] Ω)
    (houter : Env.OuterFrozen Γ Ω)
    (hclosed : Ω.ClosedCycles)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω) :
    ∃ Ω', ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω' ∧
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.noLifetimeFor (Γ.kill Alpha) ∧ Ω'.ClosedCycles ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧ FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ Φ : Nat → Finset Lifetime, (∀ k, Γ₀.frozen ⊆ Φ k) →
        ∀ L, (∀ k, L k ⊆ Γ.frozen) → ∃ Pd' : Nat → Path → Prop,
          Env.KillCarryQ D Δ L Φ (Γ.kill Alpha) Ω (Γ.kill Alpha) Ω' (fun _ _ => False) Pd' ∧
          ∀ k q, Pd' k q → Env.RunLandedM33 D Δ (Env.hctx (Γ.kill Alpha) Ω)
            (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω' k q) := by
  obtain ⟨hbatch, hibatch, hsbatch, hvbatch⟩ := endHardShrBorrows_framed hf hinv hvars
  /- `outer_frozen` in `Γ^Ω`, as the stored form against the fixed frozen set of `Γ^Ω`
     (`Env.frozenCtx`): `Γ`'s frozen lifetimes survive the kill, the others are hidden. -/
  have hfl : ∀ a ∈ (Env.hctx Γ Ω).frozen, a ∈ Γ.frozen ∨ a ∈ Ω.hidden := fun a ha =>
    (Finset.mem_union.mp (show a ∈ Γ.frozen ∪ Env.frz Γ Ω from ha)).imp id
      fun h => List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω h)
  have hFz : Env.OuterFramesFrozen (Env.frozenCtx (Env.hctx Γ Ω).frozen) Ω := houter.stored
  have hlive : ∀ a, BC.LftLive ((Env.frozenCtx (Env.hctx Γ Ω).frozen).kill ∅) a →
      BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) a := fun a ha =>
    (Env.hctx_live_mem_iff _ _ a).2 ((hfl a (Env.frozenCtx_killSet_live ha)).imp (hinv.group a) id)
  have hK : ∀ Ω₁ : Env, Γ₀.frozen ⊆ (Env.hctx (Γ.kill Alpha) Ω₁).frozen := fun Ω₁ =>
    hf.trans (hinv.group.killSet_frozen.symm.subset.trans (Env.frozen_subset_hctx _ Ω₁))
  have hctxB : Env.hctx (Γ.kill Alpha)
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) =
      Env.hctx (Γ.kill Alpha) Ω :=
    id (ReorgEnd.hctx_eq hbatch)
  have hcBatch : ∀ {π name payload},
      EnvRead (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) π
        (.var name payload) → payload.ClosedCycles :=
    endHardShrBorrows_payload_property
      hinv.varFrozen_hctx
      (fun hr => hr.var_payload_closed hinv.wellFormed hclosed)
  have hbatchFrame : FrameTransport Ω.outFrames
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)).outFrames :=
    FrameTransport.endHardShrBorrows_outFrames (Env.frozenCtx_noOutlive _) hFz hlive
  obtain ⟨hFbatch, hCbatch⟩ :=
    ReorgEnd.outerFramesFrozen_cycleFree (Env.frozenCtx_noOutlive _) hbatch hFz
      hclosed.outerCycleFree hlive
  obtain ⟨Ω_h, hhard, hihard, hshard, hnohard⟩ :=
    hibatch.runHard_checkedAt (by simp only [hctxB]; exact hsbatch)
      (by simp only [hctxB]; exact hsim.phaseOuterFacts_batch hinv.group hinv hG19)
  simp only [hctxB] at hhard hnohard
  have hctxH : Env.hctx (Γ.kill Alpha) Ω_h = Env.hctx (Γ.kill Alpha) Ω :=
    (id hhard.toReorgEnd.hctx_eq).trans hctxB
  rw [← hctxH] at hnohard
  have hardProps := checked_cleanup_payload_property hcBatch
    (Env.VarPayloadsFrozen.mono hvbatch (hK Ω)) (binding_var_frozen_iff.mp hvbatch)
    Value.Frozen.hiddenShrLoanEnd Value.Frozen.stableErase hhard.toChecked
  have hvhard := binding_var_frozen_iff.mpr hardProps.2
  obtain ⟨Ω_e, hsimple, hie, hse, hhe, -, hve⟩ :=
    simpleEndRun_framed hihard hshard hnohard hvhard
  have simpleProps := checked_cleanup_payload_property hardProps.1
    (Env.VarPayloadsFrozen.mono hvhard (hK _)) hardProps.2
    Value.Frozen.hiddenShrLoanEnd Value.Frozen.stableErase (hsimple.checked hihard hshard)
  have hhidE : Env.hctx (Γ.kill Alpha) Ω_e = Env.hctx (Γ.kill Alpha) Ω_h :=
    id (hsimple.toReorgEnd (D := D) (Δ := Δ)).hctx_eq
  obtain ⟨Ω_c, hcyclic, hic, hsc, hhc, hclosedc⟩ :=
    Env.dissolveRun_checkedAt hie hse hhe simpleProps.1
  have hctxC : Env.hctx (Γ.kill Alpha) Ω_c = Env.hctx (Γ.kill Alpha) Ω_e :=
    id hcyclic.toReorgEnd.hctx_eq
  simp only [← hctxC] at hhc
  have hvc := checked_cleanup_var_frozen simpleProps.1 hve (hK _) hcyclic.toChecked
  obtain ⟨Ω_f, hsimple₂, hif, -, -, hnf, hvf⟩ :=
    simpleEndRun_framed hic hsc hhc hvc
  have hclosedf : Ω_f.ClosedCycles := SimpleReorgEnd.closedCycles hclosedc hsimple₂
  have hsimpleC : ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.kill Alpha) Ω) Γ Alpha Ω_h Ω_e := by
    have h := hsimple.checkedAt hihard hshard
    simp only [hctxH] at h
    exact h
  have hcyclicC : ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.kill Alpha) Ω) Γ Alpha Ω_e Ω_c := by
    have h := hcyclic
    simp only [hhidE, hctxH] at h
    exact h
  have hsimpleC₂ :
      ReorgEnd.CheckedAt D Δ (Env.hctx (Γ.kill Alpha) Ω) Γ Alpha Ω_c Ω_f := by
    have h := hsimple₂.checkedAt hic hsc
    simp only [hctxC, hhidE, hctxH] at h
    exact h
  have hcheckedAt := hhard.trans (hsimpleC.trans (hcyclicC.trans hsimpleC₂))
  have hchecked := hcheckedAt.toChecked
  have hframe := (ReorgEnd.Checked.namedOuterFrame (Env.frozenCtx_noOutlive _) hchecked hFbatch
    hCbatch hlive).1
  refine ⟨Ω_f, hbatch.trans hchecked.toReorgEnd, hchecked, hif,
    fun p hp => Value.noLifetimeFor.hctx_iff_hctx.mpr (Env.pendingCount_eq_zero_bindings.mp hnf p hp),
    hclosedf, hvf, hbatchFrame.trans hframe, fun Φ hΦ L hLf => ?_⟩
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := fun _ _ _ _ _ _ hr =>
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf).1
  obtain ⟨hkb, hhb⟩ := Env.KillCarry.shrEnvEnd (D := D) (Δ := Δ) (L := L)
    (Env.endHardShrBorrows_shr (fun _ hα => .dead rfl hα) Ω) hsb hinv.wellFormed.variantsWf
  /- the callee's own `outer_revealed_covered` of the run, after the batch of hard shared borrows
     (`Env.SimInvariant.outerRevealed_endLifetimes`): the covers of the loans given back into -/
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hsim.hiddenWf
  have h0 : Env.OuterRevealedCovered D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hsim.outerRevealedCovered
  obtain ⟨horcB, -, -, -⟩ := ShrEnvEnd.outerRevealedCoveredAt hinv.group
    (Env.endHardShrBorrows_shr (fun _ h => .dead rfl h) Ω) houter.stored hclosed.outerCycleFree
    (fun _ => Iff.rfl)
    ((h0.killSet hinv.group hhw.not_live (by simpa [Env.consAnonList] using hsim.upWf)
      hinv.upWf.2).at hclosed)
    (by simpa only [Env.consAnonList_nil] using hsim.core.wellFormedAndLive.toWellFormed.variantsWf)
    hsb (hfl := hfl)
  obtain ⟨Pd', hq, hch⟩ := Env.KillCarry.reorgEndChecked (L := L)
    (by simpa only [hctxB] using hcheckedAt) hif hinv.group hFbatch
    (fun a ha => (hfl a ha).imp id (hhb a).mpr) hCbatch
    (by simpa only [hctxB] using horcB.congrX hhb)
    (fun s hs => Env.VarFrozenAt.of_base (checked_cleanup_var_frozen hcBatch hvbatch (hK _)
      (by simpa only [hctxB] using hs)) hΦ)
    (by
      have hpmb : Env.PmbAnchorsHidden Γ Ω := by
        simpa only [Env.consAnonList_nil] using hsim.pmbAnchorsHidden
      simpa only [hctxB] using
        (Env.PmbDeadAllIn.of_pmbAnchorsHidden (K := Env.hctx (Γ.kill Alpha) Ω) hpmb
          hinv.allValid).shrEnvEnd (Env.endHardShrBorrows_shr (fun _ h => .dead rfl h) Ω))
    hsim (Env.endHardShrBorrows_shr (fun _ h => .dead rfl h) Ω)
    (fun a ha => (Finset.mem_union.mp (show a ∈ Γ.frozen ∪ Env.frz Γ Ω from ha)).imp id
      fun h => Env.frz_subset_prot Γ Ω h)
    (fun s hs b hb _ _ _ hr => Value.Frozen.mono (Γ := Γ₀) (fun _ ha => hf ha)
      (checked_cleanup_var_frozen hcBatch hvbatch (hK _) (by simpa only [hctxB] using hs) b hb
        hr))
    (fun s _ hs hri => hsim.phaseOuterFacts_batch hinv.group hinv hG19 s
      (by simpa only [hctxB] using hs) hri) hLf
  refine ⟨Pd', (Env.KillCarryQ.ofCarry hkb).trans hq, fun k q hq' => ?_⟩
  have h := hch k q hq'
  rwa [hctxB] at h

end BorrowCheck.LLBCA.Call

end
