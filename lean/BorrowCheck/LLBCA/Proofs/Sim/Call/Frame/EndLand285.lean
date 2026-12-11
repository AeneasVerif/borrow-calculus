module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SoftSlotsRun284
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDEndPhase
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EndPhaseChains

/-!
# The stored landing clause at the start of the post-phase walk (round m289A, EL-1)

Port of m285I's landing scratch (`reports/bc3-wI-m285.md` cp. 2, `M285ILandScratch.lean`; plan
row EL-1): from `sim_inv` at the End's entry, the stored clause `loans_landed`
(`Env.LoansLandedOuter`) holds at the START of the post-phase walk, i.e. after the ending of the
hard shared borrows, the checked End run, the metadata End and the dead-hidden cleanup, with no
parked structure (`Env.P3DParked_m132D`'s field `slRemoveEdge` is the theorem
`Env.slRemoveEdge_m285I`) and no new row.

Route (m196C's composition, re-done on base396's signatures): `Env.OuterLoansLandedD` at
`Φ = Γ.frozen` through `Env.P3D.shrEnvEnd`; along the checked run the give-backs' landing half by
`Env.OuterLoansLandedD.giveBackC_m284A` with the dying outer loans and the soft-slot fact carried
by `ReorgEnd.Checked.dyingSoftC_m284A` (round m284A's swap of the row `softSlotFold`, applied
here as m285I asked); the metadata End (`Env.P3D.endLifetimes`), the cleanup
(`Env.P3D.dropDeadHidden`, hypothesis-free since round m289A), then the depth-0 slice.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The landing half along the End's checked run, from the carried soft-slot fact** (round
    m289A): the twin of `ReorgEnd.Checked.p3D_dl` (at the empty tracked family) whose give-backs'
    landing half is `Env.OuterLoansLandedD.giveBackC_m284A`, the dying outer loans and the
    soft-slot fact threaded alongside by `ReorgEnd.Checked.dyingSoftC_m284A`. -/
theorem ReorgEnd.Checked.landedC_m289A {Φ : Nat → Finset Lifetime} {Δ : TyVarCtx}
    {G : BC.LftCtx} {Ω Ω' : Env} (hc : ReorgEnd.Checked D Δ G Ω Ω')
    (hC : ∀ a b, ReorgEnd.Checked D Δ G Ω a → DirectReorgEnd D Δ G a b →
      Env.ChainSubTuD a b)
    (h : Env.OuterLoansLandedD D Φ Ω)
    (hds : Env.DyingOuterLanded D G Ω ∧ Env.SoftSlotsC_m210C D Ω)
    (hS : ∀ a, ReorgEnd.Checked D Δ G Ω a → Env.DyingOuterSafe_m328B D G a) :
    Env.OuterLoansLandedD D Φ Ω' := by
  induction hc with
  | refl => exact h
  | @tail a b hprefix hlast ih =>
      have hda := ReorgEnd.Checked.dyingSoftC_m284A hprefix hC hS hds
      obtain ⟨-, -, hs, Γ₀, Alpha, -, hG, -⟩ := hlast
      have hGh : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden := fun α₀ hα hh => hα (by
        rw [hG, Env.hctx_live_mem_iff]
        exact .inr hh)
      exact (hs.p3D (fun hg hP => Env.P3D.of_landing_tuD
          (hP.2.giveBackC_m284A hg hda.1 hGh hda.2 (hC _ _ hprefix hs) (hS _ hprefix)))
        (hC _ _ hprefix hs) (Env.P3D.of_landing_tuD ih)).2

/-- **The dead-hidden cleanup keeps the per-depth landing** (round m285I, port m289A): the landing
    half of `Env.P3D.dropDeadHidden`, with no parked structure. -/
theorem Env.OuterLoansLandedD.dropDeadHidden_m285I {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.OuterLoansLandedD D Φ Ω) : Env.OuterLoansLandedD D Φ Ω.dropDeadHidden :=
  ((Env.P3D.of_landing_tuD h).dropDeadHidden fun _ => rfl).2

/-- **The depth-0 slice of the per-depth landing clause is the stored clause** (m196C's lemma;
    round m285I, port m289A). -/
theorem Env.OuterLoansLandedD.toOuter_m285I {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.OuterLoansLandedD D Φ Ω) (hΦ : ∀ a, a ∈ Φ 0 → a ∈ Γ.frozen)
    (hhid : ∀ a, a ∈ Ω.hidden → a ∉ Γ.frozen) : Env.LoansLandedOuter D Γ Ω := by
  intro i x root P α₀ hb hs ho hc
  refine h 0 ⟨i, P⟩ x root α₀ ho hb hs fun hm => ?_
  rcases hc with hh | hf
  · exact hhid α₀ hh (hΦ α₀ hm)
  · exact hf (hΦ α₀ hm)

/-- **`loans_landed` (stored clause) at the start of the post-phase walk, from `sim_inv` at the
    End's entry** (round m285I, `reports/bc3-wI-m285.md` cp. 2; port m289A): the landing half at
    `Φ = Γ.frozen` across the ending of the hard shared borrows, the checked run
    (`ReorgEnd.Checked.landedC_m289A`: the give-backs from the carried soft-slot fact), the
    metadata End and the dead-hidden cleanup (`Env.OuterLoansLandedD.dropDeadHidden_m285I`); no
    parked structure. The only context hypothesis is `hidden ∩ frozen = ∅` at the walk start
    (`hhid`, `hiddenWf` there: B8's `hstart`). -/
theorem Env.LoansLandedOuter.walkStart_m285I {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hhid : ∀ a, a ∈ Ω'.dropDeadHidden.hidden → a ∉ (Γ.endLifetimes Alpha).frozen)
    (hS : Env.EndRunSafe_m328B D Δ Γ Alpha Ω) :
    Env.LoansLandedOuter D (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
  have hLL : Env.LoansLandedOuter D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  have hs : Env.OuterLoansLandedD D (fun _ => Γ.frozen)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    ((Env.P3D.of_landing_tuD
      (Env.OuterLoansLandedD.of_loansLandedOuter_m90I hLL fun _ => subset_rfl)).shrEnvEnd hshr).2
  have hdl : Env.DyingOuterLanded D (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    ((Env.P3D.of_landing_tuD (Env.DyingOuterLanded.of_loansLanded hLL hgroup)).shrEnvEnd hshr).2
  have h1 := hchecked.landedC_m289A (fun _ _ _ hs' => hs'.chainSub_zero_m219A) hs
    ⟨hdl, Env.SoftSlotsC_m210C.endEntry_m284A hinv⟩ hS
  have h2 := ((Env.P3D.of_landing_tuD h1).endLifetimes hmetadata (hmetadata.chainSub_tuD 0)
    fun _ => rfl).2
  exact h2.dropDeadHidden_m285I.toOuter_m285I (fun a ha => by
    change a ∈ (Γ.kill Alpha).frozen
    rw [hgroup.killSet_frozen]
    exact ha) hhid

end BorrowCheck.LLBCA

end
