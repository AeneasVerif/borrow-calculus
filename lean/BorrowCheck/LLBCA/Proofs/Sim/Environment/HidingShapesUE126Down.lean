module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123Rider
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGECore531

@[expose] public section

/-! # VGE goes down; the rider at F‴ₕ's contexts (round m126D)

Proof-only (`reports/bc3-wD-m126.md`, task A). Since round m126D the constructor `unfold` of
`Value.VGE_m123D` carries "the unfolded view is below the folded one at `∅`" (the realization
supplies it). Then:

* **every VGE lowers the view at `∅`** in its context (`Value.VGE_m123D.viewDown`): hides by
  Subtype-SharedLoan-Right, stored views by `BC.SnapErasure.le` (an erasure is below its source at
  every index), in-place unfolds by their premise, congruences at covariant positions;
* hence **every VGE of a well-formed value meets the rider at F‴ₕ's contexts**
  (`Value.VGE_m123D.riderK_m126D`): the content of a live mutable borrow goes down at `∅` in the
  state's context, then in the killed one (`BC.Subtype.kill_mono`);
* **the content lift of ACT-LIFT holds with no hypothesis** (`Value.actLiftContentKept_m126D`).

The every-context rider of round m121D stays false for unfolds (`Tests/M126DRiderCrateScratch.lean`
shows it false even in the state's context for m123D's unconstrained constructor). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## The rider at F‴ₕ's contexts, for every VGE -/

/-- **Every VGE of a well-formed value meets the rider at the killed hidden contexts** (round
    m126D, proved): positions, headers, variable nodes and hiding folds as in
    `Value.vgeRider_of_contentDown_m123D`; the content of a live mutable borrow goes down at `∅`
    in the VGE's context (`Value.VGE_m123D.viewDown`), hence in that context with the borrow's
    current lifetime killed (`BC.Subtype.kill_mono`). -/
theorem Value.VGE_m123D.riderK_m126D (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v')
    (hwf : v.WellFormed D Δ Γ A) : Value.MbFoldBackLeK_m126D D Δ Γ v v' := by
  refine ⟨fun R ℓ α₀ a τ_p_0 τ_p w' hr => ?_, fun R name w hr => ?_⟩
  · obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    obtain ⟨A'', w, rfl, hvw⟩ := Value.VGE_m123D.inv_mutBorrow hvx
    obtain ⟨Αx, hxwf⟩ := hwf.read hrx hD
    have hxw := (hxwf.weak hD).toBCWF
    simp only [Value.toBC] at hxw
    have hdown := hvw.viewDown hD (BC.Ty.WellFormed.mutBorrow_iff.mp hxw).2.2.1
    refine ⟨R, w, hrx, fun τ hτ => .trans (BC.Subtype.kill_mono (some a) hdown) hτ,
      fun μ ch hin => ?_⟩
    obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hR, hrf, hη⟩ := hin
    have hne : ηs ≠ [] := by
      rintro rfl
      rcases hη with hη | ⟨η, hη, -⟩
      · cases hη
      · cases hη
    obtain ⟨A₁, y, hry, hvy⟩ := Value.VGE_m123D.read_fwd Q_f h hrf
    rw [Value.VGE_m123D.inv_hiding hne hvy] at hry
    exact ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hR, hry, hη⟩
  · obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    exact ⟨R, by rw [← Value.VGE_m123D.inv_var hvx]; exact hrx⟩

/-- **The guided realization with the rider at F‴ₕ's contexts** (round m126D, proved): the
    restricted replacement of `Value.VGERealRider_m123D`, now a theorem. -/
theorem Value.vgeGuidedK_m126D (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {A : BC.LftSet} {v : Value} {t : BC.Ty} (hwf : v.WellFormed D Δ Γ A) (hHL : v.HiddenLive Γ)
    (hsub : BC.Subtype D Δ.toBC Γ A v.toBC t) :
    ∃ v', Value.VGE_m123D D Δ Γ A v v' ∧ BC.Subtype D Δ.toBC Γ ∅ v'.toBC t ∧
      Value.MbFoldBackLeK_m126D D Δ Γ v v' := by
  obtain ⟨v', hv, hle⟩ := Value.vgeGuided_m123D hD hwf hHL hsub
  exact ⟨v', hv, hle, hv.riderK_m126D hD hwf⟩

/-- **The content lift of ACT-LIFT, with no hypothesis** (round m126D, proved): round m123D's
    `Value.actLiftContentKept_m123D` with its rider hypothesis discharged at F‴ₕ's contexts. -/
theorem Value.actLiftContentKept_m126D {Δ : TyVarCtx} : Value.ActLiftContentKept_m121D D Δ := by
  intro Γ Α' A Λ v_c e hD _ hwf hval hsub hre hHL hAD
  obtain ⟨v', hv, hle, hrider⟩ := Value.vgeGuidedK_m126D hD hwf hHL (hsub.retarget_alpha hre)
  have hsix := hv.sixLe
  exact ⟨v', v'.toBC, hv.subtype Λ, rfl, hv.wf hD hwf hHL, hv.valid hval, hle,
    fun hf => hv.forgettable hD hwf hval hHL hAD hf,
    ⟨hv.resKept, fun {Γa} => hv.anchors Γa, hsix.openMb.le, hsix.rlTrue.le, hrider,
      fun _ h => hv.ffar_m490B h⟩⟩

end BorrowCheck.LLBCA

end
