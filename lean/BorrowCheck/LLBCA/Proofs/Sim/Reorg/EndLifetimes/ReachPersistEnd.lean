module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterProt
public import BorrowCheck.LLBCA.Proofs.ReachPersist

/-!
# `reach_Ω(Z)` persistence across the End exit, for any `Z ⊆ Γ.frozen`

Proof-only (`reports/bc3-hcs-design-v17.md` R27.9 §4; `reports/bc3-inv-g19.md`, the `InitProtAt`
carry needs `reach(Z)` for `Z ⊆ frozen`). Generalizes `Env.outerProt_persist` and
`Env.outerProt_exit` (`OuterProt.lean`), stated at `Z = Γ.frozen` (`frz`), to any set `Z` of
lifetimes live in the killed context, in particular any `Z ⊆ Γ.frozen`; the two are restated as
corollaries (`Env.outerProt_persist'`, `Env.outerProt_exit'`). Also: Reorg-EndLifetimes keeps
`frz` (`Env.frz_persist_endLifetimes`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **Persistence of `reach_Ω(Z)` across the End exit** (generalizes `Env.outerProt_persist`): for
    `Z` live in the killed context, a hidden lifetime reached from `Z` before the batch of
    shared-borrow ends is still reached from it after the phase steps, the closing End, the
    closing drop of the hidden shared loans and the post-phase wrap. -/
theorem Env.reach_persist_endExit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ K : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω Ω_w : Env} {Z : Finset Lifetime}
    (hbatch : ShrEnvEnd K Ω₀ Ω_b) (hsteps : ReorgEnd.Checked D Δ K Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω) (hZ : Z ⊆ (Γ.killSet Alpha).live)
    (hwa : Ω_w.anchors.Perm Ω.dropDeadHidden.anchors) :
    Ω₀.reach Z ⊆ Ω_w.reach Z := by
  have h₁ : Ω₀.reach Z ⊆ Ω_b.reach Z :=
    Env.reach_mono_of_anchors subset_rfl fun p hp =>
      ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hbatch).anchors_iff p).mpr hp
  have h₂ : Ω_b.reach Z ⊆ Ω_f.reach Z :=
    Env.reach_mono_of_anchors subset_rfl fun p hp => (hsteps.toReorgEnd.anchors_iff p).mpr hp
  have h₃ : Ω_f.reach Z ⊆ Ω.reach Z := hend.reach_subset hZ
  have h₄ : Ω.reach Z ⊆ Ω_w.reach Z :=
    Env.reach_mono_of_anchors subset_rfl fun p hp => by
      rw [hwa.mem_iff, Env.anchors_dropDeadHidden]
      exact hp
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- **`reach_Ω(Z)` for `Z ⊆ Γ.frozen` persists across the End exit**, once the frozen lifetimes
    are live in the killed context (`NoOutliveFrozen`). -/
theorem Env.reach_frozen_persist_endExit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ K : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω Ω_w : Env} {Z : Finset Lifetime}
    (hbatch : ShrEnvEnd K Ω₀ Ω_b) (hsteps : ReorgEnd.Checked D Δ K Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω) (hno : BC.NoOutliveFrozen Γ Alpha)
    (hZ : Z ⊆ Γ.frozen) (hwa : Ω_w.anchors.Perm Ω.dropDeadHidden.anchors) :
    Ω₀.reach Z ⊆ Ω_w.reach Z := by
  have hfr : Γ.frozen ⊆ (Γ.killSet Alpha).live := by
    rw [← hno.killSet_frozen]
    exact (Γ.killSet Alpha).frozenLive
  exact Env.reach_persist_endExit hbatch hsteps hend (hZ.trans hfr) hwa

/-- **`reach_Ω(Z)` for `Z ⊆ Γ.frozen` at the phase entry is protection at the End exit**
    (generalizes `Env.outerProt_exit`). -/
theorem Env.reach_frozen_exit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ K : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω Ω_w : Env} {Z : Finset Lifetime}
    (hbatch : ShrEnvEnd K Ω₀ Ω_b) (hsteps : ReorgEnd.Checked D Δ K Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω) (hno : BC.NoOutliveFrozen Γ Alpha)
    (hZ : Z ⊆ Γ.frozen) (hwa : Ω_w.anchors.Perm Ω.dropDeadHidden.anchors) :
    Ω₀.reach Z ⊆ Env.prot (Γ.endLifetimes Alpha) Ω_w := by
  have hfr : Γ.frozen ⊆ (Γ.killSet Alpha).live := by
    rw [← hno.killSet_frozen]
    exact (Γ.killSet Alpha).frozenLive
  exact (Env.reach_frozen_persist_endExit hbatch hsteps hend hno hZ hwa).trans
    (Env.reach_mono (hZ.trans hfr))

/-- `Env.outerProt_persist`, as the instance `Z = Γ.frozen` of `Env.reach_persist_endExit`. -/
theorem Env.outerProt_persist' {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ K : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω Ω_w : Env}
    (hbatch : ShrEnvEnd K Ω₀ Ω_b) (hsteps : ReorgEnd.Checked D Δ K Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω)
    (hfr : Γ.frozen ⊆ (Γ.killSet Alpha).live)
    (hwa : Ω_w.anchors.Perm Ω.dropDeadHidden.anchors) :
    Env.frz Γ Ω₀ ⊆ Env.frz Γ Ω_w :=
  Env.reach_persist_endExit hbatch hsteps hend hfr hwa

/-- `Env.outerProt_exit`, as the instance `Z = Γ.frozen` of `Env.reach_frozen_exit`. -/
theorem Env.outerProt_exit' {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ K : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω Ω_w : Env}
    (hbatch : ShrEnvEnd K Ω₀ Ω_b) (hsteps : ReorgEnd.Checked D Δ K Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω) (hno : BC.NoOutliveFrozen Γ Alpha)
    (hwa : Ω_w.anchors.Perm Ω.dropDeadHidden.anchors) :
    Env.frz Γ Ω₀ ⊆ Env.prot (Γ.endLifetimes Alpha) Ω_w :=
  Env.reach_frozen_exit hbatch hsteps hend hno subset_rfl hwa

/-- **Reorg-EndLifetimes keeps `reach_Ω(Z)`** for `Z` live in the killed context (in particular
    `Z ⊆ Γ.frozen`, `NoOutliveFrozen`): the phase steps keep the anchor pairs, the closing End keeps
    those with a live anchor. -/
theorem Env.reach_persist_endLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_e Ω' : Env} {Z : Finset Lifetime}
    (hZ : Z ⊆ (Γ.killSet Alpha).live)
    (hsteps : ReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω_e)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω_e Ω') :
    Ω.reach Z ⊆ Ω'.reach Z :=
  (Env.reach_mono_of_anchors subset_rfl fun p hp => (hsteps.anchors_iff p).mpr hp).trans
    (hend.reach_subset hZ)

/-- **Reorg-EndLifetimes keeps `frz`** (`Env.reach_persist_endLifetimes` at `Z = Γ.frozen`): the
    frozen lifetimes are kept (`NoOutliveFrozen`). -/
theorem Env.frz_persist_endLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_e Ω' : Env} (hno : BC.NoOutliveFrozen Γ Alpha)
    (hsteps : ReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω_e)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω_e Ω') :
    Env.frz Γ Ω ⊆ Env.frz (Γ.killSet Alpha) Ω' := by
  have hfr : Γ.frozen ⊆ (Γ.killSet Alpha).live := by
    rw [← hno.killSet_frozen]
    exact (Γ.killSet Alpha).frozenLive
  have h₃ : Ω'.reach Γ.frozen = Env.frz (Γ.killSet Alpha) Ω' := by
    unfold Env.frz
    rw [hno.killSet_frozen]
  exact (Env.reach_persist_endLifetimes hfr hsteps hend).trans h₃.le

end BorrowCheck.LLBCA

end
