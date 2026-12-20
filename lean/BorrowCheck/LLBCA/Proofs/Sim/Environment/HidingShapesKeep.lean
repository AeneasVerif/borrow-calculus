module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRoundTrip

@[expose] public section

/-! # The EC `sim_inv` across the REAL step classes (round m77B, K1)

Proof-only (`reports/bc3-wB-m77.md`, plan rounds K1/K2 of `reports/bc3-wD-m75.md`). Round m75D proved
that the classes `rewriteK`, `dres`, `arl` of `Env.RealStepClass_m75D` keep the whole EC invariant
`Env.SimInvariantEC_m68D` up to `fks_view_all`. Here the same for the remaining classes:

* `Env.RetargetFacts.keepsEC_cur_m77B`: the recipe of `Env.FoldFieldRewrite.keepsEC_of_reorg_m75D`,
  stated for any one-binding retarget of the current frame (`Env.RetargetFacts`) whose target has
  the two EC landing clauses: every conjunct except `fks_view_all` follows, with no residue;
* `dr` (DEAD-RIGHT-F): `Env.FoldDeadRightStep` is itself an `Env.FoldFieldRewrite`, so it is a
  corollary of round m75D's lemma (`Env.FoldDeadRightStep.keepsEC_m77B`);
* `wrapEC` (`Env.FoldWrapVStepEC_m72D`, any side condition) and `wrapV` (`Env.FoldWrapVStep₀`):
  `Env.FoldWrapVStepEC_m72D.keepsEC_m77B`, `Env.FoldWrapVStepM.keepsEC_m77B`;
* `Env.RealStepClass_m75D.keepsEC_m77B`: every class at once, `fks_view_all` of the target being
  the one hypothesis (`hfva`).

Round m119D: the EC field is F‴ₕ (`Env.FksViewHidUnprot_m112D`), so `hfva` is now F‴ₕ of the
target; `HidingShapesKeepHid119.lean` proves it for every class (no residue).
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **A one-binding retarget of the current frame keeps the EC `sim_inv`, given the two EC
    landing clauses and `fks_view_all` of the target** (the recipe of round m75D's
    `Env.FoldFieldRewrite.keepsEC_of_reorg_m75D`, abstracted from the rewrite): the conjuncts of
    `Env.SimInvariantNoP3` by `Env.RetargetFacts.simInvariantKeptNoP3` (its kept-borrow and
    pass-row arguments are vacuous in the current frame), the two outer kill-step conjuncts by their
    `of_outerSame` transports, the held twins are empty. -/
theorem Env.RetargetFacts.keepsEC_cur_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (hf : Env.RetargetFacts D Δ Γ Ω Ω') {i : Nat}
    (hrest : ∀ j, j ≠ i → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hi : i < Ω.curFrame.bindings.length)
    (hLL : Env.LoansLandedHS_m65D D Γ Ω') (hPL : Env.PromiseLandedInvHS_m65D D Γ Ω')
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω')
    (hpin2V : Env.CurHiddenPinned2V Γ Ω') :
    Env.SimInvariantEC_m68D D Δ Γ [] Ω' := by
  have hc : ∀ E : Env, Env.consAnonList [] E = E := Env.consAnonList_nil
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := hf.curLen
  have hno : Env.SimInvariantNoP3 D Δ Γ [] Ω :=
    ⟨hI.core, hI.closedCycles, hI.borrowDepAcyclic, hI.hiddenWf, hI.hiddenPinned, hI.pinnedLinks,
      hI.frozenKillSteps, hI.outerRevealedCovered, hI.anchorsContained, hI.varFrozen,
      hI.hiddenPinned2, hI.anchorsAcyclic, hI.frozenKillSteps2, hI.pmbAnchorsHidden,
      hI.phiFoldExists, hI.outerProtForms, hI.frozenKillStepsRef, hI.hiddenWfHeld,
      hI.upWf, hI.curHiddenPinned2V, hI.heldHiddenPinned2V⟩
  have hno' := hf.simInvariantKeptNoP3 hno hrest (fun _ => False)
    (fun π' ℓ α₀ α τ_p_0 τ_p w' hpos _ hout _ _ => by
      have h1 : Ω'.curFrame.bindings.length ≤ π'.pos := hout
      rw [hlen, hpos] at h1
      exact absurd h1 (by omega))
    (fun hle => absurd hi (by omega)) (fun _ => hpin2V)
  have hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]? :=
    fun j hj => hrest j (by omega)
  have hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => by rw [hf.hidden]
  have hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hf.bindings.anchors_eq]
  have hk1 : Env.OuterProtKillForms D Δ Γ Ω := by simpa only [hc] using hI.outerProtKillForms
  have hk2 : Env.FksViewKillProt D Δ Γ Ω := by simpa only [hc] using hI.fksViewKillProt
  have hk3 : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
    simpa only [hc] using hI.outerProtKillFormsH
  have hU : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨_, _, rfl⟩ := hf.upd
    rfl
  refine ⟨hno'.core, hno'.closedCycles, hno'.borrowDepAcyclic, hno'.hiddenWf,
    hno'.hiddenPinned, hno'.pinnedLinks, hno'.frozenKillSteps, hno'.outerRevealedCovered,
    hno'.anchorsContained, hno'.varFrozen, hno'.hiddenPinned2, hno'.anchorsAcyclic,
    hno'.frozenKillSteps2, hno'.pmbAnchorsHidden, hno'.phiFoldExists, hno'.outerProtForms,
    hno'.frozenKillStepsRef, hno'.hiddenWfHeld, ?_, ?_, ?_, ?_, ?_,
    Env.HeldLoansLandedHS_m65D.nil D Γ _,
    (fun _ _ _ _ _ _ _ _ _ _ _ hk => by simp at hk), ?_, ?_, ?_, ?_, ?_,
    hno'.upWf, hno'.curHiddenPinned2V, Env.HeldHiddenPinned2V.nil Γ _⟩
  · rw [hc]
    exact hPL
  · rw [hc]
    exact hLL
  · rw [hc]
    exact hk1.of_outerSame hlen hout hH hA hU
  · rw [hc]
    exact hk2.of_outerSame hlen hout hH hA hU
  · rw [hc]
    exact hk3.of_outerSame hlen hout hH hA hU
  · rw [hc]
    exact hfva
  · /- round m252B: `outer_unexposed` (a current-frame step: the outer bindings and the anchor
       pairs are kept) -/
    rw [hc]
    exact (show Env.MembersUnexposed_m210C D Γ Ω by simpa only [hc] using hI.outerUnexposed)
      |>.of_outerSub_m248B (fun j hj => ⟨hlen ▸ hj, hout j (hlen ▸ hj)⟩)
        (Env.memLfts_m210C_subset_m244B subset_rfl subset_rfl hA)
  · /- round m352A: `outer_nf_syn` (a current-frame step: the outer bindings, the hidden
       lifetimes and the anchor pairs are kept) -/
    rw [hc]
    exact (show Env.OuterNFSyn_m349I Γ Ω by simpa only [hc] using hI.outerNFSyn).of_outerSame
      hlen hout hH hA
  · /- round m364A: `outer_mb_syn` (a current-frame step: the outer bindings, the hidden
       lifetimes and the anchor pairs are kept) -/
    rw [hc]
    exact (show Env.OuterMbSyn_m353I Γ Ω by simpa only [hc] using hI.outerMbSyn).of_outerSame
      hlen hout hH hA
  · /- round m418B: `rb_hidden_eq` (the step is a retargeting, `RetargetedBindings.rbHiddenEq_m418B`) -/
    rw [hc]
    exact hf.bindings.rbHiddenEq_m418B (by simpa only [hc] using hI.rbHiddenEq)

/-! ## `dr`: DEAD-RIGHT-F -/

/-- **DEAD-RIGHT-F keeps the EC `sim_inv`, given `fks_view_all` of the target** (class `dr`):
    the step is an `Env.FoldFieldRewrite` of the borrow into a dead borrow retaining it, whose
    unreserved loans are the borrow's. Also: `openMbCount` drops. -/
theorem Env.FoldDeadRightStep.keepsEC_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.FoldDeadRightStep D Δ Γ Ω Ω')
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      Ω'.openMbCount < Ω.openMbCount := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, hlt⟩ := h.realStep_m68D hs
  have hre := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, h⟩ := h
  obtain ⟨hr, hI', hrel⟩ := h.keepsEC_of_reorg_m75D hI hre
    (fun r hr' => by simpa [Value.resFalseLoans] using hr')
    (fun R ℓ' α₀' a τ_p_0' τ_p' w' hr => by
      obtain ⟨R', hR', -⟩ := Value.MbFoldBack_m119D.dmbWrap_m119D.1 R ℓ' α₀' a τ_p_0' τ_p' w' hr
      exact ⟨R', w', hR'⟩)
    hfva
  exact ⟨hr, hI', hrel, hlt⟩

/-! ## `wrapEC`, `wrapV`: WRAP-V-F -/

/-- **WRAP-V-F (EC form, any side condition) keeps the EC `sim_inv`, given `fks_view_all` of the
    target** (class `wrapEC`): `Env.FoldWrapVStepEC_m72D.reorg_m72D` gives the retargeted
    bindings, `Env.RetargetFacts.updateCur` the retarget data (the binding's BC view is unchanged,
    the wrapped node's unreserved loans are kept), `Env.FoldWrapVStepEC_m72D.realStep_m72D` the
    EC landing clauses, and `Env.RetargetFacts.keepsEC_cur_m77B` the rest. -/
theorem Env.FoldWrapVStepEC_m72D.keepsEC_m77B {Mb : Value → Prop} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldWrapVStepEC_m72D Mb D Δ Γ Ω Ω') (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨hr, hs', hrel⟩ := h.realStep_m72D hs
  obtain ⟨-, -, -, -, -, hb, hhid, -⟩ := h.reorg_m72D hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨i, π, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, -, hcur,
    hget, -, hrK, hwK, -, -, hrN, hwP, -, -, -, -, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hres : root.ResKept out :=
    Write.resKept_of_kept hwAll hrAll fun r hr' => by simpa [Value.resFalseLoans] using hr'
  have hf := Env.RetargetFacts.updateCur hs.2.1 hs.2.2.2.2.1 hget hcur hb hhid
    (hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)) hres
  have hrest : ∀ j, j ≠ i → (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj => by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_ne (Ne.symm hj)
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.virtualMutLoan ρ ρ N τ_N []) (Ω.update i out) :=
    .base hl hwAll rfl
  exact ⟨hr, hf.keepsEC_cur_m77B hI hrest hcur hs'.2.2.2.2.2.1 hs'.2.2.2.2.2.2.1 hfva
    ((show Env.CurHiddenPinned2V Γ Ω by
        simpa only [Env.consAnonList_nil] using hI.curHiddenPinned2V).writeBlocker hew
      (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)
      (fun a => by rw [hhid]) (fun p => by rw [hb.anchors_eq])), hrel⟩

/-- **WRAP-V-F (with the scope conjunct) keeps the EC `sim_inv`, given `fks_view_all` of the
    target** (class `wrapV`, `Env.FoldWrapVStep₀`; any side condition). -/
theorem Env.FoldWrapVStepM.keepsEC_m77B {Mb : Value → Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldWrapVStepM Mb D Δ Γ Ω Ω') (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' :=
  h.toEC_m72D.keepsEC_m77B hI hfva

end BorrowCheck.LLBCA

end
