module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesReal

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

/-! # The LL-HS/EC `sim_inv`: derived current-frame clauses and conversions (round m90I)

`reports/bc3-wI-m90.md` (round D1 of `reports/bc3-wD-m65.md`). Since round m90I `Env.SimInvariant`
stores only the landing clauses of the frames below the current one (`loansLandedOuter`,
`promiseLandedOuter`). This file gives:
* the **derived** current-frame clauses (LL-HS/EC): `Env.SimInvariant.loansLandedEC_m90I`,
  `Env.SimInvariant.promiseLandedEC_m90I` (no hypothesis: `Env.WellFormed` + `Env.HiddenWf` + the
  stored outer clause, by `Env.loansLandedHS_of_outer_m65D` / `Env.promiseLandedInvHS_of_outer_m67D`);
* the conversions with `Env.SimInvariantEC_m68D` (the statement of REAL), **without the bridge**:
  `Env.SimInvariant.toEC_m90I` (no held value) and `Env.SimInvariantEC_m68D.toSimInv_m90I`
  (`Env.SimInvariant.toEC_m68D` of `HidingShapesReal.lean` is bridge-free since round m102D; the
  temporary bridge `Env.SimKitOpen.landedBridge_m90I` is deleted, round m106I);
* REAL at a realized state: `Env.SimInvariantEC_m68D.oldLanding_m90I` (the old full clauses at a
  realized state with no held value, which is what a call entry reads). -/

variable {D : BC.DeclCtx}

/-- **`loans_landed` of the current frame, derived (LL-HS/EC)**: the stored outer clause and
    well-formedness give the restated `loans_landed` in full. -/
theorem Env.SimInvariant.loansLandedEC_m90I {Δ : TyVarCtx} {Γ : BC.LftCtx} {held : List Value}
    {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) :
    Env.LoansLandedHS_m65D D Γ (Env.consAnonList held Ω) :=
  Env.loansLandedHS_of_outer_m65D h.core.wellFormedAndLive.toWellFormed h.hiddenWf h.upWf
    h.loansLandedOuter

/-- **`promise_landed` of the current frame, derived (LL-HS/EC).** -/
theorem Env.SimInvariant.promiseLandedEC_m90I {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) :
    Env.PromiseLandedInvHS_m65D D Γ (Env.consAnonList held Ω) :=
  Env.promiseLandedInvHS_of_outer_m67D h.core.wellFormedAndLive.toWellFormed h.hiddenWf h.upWf
    h.promiseLandedOuter

/-- No held value: the restated `held_promise_landed` is vacuous. -/
theorem Env.HeldPromiseLandedHS_m65D.nil_m90I (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Env.HeldPromiseLandedHS_m65D D Γ [] Ω :=
  fun _ _ _ _ _ _ _ _ _ _ _ hk => by simp at hk

/-- **`sim_inv` (LL-HS/EC) is `Env.SimInvariantEC_m68D`**, with no held value, without the
    bridge (the current-frame clauses are derived). -/
theorem Env.SimInvariant.toEC_m90I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) : Env.SimInvariantEC_m68D D Δ Γ [] Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, h.hiddenPinned, h.pinnedLinks,
    h.frozenKillSteps, h.outerRevealedCovered, h.anchorsContained, h.varFrozen, h.hiddenPinned2,
    h.anchorsAcyclic, h.frozenKillSteps2, h.pmbAnchorsHidden, h.phiFoldExists, h.outerProtForms,
    h.frozenKillStepsRef, h.hiddenWfHeld, h.promiseLandedEC_m90I, h.loansLandedEC_m90I,
    h.outerProtKillForms, h.fksViewKillProt, h.outerProtKillFormsH,
    Env.HeldLoansLandedHS_m65D.nil D Γ Ω,
    Env.HeldPromiseLandedHS_m65D.nil_m90I D Γ Ω, h.fksViewHidUnprot, h.outerUnexposed,
    h.outerNFSyn, h.outerMbSyn, h.rbHiddenEq, h.upWf, h.curHiddenPinned2V, h.heldHiddenPinned2V⟩

/-- **`Env.SimInvariantEC_m68D` gives `sim_inv`** (any held list; the stored outer clauses are the
    second conjuncts of the EC clauses). -/
theorem Env.SimInvariantEC_m68D.toSimInv_m90I {Δ : TyVarCtx} {Γ : BC.LftCtx} {held : List Value}
    {Ω : Env} (h : Env.SimInvariantEC_m68D D Δ Γ held Ω) : Env.SimInvariant D Δ Γ held Ω :=
  ⟨h.core, h.closedCycles, h.borrowDepAcyclic, h.hiddenWf, h.hiddenPinned, h.pinnedLinks,
    h.frozenKillSteps, h.outerRevealedCovered, h.anchorsContained, h.varFrozen, h.hiddenPinned2,
    h.anchorsAcyclic, h.frozenKillSteps2, h.pmbAnchorsHidden, h.phiFoldExists, h.outerProtForms,
    h.frozenKillStepsRef, h.hiddenWfHeld, h.promiseLandedHS.2, h.loansLandedHS.2,
    h.outerProtKillForms, h.fksViewKillProt, h.outerProtKillFormsH, ⟨⟩, ⟨⟩, h.fksViewHidUnprot,
    h.outerUnexposed, h.outerNFSyn, h.outerMbSyn, h.rbHiddenEq, h.upWf, h.curHiddenPinned2V,
    h.heldHiddenPinned2V⟩

/-- **At a realized state with no held value, the old landing clauses hold** (what a call entry
    reads; `Env.LoansLandedHS_m65D.toOld`, `Env.PromiseLandedInvHS_m65D.toOld`). -/
theorem Env.SimInvariantEC_m68D.oldLanding_m90I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (hL : Env.HiddenRealized_m65D D Ω)
    (hP : Env.PromiseRealized_m65D D Ω) :
    Env.SimKitP3 D Γ [] Ω ∧ Env.SimKitPL D Γ [] Ω :=
  ⟨⟨h.loansLandedHS.toOld hL, Env.HeldLoansLanded.nil D Ω⟩,
    ⟨h.promiseLandedHS.toOld hP, Env.HeldPromiseLanded.nil D Ω⟩⟩

end BorrowCheck.LLBCA

end
