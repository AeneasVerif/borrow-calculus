module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesUE126Step

@[expose] public section

/-! # The realization pass before a call, PROVED (round m126D)

Proof-only (`reports/bc3-wD-m126.md`, task C). The last hypotheses of the realization pass are
theorems: the content lift of ACT-LIFT (`Value.actLiftContentKept_m126D`, VGE with the rider at
F‴ₕ's contexts) and the two UNFOLD-ERASE rows (`Env.hideNtUnc_m126D`, `Env.botStructUnc_m126D`).
So the pass `Env.callRealize_m126D` has no hypothesis, and the former residue row
`Env.SimKitOpen.callRealize_m106I` (deleted from `Invariant.lean` in round m126D) is the theorem
`Env.SimInvariant.callRealize_m106I` below (same name and statement as its former accessor, moved
here because the pass files are downstream of `Invariant.lean`). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The open parts of the realization pass hold at every real state** (round m126D, proved):
    `hideNt` and `botStruct` (both kinds) by UNFOLD-ERASE. -/
theorem Env.FoldOpenNA_m121D.of_realState_m126D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) : Env.FoldOpenNA_m121D D Δ Γ Ω :=
  ⟨Env.hideNtUnc_m126D hs, fun _ _ _ _ _ _ _ _ _ _ => Env.botStructUnc_m126D hs⟩

/-- **The realization pass before a call** (round m126D, proved, no hypothesis):
    `Env.callRealize_m121D` with the content lift of ACT-LIFT (`Value.actLiftContentKept_m126D`)
    and the two UNFOLD-ERASE rows discharged. Round m352A (H2 of design C2-FD): also returns
    `Env.NoHidDropCur_m349I` at the realized state (`Env.CallRealizeECIN_m352A`). -/
theorem Env.callRealize_m126D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} :
    Env.CallRealizeECIN_m352A D Δ Γ (Env.VarBack_m119D Ω₀) Ω₀ :=
  Env.callRealize_m121D Value.actLiftContentKept_m126D fun _ hinv _ =>
    Env.FoldOpenNA_m121D.of_realState_m126D hinv.realState_m68D

/-- **The realization pass before a call** (round m126D: PROVED; formerly the residue row
    `Env.SimKitOpen.callRealize_m106I`, round m106I, design `reports/bc3-wD-m65.md`, REAL; round
    m90I's "Call entry" route). Used only at a `call` / `callPtr` statement, as the leading
    reorganization of `statement_sim` and of the source-level statement step (callee bodies): at
    a call the caller's current frame becomes an outer frame of the callee, so the call entry needs
    the caller's **old** landing clauses, which `sim_inv` (LL-HS/EC) does not store. From `sim_inv`
    with no held value, a `Reorg` in the same context to a state `Ω'` with `sim_inv`, today's
    (pre-m90I) `Env.LoansLanded` and `Env.PromiseLandedInv` (current frame included), the same BC
    view, the same hidden lifetimes, anchor pairs and frames below the current one, and the var
    payloads frozen in any base context in which those of `Ω` are. Proof: round m121D's row
    derivation `Env.SimInvariant.callRealize_of_m121D_m121D` with every hypothesis a theorem
    (`Value.actLiftContentKept_m126D`, `Env.FoldOpenNA_m121D.of_realState_m126D`).
    Round m352A (H2 of design C2-FD, `reports/bc3-wI-m349.md`): ONE MORE OUTPUT, the last conjunct
    — the pass's target `Env.NoHidDropCur_m349I` at `Ω'` (no fold drop of a hidden subject in the
    current frame; it gives `.entry`, the current-frame half of the callee's stored clause
    `outer_nf_syn` at the push, round H3). Its four call sites (`Statement.lean`,
    `Call/Source/SourceExecution.lean`) ignore it for now. Proof: `Env.callRealize_m126D`
    unpacked as in `Env.SimInvariant.callRealize_of_m121D_m121D`. -/
theorem Env.SimInvariant.callRealize_m106I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Env.LoansLanded D Γ Ω' ∧ Env.PromiseLandedInv D Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ Γ₀ : BC.LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) ∧
      Env.NoHidDropCur_m349I D Δ Γ Ω' := by
  obtain ⟨Ω', hr, hec, hHR, hPR, hto, hhid, hanc, hout, -, -, hvb, hnd⟩ :=
    Env.callRealize_m126D h.toEC_m90I
  exact ⟨Ω', hr, hec.toSim_m68D, hec.loansLandedHS.toOld hHR, hec.promiseLandedHS.toOld hPR,
    hto, hhid, hanc, hout, hvb.frozen, hnd⟩

end BorrowCheck.LLBCA

end
