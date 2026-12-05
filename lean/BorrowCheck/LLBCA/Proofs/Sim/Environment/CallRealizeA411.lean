module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.G1bJoint394

@[expose] public section

/-! # The call-time pass with V1's target, and the caller's readiness (round m411A)

Proof-only (`reports/bc3-wA-m411.md`; N1 of `reports/bc3-wI-m399.md`). The realization pass used at
a `call` / `callPtr` statement (`Env.SimInvariant.callRealize_m106I`, moved here from
`HidingShapesUE126Row.lean`: it is now downstream of V1's pass `Env.SimInvariant.callRealizeA11_m394B`)
returns V1's target `Env.NoHidDropCurA_m363I` (activated content included) as its last output, and
`Env.CallReady.ofPass_m407B` turns it into the caller's readiness `Env.CallReady` (V1's form since
round m411A). Same names and shapes as before, so the owner's `Statement.lean` is unchanged. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The realization pass before a call, carrying R10.3** (round m493B, R10.3 round I-b):
    `Env.SimInvariant.callRealize_m106I`'s outputs and, last, R10.3 at the realized state when it
    holds at the start (`Env.FoldedFieldsAtEmpty`: every class step of the pass carries its R10.3
    data under R10.3, `Env.passSide_step_m493B`). R10.3 is not stored in `sim_inv` yet (round III
    of `reports/bc3-wI-m488.md`); this is the implication the store will read. -/
theorem Env.SimInvariant.callRealizeFF_m493B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Env.LoansLanded D Γ Ω' ∧ Env.PromiseLandedInv D Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ Γ₀ : BC.LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) ∧
      Env.NoHidDropCurA_m363I D Δ Γ Ω' ∧
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω') := by
  obtain ⟨Ω', hr, hec, ⟨hto, hhid, hanc, hout⟩, ⟨hHR, hPR, hnd⟩, hvb, hff⟩ :=
    h.callRealizeA11_m394B
  exact ⟨Ω', hr, hec.toSim_m68D, hec.loansLandedHS.toOld hHR, hec.promiseLandedHS.toOld hPR,
    hto, hhid, hanc, hout, hvb.frozen, hnd, hff⟩

/-- **The realization pass before a call** (round m126D: PROVED; formerly the residue row
    `Env.SimKitOpen.callRealize_m106I`, round m106I, design `reports/bc3-wD-m65.md`, REAL; round
    m90I's "Call entry" route). Used only at a `call` / `callPtr` statement, as the leading
    reorganization of `statement_sim` and of the source-level statement step (callee bodies): at
    a call the caller's current frame becomes an outer frame of the callee, so the call entry needs
    the caller's **old** landing clauses, which `sim_inv` (LL-HS/EC) does not store. From `sim_inv`
    with no held value, a `Reorg` in the same context to a state `Ω'` with `sim_inv`, today's
    (pre-m90I) `Env.LoansLanded` and `Env.PromiseLandedInv` (current frame included), the same BC
    view, the same hidden lifetimes, anchor pairs and frames below the current one, and the var
    payloads frozen in any base context in which those of `Ω` are. Round m352A: one more output,
    the last conjunct, the pass's target at `Ω'`. Round m411A (`reports/bc3-wA-m411.md`, N1 of
    `reports/bc3-wI-m399.md`): the pass is V1's (`Env.SimInvariant.callRealizeA11_m394B`), its
    target `Env.NoHidDropCurA_m363I` (no site drop of a hidden current-frame subject, activated
    content included); it gives the caller's readiness `Env.CallReady` (`Env.CallReady.ofPass_m407B`),
    read by the callee's entry (`callee_entry`). Round m493B: the projection of
    `Env.SimInvariant.callRealizeFF_m493B` (same statement, so the owner's readers are unchanged). -/
theorem Env.SimInvariant.callRealize_m106I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Env.LoansLanded D Γ Ω' ∧ Env.PromiseLandedInv D Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ Γ₀ : BC.LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) ∧
      Env.NoHidDropCurA_m363I D Δ Γ Ω' := by
  obtain ⟨Ω', hr, hinv', hL, hP, hto, hhid, hanc, hout, hvar, hnd, -⟩ := h.callRealizeFF_m493B
  exact ⟨Ω', hr, hinv', hL, hP, hto, hhid, hanc, hout, hvar, hnd⟩

/-- **The call-time pass makes the caller ready for the callee's entry** (round m407B, owner
    decision 2026-11-30, option A; round m411A: V1's form): `Env.CallReady` from the pass's outputs
    at the realized state (`Env.SimInvariant.callRealize_m106I`: `sim_inv` and its last output, V1's
    target `Env.NoHidDropCurA_m363I`), by `Env.NoHidDropCurA_m363I.syn`. -/
theorem Env.CallReady.ofPass_m407B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hN : Env.NoHidDropCurA_m363I D Δ Γ Ω) :
    Env.CallReady D Γ Ω := by
  have hwf := hinv.core.wellFormedAndLive.toWellFormed
  have hhw : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  intro i x root P α₀ hi hb hs ha _ _
  exact hN.syn hwf hhw hi hb hs ha

end BorrowCheck.LLBCA

end
