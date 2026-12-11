module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesUE126Step

@[expose] public section

/-! # The realization pass before a call, PROVED (round m126D)

Proof-only (`reports/bc3-wD-m126.md`, task C). The last hypotheses of the realization pass are
theorems: the content lift of ACT-LIFT (`Value.actLiftContentKept_m126D`, VGE with the rider at
F‴ₕ's contexts) and the two UNFOLD-ERASE rows (`Env.hideNtUnc_m126D`, `Env.botStructUnc_m126D`).
So the pass `Env.callRealize_m126D` has no hypothesis, and the former residue row
`Env.SimKitOpen.callRealize_m106I` (deleted from `Invariant.lean` in round m126D) is the theorem
`Env.SimInvariant.callRealize_m106I` (same name and statement as its former accessor; round m411A:
in `Environment/CallRealizeA411.lean`, on V1's pass). -/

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

/- Round m411A: `Env.SimInvariant.callRealize_m106I` and `Env.CallReady.ofPass_m407B` moved to
   `Environment/CallRealizeA411.lean` (downstream of V1's pass `Env.SimInvariant.callRealizeA11_m394B`,
   whose target `Env.NoHidDropCurA_m363I` is now the pass's last output). -/

end BorrowCheck.LLBCA

end
