module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesWire90
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRes102c
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx113Pass
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx116Pass
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx119Pass

/-! # The realization row from the realization pass (round m106I)

The row `Env.SimKitOpen.callRealize_m106I` (accessor `Env.SimInvariant.callRealize_m106I`, used
before every call statement) is **kernel-checked** to follow from round m102D's pass
`Env.callRealize_m102D` and its named open hypotheses, plus one hypothesis outside REAL's statement
(`hvar`, var payloads). This file is that reduction; nothing uses it as a hypothesis source (the
row stays an open row of `Env.SimKitOpen`): it pins down exactly what the row owes.

Round m113C: the same reduction from the NEWEST pass, `Env.callRealize_m113C`
(`Env.SimInvariant.callRealize_of_m113C_m113C`); its hypothesis list is the shortest so far
(no `botIdx`, no `contentFold`, and `hideNt` / `botStruct` only in the uncovered case).

Round m116C: the same reduction from `Env.callRealize_m116C`
(`Env.SimInvariant.callRealize_of_m116C_m116C`), whose fold hypotheses are narrowed further (the
reader-free cases proved by round m91D's replay, under two pure-BC replay hypotheses). Its
docstring carries the row's current hypothesis list (the row's own docstring in `Invariant.lean`
was not edited this round: that file is being changed concurrently by the conjunct swap in `w4`).

Round m119D: the same reduction from `Env.callRealize_m119D`
(`Env.SimInvariant.callRealize_of_m119D_m119D`): **no `hkeep`, no side invariant, no `hvar`**
(the first is the theorem `Env.realStepKeeps_m76D_m119D`, the last follows from the pass, which
keeps every variable node, `Env.RealStepClass_m75D.varBack_m119D`).

Round m121D: the two pure-BC hypotheses of `Env.callRealize_m119D` are round m117C's theorems
(`Env.SimInvariant.callRealize_of_fo_m121D`, `HidingShapesDesign117.lean`, from
`Env.FoldOpen_m116C` only), and `act` is closed by ACT-LIFT: the row's current derivation is
`Env.SimInvariant.callRealize_of_m121D_m121D` (`HidingShapesActLift121.lean`), from the
value-level `Value.ActLiftContentKept_m121D` and `Env.FoldOpenNA_m121D` (`hideNt`,
`botStruct`).

Round m126D: every hypothesis is a theorem (`Value.actLiftContentKept_m126D`,
`Env.hideNtUnc_m126D`, `Env.botStructUnc_m126D`); the pass `Env.callRealize_m126D` has none, the
row `Env.SimKitOpen.callRealize_m106I` is DELETED and its accessor
`Env.SimInvariant.callRealize_m106I` is a theorem (`HidingShapesUE126Row.lean`). The reductions
of this file are historical. -/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The row `Env.SimKitOpen.callRealize_m106I` from `Env.callRealize_m102D`** (round m106I,
    proved). The hypotheses are those of `Env.callRealize_m102D` (verdicts in its docstring and in
    `Env.FoldOpen_m102D`'s): `hkeep` (`Env.RealStepKeeps_m76D`), the side invariant `I` with `hI`,
    `h₀` (admissible at `I := fun _ => True`), `hO` (`Env.FoldOpen_m102D`: `hideNt`, `botIdx`,
    `act`, `contentFold`); and `hvar`: at the realized state (a `Reorg` from `Ω` keeping the BC view,
    the hidden lifetimes, the anchor pairs and the frames below), the var payloads are frozen in
    every base context in which those of `Ω` are. REAL's statement (`Env.CallRealizeEC_m68D`) does
    not track var payloads; `hvar` is TRUE-argued (the pass never builds or rewrites a `.var`
    payload). The conversion back to `sim_inv` is `Env.SimInvariantEC_m68D.toSim_m68D`; the old
    clauses are `Env.LoansLandedHS_m65D.toOld` / `Env.PromiseLandedInvHS_m65D.toOld` at the realized
    state. -/
theorem Env.SimInvariant.callRealize_of_m102D_m106I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (I : Env → Prop)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω₁ Ω₂, Env.SimInvariantEC_m68D D Δ Γ [] Ω₁ → I Ω₁ →
      Env.RealStepClass_m75D D Δ Γ Ω₁ Ω₂ → I Ω₂) (h₀ : I Ω)
    (hO : ∀ Ω₁, Env.SimInvariantEC_m68D D Δ Γ [] Ω₁ → I Ω₁ → Env.RealRel_m68D Ω Ω₁ →
      Env.FoldOpen_m102D D Δ Γ Ω₁)
    (hvar : ∀ Ω', Reorg D Δ Γ Ω Γ Ω' →
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧ Ω'.outFrames = Ω.outFrames →
      ∀ Γ₀ : BC.LftCtx,
      (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
      ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Env.LoansLanded D Γ Ω' ∧ Env.PromiseLandedInv D Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.outFrames = Ω.outFrames ∧
      ∀ Γ₀ : BC.LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  obtain ⟨Ω', hr, hec, hHR, hPR, hto, hhid, hanc, hout, -, -⟩ :=
    Env.callRealize_m102D I hkeep hI h₀ hO h.toEC_m90I
  exact ⟨Ω', hr, hec.toSim_m68D, hec.loansLandedHS.toOld hHR, hec.promiseLandedHS.toOld hPR,
    hto, hhid, hanc, hout, hvar Ω' hr ⟨hto, hhid, hanc, hout⟩⟩

/-- **The row `Env.SimKitOpen.callRealize_m106I` from the newest pass `Env.callRealize_m113C`**
    (round m113C, proved). The hypotheses are exactly the remaining open ones (verdicts in
    `Env.callRealize_m113C`'s and `Env.FoldOpen_m113C`'s docstrings):
    * `hkeep` — `Env.RealStepKeeps_m76D` (open: `fks_view_all` of the target; rider R1);
    * the side invariant `I`, `hI`, `h₀` (admissible at `I := fun _ => True`);
    * `hO` — `Env.FoldOpen_m113C`: `hideNt` (`Env.HideNtUncov_m113C`, TRUE-argued), `botStruct`
      (`Env.BotStructUncov_m113C`, both kinds, TRUE-argued), `act` (both kinds, TRUE-argued);
    * `hvar` — var payloads of the realized state (TRUE-argued, as in
      `Env.SimInvariant.callRealize_of_m102D_m106I`). -/
theorem Env.SimInvariant.callRealize_of_m113C_m113C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (I : Env → Prop)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω₁ Ω₂, Env.SimInvariantEC_m68D D Δ Γ [] Ω₁ → I Ω₁ →
      Env.RealStepClass_m75D D Δ Γ Ω₁ Ω₂ → I Ω₂) (h₀ : I Ω)
    (hO : ∀ Ω₁, Env.SimInvariantEC_m68D D Δ Γ [] Ω₁ → I Ω₁ → Env.RealRel_m68D Ω Ω₁ →
      Env.FoldOpen_m113C D Δ Γ Ω₁)
    (hvar : ∀ Ω', Reorg D Δ Γ Ω Γ Ω' →
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧ Ω'.outFrames = Ω.outFrames →
      ∀ Γ₀ : BC.LftCtx,
      (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
      ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Env.LoansLanded D Γ Ω' ∧ Env.PromiseLandedInv D Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.outFrames = Ω.outFrames ∧
      ∀ Γ₀ : BC.LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  obtain ⟨Ω', hr, hec, hHR, hPR, hto, hhid, hanc, hout, -, -⟩ :=
    Env.callRealize_m113C I hkeep hI h₀ hO h.toEC_m90I
  exact ⟨Ω', hr, hec.toSim_m68D, hec.loansLandedHS.toOld hHR, hec.promiseLandedHS.toOld hPR,
    hto, hhid, hanc, hout, hvar Ω' hr ⟨hto, hhid, hanc, hout⟩⟩

/-- **The row `Env.SimKitOpen.callRealize_m106I` from the newest pass `Env.callRealize_m116C`**
    (round m116C, proved). **This is the row's current hypothesis list** (it supersedes the list in
    the docstring of `Env.SimKitOpen.callRealize_m106I` / its accessor in `Invariant.lean`, which
    still names round m113C's list; that file was left untouched this round because the
    `fks_view_all` conjunct swap edits it concurrently). Verdicts in `Env.callRealize_m116C`'s and
    `Env.FoldOpen_m116C`'s docstrings:
    * `hkeep` — `Env.RealStepKeeps_m76D` (open: the kill-step conjunct of the target; rider R1);
    * the side invariant `I`, `hI`, `h₀` (admissible at `I := fun _ => True`);
    * `hA` — `BC.ForgetReplayStruct_m101C` (pure BC, TRUE-argued; enums proved);
    * `hS` — `BC.CoreReplayWF_m91D` (pure BC, TRUE-argued);
    * `hO` — `Env.FoldOpen_m116C`: `hideNt` (`Env.HideNtUnc_m116C`), `botStruct`
      (`Env.BotStructUnc_m116C`, both kinds): a nested structure uncovered by the derivation's
      index with a covered index reader in a stored type or a nested fold of a field
      (TRUE-argued: type-level hide H3, innermost-first unfold); `act` (`Env.ActRes_m116C`, both
      kinds): Activate whose guard is not at `∅`, with no covered visible loan in the content, and
      misaligned (target-only / lengthened loan above the reservation: rounds A2b / A1) or with
      such a reader in the content (TRUE-argued; crates O1ACT, R-ACT);
    * `hvar` — var payloads of the realized state (TRUE-argued, as in
      `Env.SimInvariant.callRealize_of_m102D_m106I`). -/
theorem Env.SimInvariant.callRealize_of_m116C_m116C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (I : Env → Prop)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω₁ Ω₂, Env.SimInvariantEC_m68D D Δ Γ [] Ω₁ → I Ω₁ →
      Env.RealStepClass_m75D D Δ Γ Ω₁ Ω₂ → I Ω₂) (h₀ : I Ω)
    (hA : BC.ForgetReplayStruct_m101C D Δ.toBC) (hS : BC.CoreReplayWF_m91D D Δ.toBC)
    (hO : ∀ Ω₁, Env.SimInvariantEC_m68D D Δ Γ [] Ω₁ → I Ω₁ → Env.RealRel_m68D Ω Ω₁ →
      Env.FoldOpen_m116C D Δ Γ Ω₁)
    (hvar : ∀ Ω', Reorg D Δ Γ Ω Γ Ω' →
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧ Ω'.outFrames = Ω.outFrames →
      ∀ Γ₀ : BC.LftCtx,
      (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
      ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Env.LoansLanded D Γ Ω' ∧ Env.PromiseLandedInv D Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.outFrames = Ω.outFrames ∧
      ∀ Γ₀ : BC.LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  obtain ⟨Ω', hr, hec, hHR, hPR, hto, hhid, hanc, hout, -, -⟩ :=
    Env.callRealize_m116C I hkeep hI h₀ hA hS hO h.toEC_m90I
  exact ⟨Ω', hr, hec.toSim_m68D, hec.loansLandedHS.toOld hHR, hec.promiseLandedHS.toOld hPR,
    hto, hhid, hanc, hout, hvar Ω' hr ⟨hto, hhid, hanc, hout⟩⟩

/-- **The row `Env.SimKitOpen.callRealize_m106I` from the newest pass `Env.callRealize_m119D`**
    (round m119D, proved; superseded by `Env.SimInvariant.callRealize_of_m121D_m121D`, which
    discharges `hA` and `hS`). Hypotheses (verdicts in
    `Env.callRealize_m119D`'s and `Env.FoldOpen_m116C`'s docstrings):
    * `hA` — `BC.ForgetReplayStruct_m101C` (pure BC, TRUE-argued; enums proved);
    * `hS` — `BC.CoreReplayWF_m91D` (pure BC, TRUE-argued);
    * `hO` — `Env.FoldOpen_m116C` at the EC states related to the start: `hideNt`
      (`Env.HideNtUnc_m116C`), `botStruct` (`Env.BotStructUnc_m116C`, both kinds), `act`
      (`Env.ActRes_m116C`, both kinds), all TRUE-argued.
    No longer asked: `hkeep` (theorem `Env.realStepKeeps_m76D_m119D`), the side invariant `I`,
    `hvar` (the realized state's variable nodes are the start's, `Env.VarBack_m119D.frozen`). -/
theorem Env.SimInvariant.callRealize_of_m119D_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hA : BC.ForgetReplayStruct_m101C D Δ.toBC) (hS : BC.CoreReplayWF_m91D D Δ.toBC)
    (hO : ∀ Ω₁, Env.SimInvariantEC_m68D D Δ Γ [] Ω₁ → Env.RealRel_m68D Ω Ω₁ →
      Env.FoldOpen_m116C D Δ Γ Ω₁)
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Env.LoansLanded D Γ Ω' ∧ Env.PromiseLandedInv D Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.outFrames = Ω.outFrames ∧
      ∀ Γ₀ : BC.LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  obtain ⟨Ω', hr, hec, hHR, hPR, hto, hhid, hanc, hout, -, -, hvb⟩ :=
    Env.callRealize_m119D hA hS hO h.toEC_m90I
  exact ⟨Ω', hr, hec.toSim_m68D, hec.loansLandedHS.toOld hHR, hec.promiseLandedHS.toOld hPR,
    hto, hhid, hanc, hout, hvb.frozen⟩

end BorrowCheck.LLBCA

end
