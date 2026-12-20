module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesSpineLow
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesInv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassNormLoan
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3Exposed

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

/-! # REAL, the realization pass before a call, proved piecewise (round m68D)

`reports/bc3-wD-m68.md`. Design LL-HS/EC (`reports/bc3-wD-m65.md`, `reports/bc3-atk-ec.md`,
`reports/bc3-wD-m67.md`): in the current frame `loans_landed` / `promise_landed` are asked with
the hiding-shape disjunct (`Env.LoansLandedHS_m65D`, `Env.PromiseLandedInvHS_m65D`); before a call a
block-level `Reorg` of the current frame *realizes* every hiding shape above a hidden subject, after
which the present clauses hold (`Env.LoansLandedHS_m65D.toOld`, `Env.PromiseLandedInvHS_m65D.toOld`).
That obligation is REAL (`Env.CallRealize_m67D`). Additive; nothing here is used by the build.

Contents:
* **The pass** (proved): `reorgPass_m68D` (a `Reorg` run by strong induction on a measure) and
  `Env.callRealize_of_phases_m68D` (the hidden half, then the promise half keeping it).
* **The EC invariant** `Env.SimInvariantEC_m68D` (the conjuncts of the pre-D1 `Env.SimInvariant`
  with the four landing conjuncts replaced by their LL-HS/EC forms), with the conversions
  `Env.SimInvariant.toEC_m68D` and `Env.SimInvariantEC_m68D.toSim_m68D` (proved; round m102D:
  both bridge-free, no held value, built by named fields). The full REAL is
  `Env.CallRealizeEC_m68D` (statement; verdict in its docstring). (Round m102D deleted
  `Env.callRealize_of_simInv_m68D`, which read the old clauses through round m90I's bridge.)
* **The generic transport of the EC landing clauses** across a step that keeps the frames below
  (proved, plan item B1 of `bc3-wD-m65.md`): `Env.OuterLanded_m65D.of_outer_eq_m68D`,
  `Env.OuterPromiseLanded_m68D.of_outer_eq_m68D`, `Env.landingHS_of_outer_eq_m68D`.
* **The DEAD-RIGHT-F realization step in the EC world** (proved,
  `Env.FoldDeadRightStep.real_m68D`): a current-frame DEAD-RIGHT-F step is a `Reorg` keeping the BC
  view, the hidden lifetimes, the anchors, the frames below, the structural invariants, the EC
  landing clauses and P3-X (`Env.TrackedUncrossableX`, for every family: the attacker's residual
  doubt (iii), `hXp`, does not arise for current-frame steps), and lowering `openMbCount`; the
  subjects below the new dead borrow are realized (`Value.landedAt_below_deadMut_m68D`).
* **The reduction of REAL to two open obligations** (proved): `Env.callRealizeEC_of_cover_m68D`
  (the full REAL from per-phase step existence), `Env.hiddenPhase_of_cover_m68D` (the hidden phase
  from the coverage `Env.RealCover_m68D` and the per-class preservation
  `Env.RealStepKeeps_m68D`, both open, verdicts in their docstrings), `Env.hiddenPhaseDR_m68D`
  (the hidden phase when DEAD-RIGHT-F alone covers, everything else proved).
* **Existence** (the open part): the structural `deadMut` slice and the loan-spine slice reduce to
  the existing lemmas `Env.FoldDeadRightAt.of_deadRightAlong` / `Env.FoldDeadRightAt.of_loanLeaf`
  (`Env.realDeadMut_struct_m68D`, `Env.realDeadMut_loan_m68D`); what is missing is the selection
  (an unrealized subject lies below an instance of some slice) and the other slices. -/

variable {D : BC.DeclCtx}

/-! ## The pass -/

/-- **A `Reorg` run by a measure**: if every state of an invariant `I` that misses the goal has a
    `Reorg` step (in a fixed context `Γ`) to a state of `I` of smaller measure, then from every
    state of `I` a `Reorg` reaches a state of `I` meeting the goal. -/
theorem reorgPass_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} (Goal I : Env → Prop) (μ : Env → Nat)
    (hstep : ∀ Ω, I Ω → ¬ Goal Ω → ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ I Ω' ∧ μ Ω' < μ Ω) :
    ∀ Ω, I Ω → ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ I Ω' ∧ Goal Ω' := by
  intro Ω
  induction hn : μ Ω using Nat.strong_induction_on generalizing Ω with
  | _ n ih =>
      intro hI
      by_cases hg : Goal Ω
      · exact ⟨Ω, .refl, hI, hg⟩
      · obtain ⟨Ω₁, hr, hI₁, hlt⟩ := hstep Ω hI hg
        obtain ⟨Ω₂, hr₂, hI₂, hg₂⟩ := ih (μ Ω₁) (hn ▸ hlt) Ω₁ rfl hI₁
        exact ⟨Ω₂, hr.trans hr₂, hI₂, hg₂⟩

/-- **REAL from its two phases**: a hidden phase (measure `μ₁`) reaching
    `Env.HiddenRealized_m65D`, then a promise phase (measure `μ₂`) whose steps keep it, reaching
    `Env.PromiseRealized_m65D`. The invariant `I` carries what the simulation needs (for the
    full REAL, `Env.SimInvariantEC_m68D` and the relation to the start state). -/
theorem Env.callRealize_of_phases_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} (I : Env → Prop)
    (μ₁ μ₂ : Env → Nat)
    (hL : ∀ Ω, I Ω → ¬ Env.HiddenRealized_m65D D Ω →
      ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ I Ω' ∧ μ₁ Ω' < μ₁ Ω)
    (hP : ∀ Ω, I Ω → Env.HiddenRealized_m65D D Ω → ¬ Env.PromiseRealized_m65D D Ω →
      ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ (I Ω' ∧ Env.HiddenRealized_m65D D Ω') ∧ μ₂ Ω' < μ₂ Ω) :
    ∀ Ω, I Ω → ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ I Ω' ∧ Env.HiddenRealized_m65D D Ω' ∧
      Env.PromiseRealized_m65D D Ω' := by
  intro Ω hI
  obtain ⟨Ω₁, hr₁, hI₁, hh₁⟩ := reorgPass_m68D (Δ := Δ) (Γ := Γ) (Env.HiddenRealized_m65D D) I μ₁
    hL Ω hI
  obtain ⟨Ω₂, hr₂, ⟨hI₂, hh₂⟩, hp₂⟩ := reorgPass_m68D (Δ := Δ) (Γ := Γ)
    (Env.PromiseRealized_m65D D) (fun E => I E ∧ Env.HiddenRealized_m65D D E) μ₂
    (fun E hE hg => hP E hE.1 hE.2 hg) Ω₁ ⟨hI₁, hh₁⟩
  exact ⟨Ω₂, hr₁.trans hr₂, hI₂, hh₂, hp₂⟩

/-- `Env.CallRealize_m67D` from the two phases (no invariant carried). -/
theorem Env.callRealize_m67D_of_phases_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} (I : Env → Prop)
    (μ₁ μ₂ : Env → Nat)
    (hL : ∀ Ω, I Ω → ¬ Env.HiddenRealized_m65D D Ω →
      ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ I Ω' ∧ μ₁ Ω' < μ₁ Ω)
    (hP : ∀ Ω, I Ω → Env.HiddenRealized_m65D D Ω → ¬ Env.PromiseRealized_m65D D Ω →
      ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ (I Ω' ∧ Env.HiddenRealized_m65D D Ω') ∧ μ₂ Ω' < μ₂ Ω)
    {Ω : Env} (hI : I Ω) : Env.CallRealize_m67D D Δ Γ Ω := by
  obtain ⟨Ω', hr, -, hh, hp⟩ := Env.callRealize_of_phases_m68D I μ₁ μ₂ hL hP Ω hI
  exact ⟨Γ, Ω', hr, hh, hp⟩

/-! ## Today's invariant -/

/-- The present `loans_landed` gives the realized hidden clause. -/
theorem Env.LoansLanded.hiddenRealized_m68D {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.LoansLanded D Γ Ω) : Env.HiddenRealized_m65D D Ω :=
  fun i x root P α₀ hb hs _ hh => h i x root P α₀ hb hs (.inl hh)

/-- The present `promise_landed` gives the realized promise clause. -/
theorem Env.PromiseLandedInv.promiseRealized_m68D {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.PromiseLandedInv D Γ Ω) : Env.PromiseRealized_m65D D Ω :=
  fun i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr _ hs hx hl ha =>
    h i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr (.inl hs) hx hl (.inl ha)

/- Round m102D: `Env.callRealize_of_simInv_m68D` ("under the pre-D1 `sim_inv`, REAL holds by
   `Reorg.refl`") is deleted: since round m90I (D1) `Env.SimInvariant` no longer stores the old
   current-frame landing clauses, and its proof read them through the temporary bridge row
   `Env.SimKitOpen.landedBridge_m90I` (no user). -/

/-! ## The EC invariant (the target of the swap D1 of `bc3-wD-m65.md`) -/

/-- **`sim_inv` with the LL-HS/EC landing conjuncts** (statement for REAL; not adopted). The
    fields of `Env.SimInvariant` in order, with `promiseLanded`, `loansLanded`, `heldLoansLanded`,
    `heldPromiseLanded` replaced by `Env.PromiseLandedInvHS_m65D`, `Env.LoansLandedHS_m65D`,
    `Env.HeldLoansLandedHS_m65D`, `Env.HeldPromiseLandedHS_m65D`. -/
structure Env.SimInvariantEC_m68D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (held : List Value) (Ω : Env) : Prop where
  core : Env.CoreSimInvariant D Δ Γ held Ω
  closedCycles : Env.ClosedCycles (Env.consAnonList held Ω)
  borrowDepAcyclic : (Env.consAnonList held Ω).BorrowDepAcyclic
  hiddenWf : Env.HiddenWf Γ (Env.consAnonList held Ω)
  hiddenPinned : Env.HiddenPinned Γ (Env.consAnonList held Ω)
  pinnedLinks : Env.PinnedLinks D Δ Γ (Env.consAnonList held Ω)
  frozenKillSteps : Env.FrozenKillStepsHeld D Δ Γ held.length (Env.consAnonList held Ω)
  outerRevealedCovered : Env.OuterRevealedCovered D Δ Γ (Env.consAnonList held Ω)
  anchorsContained : Env.AnchorsContained Γ (Env.consAnonList held Ω)
  varFrozen : Env.VarPayloadsFrozen Γ (Env.consAnonList held Ω)
  hiddenPinned2 : Env.HiddenPinned2W Γ (Env.consAnonList held Ω)
  anchorsAcyclic : Env.AnchorsAcyclicW (Env.consAnonList held Ω)
  frozenKillSteps2 : Env.FrozenKillSteps2W D Δ Γ held.length (Env.consAnonList held Ω)
  pmbAnchorsHidden : Env.PmbAnchorsHidden Γ (Env.consAnonList held Ω)
  phiFoldExists : Env.PhiFoldExists (Env.consAnonList held Ω)
  outerProtForms : Env.OuterProtForms D Δ Γ (Env.consAnonList held Ω)
  frozenKillStepsRef : Env.FrozenKillStepsHeldH D Δ Γ held.length (Env.consAnonList held Ω)
  hiddenWfHeld : Env.HeldHiddenWf held Ω
  /-- LL-HS/EC `promise_landed`. -/
  promiseLandedHS : Env.PromiseLandedInvHS_m65D D Γ (Env.consAnonList held Ω)
  /-- LL-HS/EC `loans_landed`. -/
  loansLandedHS : Env.LoansLandedHS_m65D D Γ (Env.consAnonList held Ω)
  outerProtKillForms : Env.OuterProtKillForms D Δ Γ (Env.consAnonList held Ω)
  fksViewKillProt : Env.FksViewKillProt D Δ Γ (Env.consAnonList held Ω)
  /-- P2-K-H (round m287A): the field `Env.SimInvariant.outerProtKillFormsH`. -/
  outerProtKillFormsH : Env.OuterProtKillFormsH_m281I D Δ Γ (Env.consAnonList held Ω)
  /-- LL-HS/EC `held_loans_landed`. -/
  heldLoansLandedHS : Env.HeldLoansLandedHS_m65D D Γ held Ω
  /-- LL-HS/EC `held_promise_landed`. -/
  heldPromiseLandedHS : Env.HeldPromiseLandedHS_m65D D Γ held Ω
  /-- F‴ₕ (round m119D, port G3 of `reports/bc3-wD-m114.md`): the conjunct
      `Env.SimInvariant.fksViewHidUnprot`; before, `Env.FksViewAll` (FALSE at reachable states). -/
  fksViewHidUnprot : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList held Ω)
  /-- `outer_unexposed` (round m252B, m238I's R2): the field `Env.SimInvariant.outerUnexposed`,
      kept by the realization steps (current-frame steps: the frames below and the anchor pairs
      are kept). -/
  outerUnexposed : Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω)
  /-- `outer_nf_syn` (round m352A): the field `Env.SimInvariant.outerNFSyn`, kept by the
      realization steps (current-frame steps: the frames below, the hidden lifetimes and the anchor
      pairs are kept, `Env.OuterNFSyn_m349I.of_outerSame`). -/
  outerNFSyn : Env.OuterNFSyn_m349I Γ (Env.consAnonList held Ω)
  /-- `outer_mb_syn` (round m364A): the field `Env.SimInvariant.outerMbSyn`, kept by the
      realization steps (current-frame steps: the frames below, the hidden lifetimes and the anchor
      pairs are kept, `Env.OuterMbSyn_m353I.of_outerSame`). -/
  outerMbSyn : Env.OuterMbSyn_m353I Γ (Env.consAnonList held Ω)
  /-- `rb_hidden_eq` (round m418B): the field `Env.SimInvariant.rbHiddenEq`, kept by the
      call-time pass (its steps keep the reserved borrows and the hidden lifetimes). -/
  rbHiddenEq : Env.RbHiddenEq (Env.consAnonList held Ω)
  /-- `up_wf(Γ, Ω_H)`. -/
  upWf : Env.UpWf Γ (Env.consAnonList held Ω)
  /-- `hidden_pinned(Γ, Ω_H)`, conjunct 3 (`Env.CurHiddenPinned2V`). -/
  curHiddenPinned2V : Env.CurHiddenPinned2V Γ (Env.consAnonList held Ω)
  /-- Held-value twin of `curHiddenPinned2V`. -/
  heldHiddenPinned2V : Env.HeldHiddenPinned2V Γ held Ω

/-- **`sim_inv` gives the EC one** (no held value; round m102D: bridge-free). The current-frame
    EC clauses are derived from well-formedness and the stored clauses of the frames below
    (`Env.loansLandedHS_of_outer_m65D`, `Env.promiseLandedInvHS_of_outer_m67D`, as round m90I's
    `Env.SimInvariant.toEC_m90I`, `HidingShapesWire90.lean`, which imports this file); the held
    clauses are vacuous. Before round m102D this lemma was stated for any held list and read the
    old clauses through the temporary bridge row `Env.SimKitOpen.landedBridge_m90I`. -/
theorem Env.SimInvariant.toEC_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) : Env.SimInvariantEC_m68D D Δ Γ [] Ω where
  core := h.core
  closedCycles := h.closedCycles
  borrowDepAcyclic := h.borrowDepAcyclic
  hiddenWf := h.hiddenWf
  hiddenPinned := h.hiddenPinned
  pinnedLinks := h.pinnedLinks
  frozenKillSteps := h.frozenKillSteps
  outerRevealedCovered := h.outerRevealedCovered
  anchorsContained := h.anchorsContained
  varFrozen := h.varFrozen
  hiddenPinned2 := h.hiddenPinned2
  anchorsAcyclic := h.anchorsAcyclic
  frozenKillSteps2 := h.frozenKillSteps2
  pmbAnchorsHidden := h.pmbAnchorsHidden
  phiFoldExists := h.phiFoldExists
  outerProtForms := h.outerProtForms
  frozenKillStepsRef := h.frozenKillStepsRef
  hiddenWfHeld := h.hiddenWfHeld
  promiseLandedHS := Env.promiseLandedInvHS_of_outer_m67D h.core.wellFormedAndLive.toWellFormed
    h.hiddenWf h.upWf h.promiseLandedOuter
  loansLandedHS := Env.loansLandedHS_of_outer_m65D h.core.wellFormedAndLive.toWellFormed
    h.hiddenWf h.upWf h.loansLandedOuter
  outerProtKillForms := h.outerProtKillForms
  fksViewKillProt := h.fksViewKillProt
  outerProtKillFormsH := h.outerProtKillFormsH
  heldLoansLandedHS := Env.HeldLoansLandedHS_m65D.nil D Γ Ω
  heldPromiseLandedHS := fun _ _ _ _ _ _ _ _ _ _ _ hk => by simp at hk
  fksViewHidUnprot := h.fksViewHidUnprot
  outerUnexposed := h.outerUnexposed
  outerNFSyn := h.outerNFSyn
  outerMbSyn := h.outerMbSyn
  rbHiddenEq := h.rbHiddenEq
  upWf := h.upWf
  curHiddenPinned2V := h.curHiddenPinned2V
  heldHiddenPinned2V := h.heldHiddenPinned2V

/-- **The EC `sim_inv` gives `sim_inv`** (no held value). Round m102D: since round m90I (D1)
    `Env.SimInvariant` stores only the clauses of the frames below the current one, which are the
    second conjuncts of the EC clauses, so no realization hypothesis is needed (before, this lemma
    asked `HiddenRealized` / `PromiseRealized` and stored the old clauses). The invariant is built
    by **named fields**: the two placeholder fields `heldLoansLandedEC` / `heldPromiseLandedEC`
    (`Env.HeldLandingDerived`) are the two lines to delete when the owner of `Invariant.lean`
    removes them. -/
theorem Env.SimInvariantEC_m68D.toSim_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariantEC_m68D D Δ Γ [] Ω) : Env.SimInvariant D Δ Γ [] Ω where
  core := h.core
  closedCycles := h.closedCycles
  borrowDepAcyclic := h.borrowDepAcyclic
  hiddenWf := h.hiddenWf
  hiddenPinned := h.hiddenPinned
  pinnedLinks := h.pinnedLinks
  frozenKillSteps := h.frozenKillSteps
  outerRevealedCovered := h.outerRevealedCovered
  anchorsContained := h.anchorsContained
  varFrozen := h.varFrozen
  hiddenPinned2 := h.hiddenPinned2
  anchorsAcyclic := h.anchorsAcyclic
  frozenKillSteps2 := h.frozenKillSteps2
  pmbAnchorsHidden := h.pmbAnchorsHidden
  phiFoldExists := h.phiFoldExists
  outerProtForms := h.outerProtForms
  frozenKillStepsRef := h.frozenKillStepsRef
  hiddenWfHeld := h.hiddenWfHeld
  promiseLandedOuter := h.promiseLandedHS.2
  loansLandedOuter := h.loansLandedHS.2
  outerProtKillForms := h.outerProtKillForms
  fksViewKillProt := h.fksViewKillProt
  outerProtKillFormsH := h.outerProtKillFormsH
  heldLoansLandedEC := ⟨⟩
  heldPromiseLandedEC := ⟨⟩
  fksViewHidUnprot := h.fksViewHidUnprot
  outerUnexposed := h.outerUnexposed
  outerNFSyn := h.outerNFSyn
  outerMbSyn := h.outerMbSyn
  rbHiddenEq := h.rbHiddenEq
  upWf := h.upWf
  curHiddenPinned2V := h.curHiddenPinned2V
  heldHiddenPinned2V := h.heldHiddenPinned2V

/-- **REAL, full statement (LL-HS/EC; not proved).** From the EC `sim_inv` (no held value: a
    block-level `Reorg` runs between statements), a `Reorg` in the same context reaches a state
    that is realized (so `Env.SimInvariantEC_m68D.toSim_m68D` gives today's `sim_inv` for the call
    entry) and that the simulation relates to the same BC state: the BC view, the hidden lifetimes,
    the anchor pairs and the frames below the current one are unchanged, P3D and P3-X
    (`Env.TrackedUncrossableX`, every family) are kept. The relation to BC needs nothing more:
    `reorganization_sim` returns `Ω'.toBCWithSymbolicIds ν = Ω_r'`, a function of `Ω'.toBC`.

    Verdict: **UNKNOWN**. Proved pieces: the pass (`Env.callRealize_of_phases_m68D`), the
    DEAD-RIGHT-F step class (`Env.FoldDeadRightStep.real_m68D`: every listed relation, the EC landing
    clauses and the structural part of `sim_inv`; the other conjuncts of `sim_inv` are TRUE-argued,
    `Env.RetargetFacts.simInvariantKept`'s proof reads the landing conjuncts only through its
    `hllf` argument); open: the existence of a step at every unrealized state (the
    `Env.Real*_m68D` obligations below), and the de-reservation / `bot` step classes. -/
def Env.CallRealizeEC_m68D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  Env.SimInvariantEC_m68D D Δ Γ [] Ω →
  ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
    Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
    Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
    Ω'.outFrames = Ω.outFrames ∧
    (∀ L Φ : Nat → Finset Lifetime, Env.P3D D L Φ Ω → Env.P3D D L Φ Ω') ∧
    (∀ L Φ : Nat → Finset Lifetime, Env.TrackedUncrossableX D L Φ Ω →
      Env.TrackedUncrossableX D L Φ Ω')

/-- The full REAL gives `Env.CallRealize_m67D` and today's `sim_inv` at the realized state. -/
theorem Env.CallRealizeEC_m68D.toSim_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hR : Env.CallRealizeEC_m68D D Δ Γ Ω) (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Env.CallRealize_m67D D Δ Γ Ω := by
  obtain ⟨Ω', hr, hinv', hL, hP, hto, -⟩ := hR hinv
  exact ⟨Ω', hr, hinv'.toSim_m68D, hto, ⟨Γ, Ω', hr, hL, hP⟩⟩

/-! ## Transport of the EC landing clauses across a step keeping the frames below (B1) -/

/-- `Value.LandedAt` reads the environment only through the anchor chains, which depend on the
    hidden lifetimes and the anchor pairs only. -/
theorem Value.LandedAt.of_hidden_anchors_m68D {Ω Ω' : Env} (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) {root : Value} {P : PathElems} {a : Lifetime}
    (h : root.LandedAt D Ω P a) : root.LandedAt D Ω' P a := by
  rcases h with h | h | h | ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, ?_⟩))
    rw [Env.chain_congr hh ha]
    exact hη

/-- `Value.PromiseLanded` likewise. -/
theorem Value.PromiseLanded.of_hidden_anchors_m68D {Ω Ω' : Env} (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) {root : Value} {S : PathElems} {w : Value} {τ_p : BC.Ty}
    {X : PathElems} {a : Lifetime} (h : Value.PromiseLanded D Ω root S w τ_p X a) :
    Value.PromiseLanded D Ω' root S w τ_p X a := by
  rcases h with h | h | h | h | ⟨Q, e, S', Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · refine .inr (.inr (.inr (.inr ⟨Q, e, S', Tau, n, αs, τs, υs, ηs, ζ, φ, hP, hr, ?_⟩)))
    rw [Env.chain_congr hh ha]
    exact hη

/-- The clause of the frames below the current one of `Env.PromiseLandedInvHS_m65D` (its second
    conjunct, which is today's clause there), alone. -/
def Env.OuterPromiseLanded_m68D (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Ω.curFrame.bindings.length ≤ i → Env.PromiseSubject Γ Ω i α₀ α → root.ExposedMB D S →
    w.LandSubjectAt X a → (a ∈ Ω.hidden ∨ a ∉ Γ.frozen) →
    Value.PromiseLanded D Ω root S w τ_p X a

/-- **The outer landing clause across a step keeping the frames below** (the generic lemma
    `Env.OuterLanded_m65D.of_outer_eq` of plan item B1, `bc3-wD-m65.md` cp. 4): same length of
    the current frame, same bindings below it, same hidden lifetimes and anchor pairs. -/
theorem Env.OuterLanded_m65D.of_outer_eq_m68D {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (h : Env.OuterLanded_m65D D Γ Ω) : Env.OuterLanded_m65D D Γ Ω' := by
  intro j x root P α₀ hb hs hle hc
  rw [hlen] at hle
  rw [hout j hle] at hb
  rw [hh] at hc
  exact (h j x root P α₀ hb hs hle hc).of_hidden_anchors_m68D hh ha

/-- The outer promise clause across a step keeping the frames below. -/
theorem Env.OuterPromiseLanded_m68D.of_outer_eq_m68D {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (h : Env.OuterPromiseLanded_m68D D Γ Ω) : Env.OuterPromiseLanded_m68D D Γ Ω' := by
  intro j x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hle hs hx hl ha'
  rw [hlen] at hle
  rw [hout j hle] at hb
  unfold Env.PromiseSubject at hs
  rw [hh, hlen] at hs
  rw [hh] at ha'
  exact (h j x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hle hs hx hl ha').of_hidden_anchors_m68D hh ha

/-- **The EC landing clauses across any step keeping the frames below** (current-frame steps:
    assignments, Reorg-Subtype / Pin / Fold / Forget-MB of the current frame, and the REAL steps):
    the current-frame clauses are re-derived from well-formedness (`Env.loansLandedHS_of_outer_m65D`,
    `Env.promiseLandedInvHS_of_outer_m67D`), the outer ones transported. -/
theorem Env.landingHS_of_outer_eq_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {ad : Bool}
    (hwf' : Env.WellFormed D Δ Γ Ω' ad) (hhw' : Env.HiddenWf Γ Ω') (hup' : Env.UpWf Γ Ω')
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (hLL : Env.LoansLandedHS_m65D D Γ Ω) (hPL : Env.PromiseLandedInvHS_m65D D Γ Ω) :
    Env.LoansLandedHS_m65D D Γ Ω' ∧ Env.PromiseLandedInvHS_m65D D Γ Ω' :=
  ⟨Env.loansLandedHS_of_outer_m65D hwf' hhw' hup'
      (Env.OuterLanded_m65D.of_outer_eq_m68D hlen hout hh ha hLL.2),
    Env.promiseLandedInvHS_of_outer_m67D hwf' hhw' hup'
      (Env.OuterPromiseLanded_m68D.of_outer_eq_m68D (D := D) hlen hout hh ha hPL.2)⟩

/-! ## The dead-borrow wrap realizes the subjects below it -/

/- `Value.FoldedSpineAlong.suffix_m68D` is in `Environment/HidingShapesSpineLow.lean` (round m203A:
   moved, unchanged). -/

/-- No folded spine passes strictly below a dead mutable borrow. -/
theorem Value.not_foldedSpine_below_deadMut_m68D {v : Value} {N R : PathElems} {e : PathElem}
    {β : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty} {o : Option Value}
    (hr : Read v N (.deadMutBorrow β τ₁ τ₂ τ₃ τ₄ o)) : ¬ v.FoldedSpineAlong (N ++ e :: R) := by
  intro h
  have hs := Value.FoldedSpineAlong.suffix_m68D h hr
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse =>
      simp [Value.FoldedSpineAlong] at hs

/-- **Every subject strictly below a dead mutable borrow is landed** (off the folded spine: the
    first disjunct of `Value.LandedAt`). After a DEAD-RIGHT-F step, the subjects that were in the
    content of the rewritten borrow are at paths through its `.bot` child, hence realized. -/
theorem Value.landedAt_below_deadMut_m68D {Ω : Env} {v : Value} {N R : PathElems}
    {e : PathElem} {β : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty} {o : Option Value} {a : Lifetime}
    (hr : Read v N (.deadMutBorrow β τ₁ τ₂ τ₃ τ₄ o)) : v.LandedAt D Ω (N ++ e :: R) a :=
  .inl (Value.not_foldedSpine_below_deadMut_m68D hr)

/-! ## The DEAD-RIGHT-F realization step in the EC world -/

/-- **A current-frame DEAD-RIGHT-F step is a REAL step** (statement and proof follow
    `fold_pass_deadRightF`, without `sim_inv`): a `Reorg` in `Γ`, keeping well-formedness, the
    structural conjuncts it re-proves (`hidden_wf`, acyclicity, WF-CYCLE,
    `outer_revealed_covered`), the BC view, the hidden lifetimes, the anchor pairs and the frames
    below the current one; it keeps the EC landing clauses (`Env.landingHS_of_outer_eq_m68D`) and
    P3-X at every family (the frames below are equal: the attacker's residual doubt (iii), the
    residue `hXp` of `runtime_fold_framed`, concerns DEAD-RIGHT-F **at depth** only), and it lowers
    `openMbCount`. The written dead borrow is at `Q ++ .field k :: P` of the binding `i` of the
    current frame, so the subjects below it are realized (`Value.landedAt_below_deadMut_m68D`). -/
theorem Env.FoldDeadRightStep.real_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    (horc : Env.OuterRevealedCovered D Δ Γ Ω)
    (hLL : Env.LoansLandedHS_m65D D Γ Ω) (hPL : Env.PromiseLandedInvHS_m65D D Γ Ω)
    (hup : Env.UpWf Γ Ω)
    (h : Env.FoldDeadRightStep D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Env.HiddenWf Γ Ω' ∧
      Ω'.BorrowDepAcyclic ∧ Ω'.ClosedCycles ∧ Env.OuterRevealedCovered D Δ Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.outFrames = Ω.outFrames ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Env.LoansLandedHS_m65D D Γ Ω' ∧ Env.PromiseLandedInvHS_m65D D Γ Ω' ∧
      Env.UpWf Γ Ω' ∧
      (∀ L Φ : Nat → Finset Lifetime, Env.TrackedUncrossableX D L Φ Ω →
        Env.TrackedUncrossableX D L Φ Ω') := by
  obtain ⟨hreorg, hwf', hacyc', hcc', hto, hb, hhid, hanc⟩ := h.reorg hwf hhw hacyc hcc
  obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ,
    k, hk, P, f', hcur, hget, hQ, hrK, hwK, hP, hrN, hwP, -, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hres : root.ResKept out :=
    Write.resKept_of_kept hwAll hrAll fun r hr' => by simpa [Value.resFalseLoans] using hr'
  have hf := Env.RetargetFacts.updateCur hhw horc hget hcur hb hhid
    (hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)) hres
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have hlt : out.openMbCount < root.openMbCount := by
    have hbQ : PathElem.bot ∉ Q := hQ.var_bot_not_mem.2
    have hbP : PathElem.bot ∉ P := hPf.var_bot_not_mem.2
    have h1 := hwK.openMbCount_add hrK hbQ (Value.FoldedSpineAlong.noVml hQ)
    have h2 := hwP.openMbCount_add hrN hbP (Value.FoldedSpineAlong.noVml hPf)
    have h3 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
    simp only [Value.openMbCount] at h1 h2
    omega
  have hlen : (Ω.update i out).curFrame.bindings.length = Ω.curFrame.bindings.length :=
    Env.curFrame_bindings_length_update Ω i out
  have houtB : ∀ j, Ω.curFrame.bindings.length ≤ j →
      (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj =>
    Env.update_rest hget out j (by omega)
  have hup' : Env.UpWf Γ (Ω.update i out) :=
    hup.update (fun c hc => by rw [hhid]; exact List.mem_toFinset.mp (hup.1 c hc).1)
      (fun p hp => by rw [hanc] at hp; exact hp)
      (fun x' old hg c hc β hle => by
        rw [hget] at hg
        cases hg
        rw [hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)]
        exact hup.2.1 c hc β hle x root (List.mem_of_getElem? hget))
  obtain ⟨hLL', hPL'⟩ := Env.landingHS_of_outer_eq_m68D hwf'.toWellFormed hf.hiddenWf hup' hlen
    houtB hhid hanc hLL hPL
  exact ⟨hreorg, hwf', hf.hiddenWf, hacyc', hcc', hf.orc, hto, hhid, hanc, hout,
    Env.openMbCount_update_lt hget hlt, hLL', hPL', hup',
    fun _ _ hX => hX.of_outFrames_eq hout⟩

/-- **The subjects in the content of the rewritten borrow are realized after the step**: the
    new root reads the dead borrow at the written path, so every path strictly below it is
    landed. -/
theorem Env.FoldDeadRightAt.landed_below_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (h : Env.FoldDeadRightAt D Δ Γ i Ω Ω') :
    ∃ (x : String) (root' : Value) (N : PathElems), Ω'.bindings[i]? = some (.named x, root') ∧
      ∀ (e : PathElem) (R : PathElems) (a : Lifetime) (E : Env),
        root'.LandedAt D E (N ++ e :: R) a := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, -, hrK, hwK, -, hrN, hwP, -, -, -, -, -, rfl⟩ := h
  have hwAll : Write root (Q ++ .field k :: P) (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  refine ⟨x, out, Q ++ .field k :: P, ?_, fun e R a E =>
    Value.landedAt_below_deadMut_m68D hwAll.readback⟩
  rw [Env.bindings_update Ω i out hget]
  simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]

/-! ## The full REAL from per-phase coverage -/

/-- The relation a REAL step keeps with the start state: the BC view (hence the BC environment
    `reorganization_sim` relates, `Env.toBCWithSymbolicIds ν` being a function of it), the hidden
    lifetimes, the anchor pairs and the frames below the current one. -/
def Env.RealRel_m68D (Ω Ω' : Env) : Prop :=
  Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧ Ω'.outFrames = Ω.outFrames ∧
    Ω'.upConstraints = Ω.upConstraints

theorem Env.RealRel_m68D.refl (Ω : Env) : Env.RealRel_m68D Ω Ω := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Env.RealRel_m68D.trans {Ω Ω₁ Ω₂ : Env} (h₁ : Env.RealRel_m68D Ω Ω₁)
    (h₂ : Env.RealRel_m68D Ω₁ Ω₂) : Env.RealRel_m68D Ω Ω₂ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.trans h₁.2.2.2.2⟩

/-- **The full REAL from per-phase step existence.** If at every EC state related to the start
    that misses the hidden half a REAL step exists (keeping the EC `sim_inv` and the relation, and
    lowering `μ₁`), and likewise for the promise half keeping the hidden half (`μ₂`), then
    `Env.CallRealizeEC_m68D` holds: P3D and P3-X follow from the relation (the frames below are
    unchanged). So the open part of REAL is exactly the two existence hypotheses `hL`, `hP`. -/
theorem Env.callRealizeEC_of_cover_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (μ₁ μ₂ : Env → Nat)
    (hL : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω →
      ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
        Env.RealRel_m68D Ω Ω' ∧ μ₁ Ω' < μ₁ Ω)
    (hP : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.HiddenRealized_m65D D Ω → ¬ Env.PromiseRealized_m65D D Ω →
      ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
        Env.RealRel_m68D Ω Ω' ∧ Env.HiddenRealized_m65D D Ω' ∧ μ₂ Ω' < μ₂ Ω) :
    Env.CallRealizeEC_m68D D Δ Γ Ω₀ := by
  intro hinv
  obtain ⟨Ω', hr, ⟨hinv', hrel⟩, hh, hp⟩ := Env.callRealize_of_phases_m68D (Δ := Δ) (Γ := Γ)
    (fun Ω => Env.SimInvariantEC_m68D D Δ Γ [] Ω ∧ Env.RealRel_m68D Ω₀ Ω) μ₁ μ₂
    (fun Ω hI hn => by
      obtain ⟨Ω', hr, hinv', hrel', hlt⟩ := hL Ω hI.1 hI.2 hn
      exact ⟨Ω', hr, ⟨hinv', hI.2.trans hrel'⟩, hlt⟩)
    (fun Ω hI hh hn => by
      obtain ⟨Ω', hr, hinv', hrel', hh', hlt⟩ := hP Ω hI.1 hI.2 hh hn
      exact ⟨Ω', hr, ⟨⟨hinv', hI.2.trans hrel'⟩, hh'⟩, hlt⟩)
    Ω₀ ⟨hinv, Env.RealRel_m68D.refl Ω₀⟩
  obtain ⟨hto, hhid, hanc, hout, -⟩ := hrel
  exact ⟨Ω', hr, hinv', hh, hp, hto, hhid, hanc, hout,
    fun _ _ hP3 => hP3.of_outFrames_eq hout
      (Env.ChainSubTuD.of_perm (fun a => by rw [hhid]) fun q => by rw [hanc]),
    fun _ _ hX => hX.of_outFrames_eq hout⟩

/-! ## The hidden phase by DEAD-RIGHT-F alone -/

/-- The part of the EC `sim_inv` that a DEAD-RIGHT-F step is proved to keep
    (`Env.FoldDeadRightStep.real_m68D`). -/
def Env.RealState_m68D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  Env.WellFormedAndLive D Δ Γ Ω ∧ Env.HiddenWf Γ Ω ∧ Ω.BorrowDepAcyclic ∧ Ω.ClosedCycles ∧
    Env.OuterRevealedCovered D Δ Γ Ω ∧ Env.LoansLandedHS_m65D D Γ Ω ∧
    Env.PromiseLandedInvHS_m65D D Γ Ω ∧ Env.UpWf Γ Ω

/-- The EC `sim_inv` gives the part DEAD-RIGHT-F keeps. -/
theorem Env.SimInvariantEC_m68D.realState_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariantEC_m68D D Δ Γ [] Ω) : Env.RealState_m68D D Δ Γ Ω :=
  ⟨h.core.wellFormedAndLive, h.hiddenWf, h.borrowDepAcyclic, h.closedCycles,
    h.outerRevealedCovered, h.loansLandedHS, h.promiseLandedHS, h.upWf⟩

/-- **The DEAD-RIGHT-F step in the vocabulary of the pass.** -/
theorem Env.FoldDeadRightStep.realStep_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.FoldDeadRightStep D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      Ω'.openMbCount < Ω.openMbCount := by
  obtain ⟨hwf, hhw, hacyc, hcc, horc, hLL, hPL, hup⟩ := hs
  obtain ⟨hr, hwf', hhw', hacyc', hcc', horc', hto, hhid, hanc, hout, hlt, hLL', hPL', hup', -⟩ :=
    h.real_m68D hwf hhw hacyc hcc horc hLL hPL hup
  exact ⟨hr, ⟨hwf', hhw', hacyc', hcc', horc', hLL', hPL', hup'⟩,
    ⟨hto, hhid, hanc, hout, by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
      rfl⟩, hlt⟩

/-- **The hidden phase of REAL by DEAD-RIGHT-F** (proved, under the coverage hypothesis `hcov`):
    if every state of the run that misses the hidden half has a current-frame DEAD-RIGHT-F step,
    the run (by induction on `openMbCount`) reaches a realized state, keeping `Env.RealState_m68D`
    and the relation. `hcov` is the slice of the existence obligation REAL owes for the shapes
    `deadMut` (structural paths, `Env.FoldDeadRightStep.of_deadRightAlong`; loan spines and
    conditionals, `Env.FoldDeadRightStep.of_loanLeaf`); as a global statement it is **FALSE**
    (crate R1 of `bc3-atk-lldr.md`: a `resAct` shape is realized by D-RES, not by DEAD-RIGHT-F;
    see `Env.RealCover_m68D`). -/
theorem Env.hiddenPhaseDR_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hcov : ∀ Ω, Env.RealState_m68D D Δ Γ Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → ∃ Ω', Env.FoldDeadRightStep D Δ Γ Ω Ω')
    (h₀ : Env.RealState_m68D D Δ Γ Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      Env.HiddenRealized_m65D D Ω' := by
  obtain ⟨Ω', hr, ⟨hs, hrel⟩, hh⟩ := reorgPass_m68D (Δ := Δ) (Γ := Γ)
    (Env.HiddenRealized_m65D D)
    (fun Ω => Env.RealState_m68D D Δ Γ Ω ∧ Env.RealRel_m68D Ω₀ Ω) Env.openMbCount
    (fun Ω hI hn => by
      obtain ⟨Ω', hst⟩ := hcov Ω hI.1 hI.2 hn
      obtain ⟨hr, hs', hrel', hlt⟩ := hst.realStep_m68D hI.1
      exact ⟨Ω', hr, ⟨hs', hI.2.trans hrel'⟩, hlt⟩)
    Ω₀ ⟨h₀, Env.RealRel_m68D.refl Ω₀⟩
  exact ⟨Ω', hr, hs, hrel, hh⟩

/-! ## Existence: the slices that are proved, and the coverage obligation -/

/-- **Slice S1 (`deadMut`, structural path; proved by the existing lemma).** A mutable borrow
    crossed on a structural path of a current-frame folded field, related to the field type only by
    Subtype-MutableBorrow-Dead-Right, is rewritten by a REAL step whose written dead borrow lies on
    the path (at a prefix of `P`), so the content below it is realized. -/
theorem Env.realDeadMut_struct_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      Ω'.openMbCount < Ω.openMbCount ∧
      ∃ (x' : String) (root' : Value) (N : PathElems), Ω'.bindings[i]? = some (.named x', root') ∧
        ∀ (e : PathElem) (R : PathElems) (a : Lifetime) (E : Env),
          root'.LandedAt D E (N ++ e :: R) a := by
  obtain ⟨out, hat, -⟩ := Env.FoldDeadRightAt.of_deadRightAlong hs.1 hs.2.1 hget hQ hrK hk hP hT
    hk' hdr
  obtain ⟨hr, hs', hrel, hlt⟩ := (hat.toStep hcur).realStep_m68D hs
  exact ⟨_, hr, hs', hrel, hlt, hat.landed_below_m68D⟩

/-- **Slice S2 (`deadMut` below loan spines and conditionals; proved by the existing lemma).**
    As S1, the path from the field crossing fake mutable loans, shared loans (visible or not) and
    the live branch of conditionals (`Value.SLPathFP`), the leaf a mutable borrow of view `some a`
    related to the field type's borrow only by Dead-Right after a congruent decomposition
    (`BC.SubtypeTF.LoanLeafDR_fnl`). Residual doubt (i) of `bc3-atk-ec.md` does not arise: the
    leaf's forgettability is index-free. -/
theorem Env.realDeadMut_loan_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.LoanLeafDR_fnl D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' a τ_p w.toBC) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      Ω'.openMbCount < Ω.openMbCount ∧
      ∃ (x' : String) (root' : Value) (N : PathElems), Ω'.bindings[i]? = some (.named x', root') ∧
        ∀ (e : PathElem) (R : PathElems) (a : Lifetime) (E : Env),
          root'.LandedAt D E (N ++ e :: R) a := by
  obtain ⟨out, hat, -⟩ := Env.FoldDeadRightAt.of_loanLeaf hs.1 hs.2.1 hget hQ₀ hrK hk hsQ hrM hT
    hk' hdr
  obtain ⟨hr, hs', hrel, hlt⟩ := (hat.toStep hcur).realStep_m68D hs
  exact ⟨_, hr, hs', hrel, hlt, hat.landed_below_m68D⟩

/-- **The step classes of REAL** (proof-side). `dr`: DEAD-RIGHT-F (`deadMut`, `deadRes` after an
    RB retype, RF with the dead borrow at `∅`); `dres`: D-RES (`resAct`, `resDead`, `resGone`);
    `arl`: ARL-WRAP (the alternative to D-RES when the reservation lifetime is live, attacker's
    caveat in `bc3-atk-ec.md` cp. 1); `rewrite`: any other rewrite of a node of a current-frame
    folded field by an LLBCα subtyping with the field re-checked (`Env.FoldFieldRewrite`): the
    nested-fold retarget (crate TA: the value-level Subtype-Adt changing a nested fold's stored
    arguments together with its fields) and the `bot` wrap (value-level Subtype-Bot, promise half)
    are of this form; no existence lemma for them yet. Each class is a `Reorg-Subtype` of the
    current frame keeping the BC view (`Env.FoldFieldRewrite.reorg`, under its side conditions). -/
inductive Env.RealStepClass_m68D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Env → Env → Prop
  | dr {Ω Ω' : Env} : Env.FoldDeadRightStep D Δ Γ Ω Ω' → Env.RealStepClass_m68D D Δ Γ Ω Ω'
  | dres {Ω Ω' : Env} : Env.FoldResFlipStep D Δ Γ Ω Ω' → Env.RealStepClass_m68D D Δ Γ Ω Ω'
  | arl {Ω Ω' : Env} : Env.FoldArlWrapStep D Δ Γ Ω Ω' → Env.RealStepClass_m68D D Δ Γ Ω Ω'
  | rewrite {Ω Ω' : Env} {N u : Value} : Env.FoldFieldRewrite D Δ Γ N u Ω Ω' →
      Env.RealStepClass_m68D D Δ Γ Ω Ω'

/-- **The coverage obligation of REAL's hidden phase** (the existence part; open). Every EC state
    of the current frame that misses the hidden half has a REAL step lowering the measure `μ`
    (for DEAD-RIGHT-F, `openMbCount`; D-RES lowers `rlTrueCount` and keeps `openMbCount` [A], so
    `μ = openMbCount + rlTrueCount` is the candidate). Verdict: **UNKNOWN**
    (TRUE-argued per shape, `reports/bc3-wD-m68.md` checkpoint 3):
    * `deadMut` on a structural path / below loans and conditionals: slices S1 / S2, existence
      proved (`Env.realDeadMut_struct_m68D`, `Env.realDeadMut_loan_m68D`); missing is the
      *selection* lemma (an unrealized subject lies below such an instance, from the value bridge
      `Value.landSubject_seesOrHid_m62D` rerun with BC's derivation instead of the closure
      `hidAt_subtype_m61D`);
    * nested folds (TA), `deadRes`, RF: TRUE-argued, no existence lemma;
    * `resAct` / `resDead` / `resGone`: D-RES (`Env.FoldResFlipStep.of_activation`, which itself
      falls back on DEAD-RIGHT-F) or ARL-WRAP; existence lemmas exist for the structural case;
    * `bot`: a hidden loan below a `⊥` of a field type is `BelowBotD`-landed already
      (TRUE-argued: the landing walk `StructAtD` passes the same loan layers as the type walk). -/
def Env.RealCover_m68D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (μ : Env → Nat)
    (Ω₀ : Env) : Prop :=
  ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
    ¬ Env.HiddenRealized_m65D D Ω → ∃ Ω', Env.RealStepClass_m68D D Δ Γ Ω Ω' ∧ μ Ω' < μ Ω

/-- **What each REAL step class owes the pass** (the preservation part; open except `dr`): the
    `Reorg`, the EC `sim_inv` and the relation. Verdict per class: `dr` — the landing and
    structural conjuncts and the relation are proved (`Env.FoldDeadRightStep.realStep_m68D`), the
    other conjuncts of the EC `sim_inv` TRUE-argued (the proof of
    `Env.RetargetFacts.simInvariantKept` reads the landing conjuncts only through `hllf`, which
    the EC form replaces by `Env.landingHS_of_outer_eq_m68D`); `dres` / `arl` — `Reorg`, `toBC`,
    `hidden`, `anchors`, structural part by `Env.FoldResFlipStep.reorg` /
    `Env.FoldArlWrapStep.reorg`, frames below and EC landing by `Env.landingHS_of_outer_eq_m68D`
    once `hidden_wf` is re-proved (`RetargetedBindings.hiddenWf_selfref`: the binding's view is
    unchanged), TRUE-argued; `rewrite` — the same, under `Env.FoldFieldRewrite.reorg`'s side
    conditions on the new node, UNKNOWN until the TA / `bot` nodes are fixed. -/
def Env.RealStepKeeps_m68D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealStepClass_m68D D Δ Γ Ω Ω' →
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω'

/-- **The hidden phase of the full REAL from coverage and preservation** (proved): with the two
    open obligations `Env.RealCover_m68D` and `Env.RealStepKeeps_m68D`, the hidden phase runs to a
    realized EC state related to the start. -/
theorem Env.hiddenPhase_of_cover_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} (μ : Env → Nat)
    (hcov : Env.RealCover_m68D D Δ Γ μ Ω₀) (hkeep : Env.RealStepKeeps_m68D D Δ Γ)
    (h₀ : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
      Env.RealRel_m68D Ω₀ Ω' ∧ Env.HiddenRealized_m65D D Ω' := by
  obtain ⟨Ω', hr, ⟨hs, hrel⟩, hh⟩ := reorgPass_m68D (Δ := Δ) (Γ := Γ)
    (Env.HiddenRealized_m65D D)
    (fun Ω => Env.SimInvariantEC_m68D D Δ Γ [] Ω ∧ Env.RealRel_m68D Ω₀ Ω) μ
    (fun Ω hI hn => by
      obtain ⟨Ω', hst, hlt⟩ := hcov Ω hI.1 hI.2 hn
      obtain ⟨hr, hs', hrel'⟩ := hkeep Ω Ω' hI.1 hst
      exact ⟨Ω', hr, ⟨hs', hI.2.trans hrel'⟩, hlt⟩)
    Ω₀ ⟨h₀, Env.RealRel_m68D.refl Ω₀⟩
  exact ⟨Ω', hr, hs, hrel, hh⟩

/-! ## D-RES and ARL-WRAP as REAL steps (the part of `Env.RealStepKeeps_m68D` they meet) -/

/-- **A current-frame rewrite of a folded field is a REAL step** for the part of the EC `sim_inv`
    in `Env.RealState_m68D`, given its `Reorg` bundle (`Env.FoldFieldRewrite.reorg`'s conclusion)
    and that it keeps the unreserved loans of the node (`Value.ResKept`). -/
theorem Env.FoldFieldRewrite.realStep_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (hre : Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors)
    (hkept : N.ResKept u) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  obtain ⟨-, hhw, -, -, horc, hLL, hPL, hup⟩ := hs
  obtain ⟨hreorg, hwf', hacyc', hcc', hto, hb, hhid, hanc⟩ := hre
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ, hrK, hwK,
    -, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll hkept
  have hf := Env.RetargetFacts.updateCur hhw horc hget hcur hb hhid
    (hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)) hres
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have hlen : (Ω.update i out).curFrame.bindings.length = Ω.curFrame.bindings.length :=
    Env.curFrame_bindings_length_update Ω i out
  have houtB : ∀ j, Ω.curFrame.bindings.length ≤ j →
      (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj =>
    Env.update_rest hget out j (by omega)
  have hup' : Env.UpWf Γ (Ω.update i out) :=
    hup.update (fun c hc => by rw [hhid]; exact List.mem_toFinset.mp (hup.1 c hc).1)
      (fun p hp => by rw [hanc] at hp; exact hp)
      (fun x' old hg c hc β hle => by
        rw [hget] at hg
        cases hg
        rw [hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)]
        exact hup.2.1 c hc β hle x root (List.mem_of_getElem? hget))
  obtain ⟨hLL', hPL'⟩ := Env.landingHS_of_outer_eq_m68D hwf'.toWellFormed hf.hiddenWf hup' hlen
    houtB hhid hanc hLL hPL
  exact ⟨hreorg, ⟨hwf', hf.hiddenWf, hacyc', hcc', hf.orc, hLL', hPL', hup'⟩,
    ⟨hto, hhid, hanc, hout, rfl⟩⟩

/-- **D-RES is a REAL step** (for `Env.RealState_m68D` and the relation). -/
theorem Env.FoldResFlipStep.realStep_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.FoldResFlipStep D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  have hre := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, h⟩ := h
  exact h.realStep_m68D hs hre fun r hr => by simp_all [Value.resFalseLoans]

/-- **ARL-WRAP is a REAL step** (for `Env.RealState_m68D` and the relation). -/
theorem Env.FoldArlWrapStep.realStep_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.FoldArlWrapStep D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  have hre := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨N, α', τ_p', τ_c', β', X, h⟩ := h
  exact h.realStep_m68D hs hre fun r hr => by simpa [Value.resFalseLoans] using hr

/-- **The hidden phase with the three existing step classes** (proved, under coverage with a
    measure): DEAD-RIGHT-F, D-RES and ARL-WRAP keep `Env.RealState_m68D` and the relation; if each
    unrealized state of the run has one of them lowering `μ`, the run reaches the hidden half. The
    coverage hypothesis is the `dr`/`dres`/`arl` part of `Env.RealCover_m68D` (verdict there;
    TA and the promise-half `bot` wrap are not among these classes). -/
theorem Env.hiddenPhase3_m68D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} (μ : Env → Nat)
    (hcov : ∀ Ω, Env.RealState_m68D D Δ Γ Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω →
      ∃ Ω', (Env.FoldDeadRightStep D Δ Γ Ω Ω' ∨ Env.FoldResFlipStep D Δ Γ Ω Ω' ∨
        Env.FoldArlWrapStep D Δ Γ Ω Ω') ∧ μ Ω' < μ Ω)
    (h₀ : Env.RealState_m68D D Δ Γ Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      Env.HiddenRealized_m65D D Ω' := by
  obtain ⟨Ω', hr, ⟨hs, hrel⟩, hh⟩ := reorgPass_m68D (Δ := Δ) (Γ := Γ)
    (Env.HiddenRealized_m65D D)
    (fun Ω => Env.RealState_m68D D Δ Γ Ω ∧ Env.RealRel_m68D Ω₀ Ω) μ
    (fun Ω hI hn => by
      obtain ⟨Ω', hst, hlt⟩ := hcov Ω hI.1 hI.2 hn
      have hstep : Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧
          Env.RealRel_m68D Ω Ω' := by
        rcases hst with hd | hd | hd
        · obtain ⟨hr, hs', hrel', -⟩ := hd.realStep_m68D hI.1
          exact ⟨hr, hs', hrel'⟩
        · exact hd.realStep_m68D hI.1
        · exact hd.realStep_m68D hI.1
      exact ⟨Ω', hstep.1, ⟨hstep.2.1, hI.2.trans hstep.2.2⟩, hlt⟩)
    Ω₀ ⟨h₀, Env.RealRel_m68D.refl Ω₀⟩
  exact ⟨Ω', hr, hs, hrel, hh⟩

end BorrowCheck.LLBCA

end
