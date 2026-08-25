import BorrowCheck.BC.Proofs.Transitivity.Scratch.GapInvConsReduce
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.AdmittedWitness

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.GapInvLoanFamily — `laneGapInv`.

  ⭐⭐ **What `GapInvConsReduce.GapInvConsResidue` still demands on the D3/D4
  loan-family half-pairs, after the `Gen.IsInvGated` widening (clauses 3 & 4).**

  The widening (`GlobalCoverage.Gen.IsInvGated`, clauses 3 & 4) admits, into
  `blockView`, invariant `both`-pairs whose two halves are each read by a loan
  view (`asMutLoanF? ∨ asMutLoanSameLast? ∨ asMutLoanRightLast? ∨
  asMutLoanDeadLeftFirst?`, resp. the shared-loan four).  The residue's arm-17
  disjunct is `composeForgetGateInv`, whose *covariant-half reader* is
  `GenChain.forgetGateBack?`, bottoming out in `SubtypeVT.asForgetGate?`.

  ## §1 — REFUTATION: arm 17's covariant-half reader declines on EVERY loan half.

  `SubtypeVT.asForgetGate?` fires **only** on the three forget-gate rules
  (`Subtype-Bot`, `-MutableBorrow-Dead-Right`, `-SharedBorrow-Dead-Right`), which
  conclude at `bot`/`mutBorrow`/`shrBorrow` — never a `mutLoan`/`shrLoan`.  So on
  a loan-concluding covariant derivation it is `none`
  (`asForgetGate?_none_of_mutLoan`, `_shrLoan`).  ⇒ arm 17 cannot serve a
  D3/D4 pair.

  ## §2 — CONSUMER CHECK: the pure-`F²` sub-family is a KILLED ROUTE, not a hole.

  The canonical `mutLoan²` / `shrLoan²` pair — both halves read the *structural*
  loan view `asMutLoanF?` / `asShrLoanF?` — is served DIRECTLY by the structural
  arm `composeMutLoan` / `composeShrLoan`, because `Gen.asMutLoanB?` /
  `asShrLoanB?` **descend into `.both`** and fire when both halves do
  (`composeMutLoan_isSome_of_both_F`).  So such a state is `GapHeadStructural`,
  hence peeled OFF before the residue: the residue absorbs it mechanically, and
  arm 17's decline (§1) kills a route, not coverage.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⚠ Edits no file owned by another lane.
-/

namespace BorrowCheck.BC
namespace GapInvLoanFamily

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — arm 17's covariant-half reader declines on every loan half -/

/-- **`asForgetGate?` is `none` on a covariant derivation concluding at a
    `mutLoan`.**  General-`D` form of `InvGatedProbe.q4_asForgetGate_none_of_mutLoan_right`. -/
theorem asForgetGate?_none_of_mutLoan {x : Value} {α : Option Lifetime} {τ : Value}
    (h : SubtypeVT D Δ Γ .covariant x (Value.mutLoan α τ)) :
    h.asForgetGate? = none := by
  cases h with
  | covariant h₀ =>
      cases h₀ <;> first | rfl | (exfalso; rename_i heq; exact absurd heq (by simp))

/-- **`asForgetGate?` is `none` on a covariant derivation concluding at a
    `shrLoan`.**  The shared-loan mirror. -/
theorem asForgetGate?_none_of_shrLoan {x : Value} {α : Option Lifetime} {τ : Value}
    (h : SubtypeVT D Δ Γ .covariant x (Value.shrLoan α τ)) :
    h.asForgetGate? = none := by
  cases h with
  | covariant h₀ =>
      cases h₀ <;> first | rfl | (exfalso; rename_i heq; exact absurd heq (by simp))

/-- **`Gen.asForgetGate?` is `none` on a `base` element concluding at a loan.**
    The element-level statement of the covariant-half reader's decline: the last
    element of a loan `both`-half is a `base` loan comparison, which reads no gate. -/
theorem gen_asForgetGate?_none_of_base_mutLoan {x : Value} {α : Option Lifetime} {τ : Value}
    (h : SubtypeVT D Δ Γ .covariant x (Value.mutLoan α τ)) :
    (Gen.base h).asForgetGate? = none := by
  simp only [Gen.asForgetGate?]; exact asForgetGate?_none_of_mutLoan h

theorem gen_asForgetGate?_none_of_base_shrLoan {x : Value} {α : Option Lifetime} {τ : Value}
    (h : SubtypeVT D Δ Γ .covariant x (Value.shrLoan α τ)) :
    (Gen.base h).asForgetGate? = none := by
  simp only [Gen.asForgetGate?]; exact asForgetGate?_none_of_shrLoan h

/-! ## §2 — the pure-`F²` sub-family is served by the structural arm -/

/-- **`composeMutLoan`'s `isSome` is exactly `asMutLoan?`'s `isSome`.**  The arm
    is `none`-preserving: it maps the view's `none` to `none` and its `some` to
    `some`, so it fires iff the view does. -/
theorem composeMutLoan_isSome_eq {p : Variance} {a b : Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b)
    (hr : c.Reachable) (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    (composeMutLoan hwa hwb c hr hf w rec).isSome = (GenChain.asMutLoan? w.1).isSome := by
  unfold composeMutLoan
  split <;> simp_all

theorem composeShrLoan_isSome_eq {p : Variance} {a b : Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b)
    (hr : c.Reachable) (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    (composeShrLoan hwa hwb c hr hf w rec).isSome = (GenChain.asShrLoan? w.1).isSome := by
  unfold composeShrLoan
  split <;> simp_all

/-- **`asMutLoanB?` fires on an invariant `both` whose two covariant halves both
    read the structural loan view `asMutLoanF?`.**  This is the `.both` branch of
    `Gen.asMutLoanB?` (`Step/Loans.lean:742`). -/
theorem asMutLoanB?_both_isSome {a b : Value}
    (g₀ : Gen D Δ Γ .covariant a b) (g₁ : Gen D Δ Γ .covariant b a)
    (h0 : g₀.asMutLoanF?.isSome = true) (h1 : g₁.asMutLoanF?.isSome = true) :
    (Gen.both g₀ g₁).asMutLoanB?.isSome = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h0
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1
  simp only [Gen.asMutLoanB?, hw, hv]
  rfl

theorem asShrLoanB?_both_isSome {a b : Value}
    (g₀ : Gen D Δ Γ .covariant a b) (g₁ : Gen D Δ Γ .covariant b a)
    (h0 : g₀.asShrLoanF?.isSome = true) (h1 : g₁.asShrLoanF?.isSome = true) :
    (Gen.both g₀ g₁).asShrLoanB?.isSome = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h0
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1
  simp only [Gen.asShrLoanB?, hw, hv]
  rfl

/-- **`GenChain.asMutLoan?` fires on the single-element chain of such a `both`.** -/
theorem asMutLoan?_single_both_isSome {a b : Value}
    (g₀ : Gen D Δ Γ .covariant a b) (g₁ : Gen D Δ Γ .covariant b a)
    (h0 : g₀.asMutLoanF?.isSome = true) (h1 : g₁.asMutLoanF?.isSome = true) :
    (GenChain.asMutLoan? (GenChain.single (Gen.both g₀ g₁))).isSome = true := by
  have hb := asMutLoanB?_both_isSome g₀ g₁ h0 h1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hb
  simp only [GenChain.asMutLoan?, hw]
  rfl

theorem asShrLoan?_single_both_isSome {a b : Value}
    (g₀ : Gen D Δ Γ .covariant a b) (g₁ : Gen D Δ Γ .covariant b a)
    (h0 : g₀.asShrLoanF?.isSome = true) (h1 : g₁.asShrLoanF?.isSome = true) :
    (GenChain.asShrLoan? (GenChain.single (Gen.both g₀ g₁))).isSome = true := by
  have hb := asShrLoanB?_both_isSome g₀ g₁ h0 h1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hb
  simp only [GenChain.asShrLoan?, hw]
  rfl

/-! ## §3 — the CONSUMER-CHECK bridges: loan-view firing ⇒ `GapHeadStructural` -/

/-- **A state whose normalised chain reads `asMutLoan?` is `GapHeadStructural`.**
    The `composeMutLoan` (5th) disjunct fires (`composeMutLoan_isSome_eq`), so the
    state is served by a structural head and is peeled off BEFORE the residue.  ⇒
    the D3 pure-`asMutLoanF²` pair (via `asMutLoan?_single_both_isSome`) never
    reaches `GapInvConsResidue`: arm 17's decline (§1) kills a route, not
    coverage. -/
theorem gapHeadStructural_of_asMutLoan?_isSome (s : AdmittedState D Δ)
    (h : (GenChain.asMutLoan? s.w.1).isSome = true) : Block1Arm.GapHeadStructural s :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ((composeMutLoan_isSome_eq s.hwa s.hwb s.c s.hr s.hf s.w s.recur).trans h)))))

/-- **A state whose normalised chain reads `asShrLoan?` is `GapHeadStructural`.**
    The shared-loan mirror — the `composeShrLoan` (6th) disjunct fires. -/
theorem gapHeadStructural_of_asShrLoan?_isSome (s : AdmittedState D Δ)
    (h : (GenChain.asShrLoan? s.w.1).isSome = true) : Block1Arm.GapHeadStructural s :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ((composeShrLoan_isSome_eq s.hwa s.hwb s.c s.hr s.hf s.w s.recur).trans h)))))

/-! ## §4 — the single-length case is VACUOUS: `GapInvConsResidue ⟸ GapInvCons`

⭐⭐ `AdmittedState.not_isSingle` (`AdmittedWitness.lean:98`, axiom-clean) proves the
normalised chain of **every** admitted state is a `cons`: a one-element normal form is
returned by `normaliseFullFlip` as `.inl` (a bare `Gen`, answered directly by `Gen.denote`),
never as the `.inr w` an `AdmittedState` carries.  So the residue's implicit single-length
states are **empty-domain**, and the residue collapses onto the ≥2 (`cons`) invariant gap. -/

/-- ⭐⭐⭐ **`GapInvConsResidue` follows from the canonical open conjunct `GapInvCons`.**

    Every residue state meets `GapInvCons`'s two extra hypotheses for free:
    `GateDiff ⇒ p = invariant` (`HinvReduce.gateDiff_imp_invariant`) and `¬ IsSingle`
    (`AdmittedState.not_isSingle` — single-length vacuity), while the residue's own
    `¬ GapHeadStructural` hypothesis is unused.  ⇒ `GapInvConsResidue` is **no stronger**
    than `HinvReduce.GapInvCons`, the invariant ≥2 arm-17∨19 gap that
    `AdmittedWitness.trans_of_current_residual_gapInvCons` already feeds the headline.

    ⛔ This does **NOT** close either: both `GapInvCons` and `GapInvConsResidue` remain open
    `def : Prop`s — there is no in-tree proof of `GapInvCons`, and the covariant `GapArm19`
    (`GateBlockServe.lean:416`, itself an unproven hypothesis) does not apply at invariant.
    What it does is discharge the single-length half **by vacuity** and pin the residue's
    entire remaining content to the one open conjunct. -/
theorem gapInvConsResidue_of_gapInvCons (HC : HinvReduce.GapInvCons) :
    GapInvConsReduce.GapInvConsResidue :=
  fun s hv hd _hstr =>
    HC s hv hd (HinvReduce.gateDiff_imp_invariant s hd) s.not_isSingle

/-! ## §5 — arm-17 partiality (general): the covariant-half reader is a GATEKEEPER

⭐⭐ Arm 17 = `composeForgetGateInv` glues the two `forgetGateBack?` readings of `w.1.covHalf`
(a→b) and `w.1.reverse.covHalf` (b→a); **both** must fire.  So a `none` from *either*
reading forces the whole arm to `none`.  This generalises `InvGatedServe.ce2_composeForgetGateInv_none`
(which fixed the chain to `ceChain2`) to an arbitrary invariant chain, keyed only on the
covariant-half reader.  Combined with §1 (`asForgetGate?_none_of_{mutLoan,shrLoan}`), it
places arm 17's death on the WHOLE loan family, not one witness. -/

/-- ⭐⭐ **Arm 17 declines whenever its `a→b` (`covHalf`) reader declines.** -/
theorem composeForgetGateInv_none_of_covHalf_none {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .invariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1.covHalf hwa
        = none) :
    composeForgetGateInv hD hwa hwb c w rec = none := by
  simp only [composeForgetGateInv, h]

/-- ⭐⭐ **Arm 17 declines whenever its `b→a` (`reverse.covHalf`) reader declines.** -/
theorem composeForgetGateInv_none_of_reverse_covHalf_none {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .invariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (h : GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1.reverse.covHalf hwb
        = none) :
    composeForgetGateInv hD hwa hwb c w rec = none := by
  simp only [composeForgetGateInv]
  cases hcov : GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1.covHalf hwa
  · rfl
  · simp only [h]

/-! ## §6 — the pure arm-19 residual: `GapInvConsResidue ⟸ ContractiblePairExists`

⭐⭐ Arm 19 = `composeLoanCancel` is `none`-preserving over `GenChain.asLoanCancelBlk? w.1`
(the block-cancel SCAN), so it fires **iff** the scan finds a contractible adjacent pair.
The residue's conclusion is `arm17.isSome ∨ arm19.isSome`; providing arm 19 by `Or.inr`
discharges it **without arm 17**.  ⇒ the entire residue — hence, via
`gapInvConsResidue_of_gapInvCons`, the entire `GapInvCons` — rests on ONE rec-free,
purely-structural claim about normalised invariant chains. -/

/-- **Arm 19 fires iff the block-cancel scan finds a contractible pair.** -/
theorem composeLoanCancel_isSome_eq {p : Variance} {a b : Value}
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) (c : GenChain D Δ Γ p a b)
    (hr : c.Reachable) (hf : c.Fresh) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    (composeLoanCancel hwa hwb c hr hf w rec).isSome
      = (GenChain.asLoanCancelBlk? w.1).isSome := by
  unfold composeLoanCancel
  split <;> simp_all

/-- ⭐⭐⭐ **THE "CONTRACTIBLE PAIR EXISTS" CLAIM, named.**  On every invariant
    gated-difference `blockView` `¬GapHeadStructural` admitted state, the normalised
    chain `s.w.1` exposes a contractible adjacent pair — arm 19's block-cancel scan
    `GenChain.asLoanCancelBlk?` fires.  ⚠ Rec-free and arm-free: a pure structural
    property of the normalised chain.  `not_isSingle` guarantees `s.w.1` is a `cons`,
    so the scan's length-one blindness never applies. -/
def ContractiblePairExists : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → s.GateDiff → ¬ Block1Arm.GapHeadStructural s →
    (GenChain.asLoanCancelBlk? s.w.1).isSome = true

/-- ⭐⭐⭐ **`GapInvConsResidue` from the pure arm-19 claim — arm 17 eliminated.**
    Route the residue entirely through arm 19 (`Or.inr`), supplied by the scan via
    `composeLoanCancel_isSome_eq`.  This is the sharpest reduction: the residue's whole
    remaining content is `ContractiblePairExists`, a rec-free structural obligation. -/
theorem gapInvConsResidue_of_contractiblePairExists (H : ContractiblePairExists) :
    GapInvConsReduce.GapInvConsResidue :=
  fun s hv hd hstr =>
    Or.inr ((composeLoanCancel_isSome_eq s.hwa s.hwb s.c s.hr s.hf s.w s.recur).trans
      (H s hv hd hstr))

/-! ## §7 — is my conjunct subsumed under the repaired `… ∧ h3 ∧ h4` cover?

⭐⭐ The REPAIRED cover `GateBlockRepair.blocks_exhaustive'` keys its blocks on
`GateBlockR = GateBlockCov`, which **fires at invariant** (a gate in either covariant
half: `covHalf.AnyGate ∨ reverse.covHalf.AnyGate`).  So an invariant gated state has
`GateBlockR ∧ ¬IsSingle` (`not_isSingle`) and lands in **block 3** — NOT block 4.  ⇒ under
`… ∧ h3 ∧ h4` (repaired), the invariant gated states are **h3's** responsibility, and
`GapInvConsResidue` is no longer a separate top-level conjunct.  But the WORK is not gone:
it is exactly the INVARIANT slice of `h3` (`GateBlockServe.block3R_served`'s `hinv`), and
`ContractiblePairExists` discharges it. -/

/-- **`p = invariant ⇒ ¬ GateBlock`** — the old (covariant-only) gate never fires at
    invariant (`GenChain.not_anyGate_of_invariant`). -/
theorem not_gateBlock_of_invariant (s : AdmittedState D Δ) (hp : s.p = .invariant) :
    ¬ s.GateBlock := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  subst hp
  simp only [AdmittedState.GateBlock]
  exact GenChain.not_anyGate_of_invariant _

/-- ⭐⭐⭐ **`ContractiblePairExists` DISCHARGES THE INVARIANT SLICE OF `h3`.**
    Every invariant block-3 state (`blockView ∧ GateBlockR ∧ p = invariant`) is `Covered`:
    a structural head serves it directly; otherwise it is a `GateDiff` state
    (`invariant ⇒ ¬GateBlock`, `GateBlockR` given) served by arm 19 via the scan.  ⇒
    under the repaired `… ∧ h3 ∧ h4` headline, `GapInvConsResidue` is **subsumed into
    `h3`** — its content is precisely this lemma, so laneQuant's `h3` needs it as its
    invariant sub-obligation. -/
theorem block3_invariant_covered_of_contractiblePairExists (H : ContractiblePairExists)
    (s : AdmittedState D Δ) (hv : Block1Empty.blockView s) (hp : s.p = .invariant)
    (hgR : s.GateBlockR) : s.Covered := by
  by_cases hstr : Block1Arm.GapHeadStructural s
  · exact Block1Arm.covered_of_gapHeadStructural s hstr
  · have hd : s.GateDiff := ⟨not_gateBlock_of_invariant s hp, hgR⟩
    have h19 := (composeLoanCancel_isSome_eq s.hwa s.hwb s.c s.hr s.hf s.w s.recur).trans
      (H s hv hd hstr)
    exact s.covered_of_composeLoanCancel_isSome h19

/-- ⭐ **Cover-agnostic restatement (corrected routing).**  The name `block3_…` above
    predates `Block1Headline.Subtype.transOfResidualPlus`, whose `h3`/`h4` use the **OLD**
    `GateBlock` (covariant-only): there every invariant state is `¬GateBlock`, so the
    invariant-gated slice lands in **`h4`**, not `h3`.  This is the same lemma, named for
    what it is — the invariant-`GateBlockR` slice of whichever block owns `¬GateBlock`
    invariant states: `h4` under `blocks_exhaustive` (old `GateBlock`), or repaired-`h3`
    under `GateBlockRepair.blocks_exhaustive'`. -/
theorem invariant_gated_covered_of_contractiblePairExists (H : ContractiblePairExists)
    (s : AdmittedState D Δ) (hv : Block1Empty.blockView s) (hp : s.p = .invariant)
    (hgR : s.GateBlockR) : s.Covered :=
  block3_invariant_covered_of_contractiblePairExists H s hv hp hgR

/-! ## §8 — ⭐⭐⭐ THE UNIFIED, POLARITY-GENERAL ARM-19 CORE

`GapRest` (covariant) and `ContractiblePairExists` (invariant) are **not** the same theorem
(different variance, different conclusion; `GapRest` also bundles the arm-15 `EndsInGate`
case and a structural case that the invariant side lacks — arm 17, the invariant analogue of
arm 15, is DEAD on the loan family, §1).  What they DO share is one polarity-general core:
**when no gate-END arm serves a gated `¬GapHeadStructural` state, arm 19's scan fires.**  That
core discharges the WHOLE repaired block 3 (every variance) in one lemma. -/

/-- Arm 15 (`composeForgetGate`) fires ⇒ served (the 15th disjunct of `Covered`). -/
theorem covered_of_composeForgetGate_isSome (s : AdmittedState D Δ)
    (harm : (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true) : s.Covered := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  iterate 14 (apply Or.inr)
  exact Or.inl harm

/-- ⭐⭐⭐ **THE UNIFIED CORE.**  On a `blockView`, `GateBlockR`, `¬GapHeadStructural` state on
    which **all three gate-end arms decline** (arm 15/16/17), arm 19's block-cancel scan
    fires.  Polarity-general: its invariant slice is `ContractiblePairExists`'s content, its
    covariant slice is `GapArm19`'s arm-19 obligation, its contravariant slice the mirror. -/
def GatedScanComplete : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → s.GateBlockR → ¬ Block1Arm.GapHeadStructural s →
    composeForgetGate s.hD s.hwa s.c s.w s.recur = none →
    composeForgetGateContra s.hD s.hwb s.c s.w s.recur = none →
    composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur = none →
    (GenChain.asLoanCancelBlk? s.w.1).isSome = true

/-- ⭐⭐⭐ **THE UNIFIED PAYOFF — one core covers ALL of repaired block 3, every variance.**
    A `GateBlockR` state is `Covered`: a structural head serves it; else some gate arm fires
    (arm 15/16/17) and serves it; else all decline and `GatedScanComplete` gives arm 19.  ⇒
    the entire `blockView ∧ GateBlockR` block rests on the single polarity-general
    `GatedScanComplete`. -/
theorem gated_covered_of_gatedScanComplete (H : GatedScanComplete) (s : AdmittedState D Δ)
    (hv : Block1Empty.blockView s) (hgR : s.GateBlockR) : s.Covered := by
  by_cases hstr : Block1Arm.GapHeadStructural s
  · exact Block1Arm.covered_of_gapHeadStructural s hstr
  · by_cases e15 : composeForgetGate s.hD s.hwa s.c s.w s.recur = none
    · by_cases e16 : composeForgetGateContra s.hD s.hwb s.c s.w s.recur = none
      · by_cases e17 : composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur = none
        · have h19 := (composeLoanCancel_isSome_eq s.hwa s.hwb s.c s.hr s.hf s.w s.recur).trans
            (H s hv hgR hstr e15 e16 e17)
          exact s.covered_of_composeLoanCancel_isSome h19
        · exact s.covered_of_composeForgetGateInv_isSome (Option.ne_none_iff_isSome.mp e17)
      · exact s.covered_of_composeForgetGateContra_isSome (Option.ne_none_iff_isSome.mp e16)
    · exact covered_of_composeForgetGate_isSome s (Option.ne_none_iff_isSome.mp e15)

/-- ⭐ **`ContractiblePairExists` implies the INVARIANT slice of `GatedScanComplete`.**  At
    invariant, `composeForgetGate`/`Contra` decline structurally (wrong variance); when
    `composeForgetGateInv` also declines, `ContractiblePairExists` supplies the scan — so the
    invariant instances of the unified core are exactly this lane's obligation. -/
theorem gatedScanComplete_invariant_of_contractiblePairExists (H : ContractiblePairExists)
    (s : AdmittedState D Δ) (hv : Block1Empty.blockView s) (hp : s.p = .invariant)
    (hgR : s.GateBlockR) (_e15 : composeForgetGate s.hD s.hwa s.c s.w s.recur = none)
    (_e16 : composeForgetGateContra s.hD s.hwb s.c s.w s.recur = none)
    (_e17 : composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur = none)
    (hstr : ¬ Block1Arm.GapHeadStructural s) :
    (GenChain.asLoanCancelBlk? s.w.1).isSome = true :=
  H s hv ⟨not_gateBlock_of_invariant s hp, hgR⟩ hstr

/-! ## §9 — ⭐⭐⭐ THE LENGTH ≥ 3 INDUCTION: `asLoanCancelBlk?` fires from ANY contractible pair

The scan `GenChain.asLoanCancelBlk?` (`Step/BlockCancel.lean:502`) is **tail-monotone**: on a
`.cons g (.cons h t)` it tries the head pair `(g,h)` and, failing, **recurses on the tail**
`.cons h t`.  ⇒ if *any* adjacent pair along the chain contracts, the scan reaches and fires
on it.  `not_isSingle` removes the length-1 base case.  This is the length ≥ 3 induction, done
once and for all: it lifts the length-2 sockets (§13-15) to arbitrary length. -/

/-- **A chain has a contractible adjacent pair** — the fixed point the scan searches for. -/
def _root_.BorrowCheck.BC.GenChain.HasContractiblePair {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} : {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single _ => False
  | _, _, .cons g (.single h) =>
      (g.pairStep? h).isSome = true ∨ (g.pairContractBlk? h).isSome = true
  | _, _, .cons g (.cons h t) =>
      (g.pairStep? h).isSome = true ∨ (g.pairContractBlk? h).isSome = true
        ∨ (GenChain.cons h t).HasContractiblePair

/-- ⭐⭐⭐ **THE INDUCTION — the scan fires from any contractible pair, at any length.**
    Structural induction on the chain; the head pair either fires (base) or the search
    recurses into the tail (step).  Closes the length ≥ 3 residual of Addendum 6. -/
theorem _root_.BorrowCheck.BC.GenChain.asLoanCancelBlk?_isSome_of_hasContractiblePair
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.HasContractiblePair →
    (GenChain.asLoanCancelBlk? c).isSome = true
  | _, _, .single _, h => absurd h (by simp [GenChain.HasContractiblePair])
  | _, _, .cons g (.single h), hc => by
      simp only [GenChain.HasContractiblePair] at hc
      rcases hc with hstep | hpc
      · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hstep
        simp only [GenChain.asLoanCancelBlk?, Option.isSome_some, hr]
      · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hpc
        cases hstep : g.pairStep? h with
        | some r' => simp only [GenChain.asLoanCancelBlk?, Option.isSome_some, hstep]
        | none => simp only [GenChain.asLoanCancelBlk?, Option.isSome_some, hstep, hr]
  | _, _, .cons g (.cons h t), hc => by
      simp only [GenChain.HasContractiblePair] at hc
      rcases hc with hstep | hpc | htail
      · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hstep
        simp only [GenChain.asLoanCancelBlk?, Option.isSome_some, hr]
      · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hpc
        cases hstep : g.pairStep? h with
        | some r' => simp only [GenChain.asLoanCancelBlk?, Option.isSome_some, hstep]
        | none => simp only [GenChain.asLoanCancelBlk?, Option.isSome_some, hstep, hr]
      · have ih := GenChain.asLoanCancelBlk?_isSome_of_hasContractiblePair (GenChain.cons h t) htail
        cases hstep : g.pairStep? h with
        | some r' => simp only [GenChain.asLoanCancelBlk?, Option.isSome_some, hstep]
        | none =>
            cases hpc : g.pairContractBlk? h with
            | some r' => simp only [GenChain.asLoanCancelBlk?, Option.isSome_some, hstep, hpc]
            | none =>
                obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ih
                simp only [GenChain.asLoanCancelBlk?, Option.isSome_some, hstep, hpc, hv]

/-- ⭐⭐⭐ **`ContractiblePairExists` REDUCES to `HasContractiblePair` on the domain.**
    Via the §9 induction, `asLoanCancelBlk? s.w.1` fires as soon as `s.w.1` has *any*
    contractible adjacent pair — length-agnostic.  ⇒ the whole invariant obligation is now
    the pure, arm-free, rec-free, **length-agnostic** structural claim `DomainHasContractiblePair`. -/
def DomainHasContractiblePair : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → s.GateDiff → ¬ Block1Arm.GapHeadStructural s →
    s.w.1.HasContractiblePair

theorem contractiblePairExists_of_domainHasContractiblePair (H : DomainHasContractiblePair) :
    ContractiblePairExists :=
  fun s hv hd hstr =>
    GenChain.asLoanCancelBlk?_isSome_of_hasContractiblePair s.w.1 (H s hv hd hstr)

/-! ## §10 — ⭐⭐ THE ATOM ENUMERATED: `pairContract?` DECLINES ON A `bot` GATE

`SubtypeT.pairContract?` (`Step/Loans.lean:3827`) fires on **exactly three** rows —
`[shrBorrowDeadRight, shrBorrow]`, `[mutBorrowDeadRight, mutBorrow]`, `[shrBorrow,
shrBorrowDeadRight]` — with a `| _ => none` fall-through.  A `Subtype-Bot` gate matches
**none** of them (on either side), so `[bot, comparison]` does **not** contract via
`pairContract?`.  ⇒ the atom "`[gate, comparison] ⇒ pairContractBlk? fires`" is **FALSE**
for the `bot` third of the gate alphabet. -/

/-- ⭐⭐ **A `bot` gate never contracts (as the LEFT element).**  `SubtypeT.pairContract?`
    has no `bot` row; the `cases` on the left derivation lands in `| _ => none`. -/
theorem subtypeT_pairContract_bot_left_none {Γ : LftCtx} {a τ τ_b b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (hv : a = τ) (hv' : (Value.bot τ_b) = Value.bot τ_b)
    (hfb : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ)
    (hh : SubtypeT D Δ Γ (Value.bot τ_b) b) :
    SubtypeT.pairContract? hD hwa (SubtypeT.bot hv hv' hfb hc) hh = none := by
  simp only [SubtypeT.pairContract?]

/-! ## §11 — ⭐⭐⭐ THE CORRECTED OBLIGATION (arm 17 ∨ arm 19, exhaustive split)

Addendum 8 refuted the pure-arm-19 `ContractiblePairExists`: the both-forget-gate slice is
served by **arm 17**, not arm 19.  The honest replacement is the arm-19 obligation
**restricted to states where arm 17 declines** — strictly weaker, and it makes the split
into `GapInvConsResidue`'s two disjuncts **exhaustive by construction** (a `by_cases` on
whether arm 17 fires).  ⚠ `GatedScanComplete` (§8) did **not** need re-stating: it already
conditions on `composeForgetGate/Contra/Inv = none`, so it only ever asked for arm 19 where
the gate arms decline — it was `ContractiblePairExists`, the *unconditional* arm-19 claim,
that was too strong. -/

/-- ⭐⭐⭐ **`RestrictedArm19`** — the corrected obligation.  Arm 19 fires **only where arm 17
    declines**.  Strictly weaker than `ContractiblePairExists` (which demanded arm 19 even on
    the both-forget-gate slice that arm 17 serves).  ⚠ Hypothesis status: **OPEN**. -/
def RestrictedArm19 : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → s.GateDiff → ¬ Block1Arm.GapHeadStructural s →
    composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur = none →
    (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true

/-- ⭐⭐⭐ **`GapInvConsResidue` from the CORRECTED obligation — exhaustive split.**  For each
    residue state, arm 17 either fires (`Or.inl`) or declines, in which case `RestrictedArm19`
    supplies arm 19 (`Or.inr`).  The split is total (`by_cases`), so this reduction is sound
    where `gapInvConsResidue_of_contractiblePairExists` (pure arm 19) was **not**. -/
theorem gapInvConsResidue_of_restrictedArm19 (H : RestrictedArm19) :
    GapInvConsReduce.GapInvConsResidue := by
  intro D Δ s hv hd hstr
  cases e17 : composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur with
  | none => exact Or.inr (H s hv hd hstr e17)
  | some v => exact Or.inl rfl

/-- ⭐⭐ **The arm-17 slice IS served, not a residual.**  If arm 17 fires, the residue's first
    disjunct is discharged directly — this is the both-forget-gate slice the pure-arm-19 form
    wrongly excluded. -/
theorem residue_disjunct_of_composeForgetGateInv_isSome (s : AdmittedState D Δ)
    (h17 : (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true) :
    (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true
    ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true :=
  Or.inl h17

/-- ⭐⭐ **`RestrictedArm19` from the `HasContractiblePair` induction (§9), arm-17-restricted.**
    The arm-19 side of the corrected obligation reduces — via the length-agnostic §9
    induction — to: on an arm-17-declining residue state, the normalised chain has a
    contractible pair.  ⚠ Hypothesis status: **OPEN** (shrunk from `DomainHasContractiblePair`
    by the arm-17-declines restriction). -/
def RestrictedDomainHasContractiblePair : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → s.GateDiff → ¬ Block1Arm.GapHeadStructural s →
    composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur = none →
    s.w.1.HasContractiblePair

theorem restrictedArm19_of_restrictedDomainHasContractiblePair
    (H : RestrictedDomainHasContractiblePair) : RestrictedArm19 :=
  fun s hv hd hstr e17 =>
    (composeLoanCancel_isSome_eq s.hwa s.hwb s.c s.hr s.hf s.w s.recur).trans
      (GenChain.asLoanCancelBlk?_isSome_of_hasContractiblePair s.w.1 (H s hv hd hstr e17))

/-! ## §12 — ⭐⭐⭐ `GapRest` IS SUBSUMED by the unified core `GatedScanComplete`

`gated_covered_of_gatedScanComplete` (§8) discharges **every** `blockView ∧ GateBlockR` state,
at **all** variances.  At covariant, `GateBlock` and `GateBlockR` are defeq
(`GenChain.gateBlockCov_covariant`), so a covariant `GateBlock` state is a `GateBlockR` state —
hence `GapRest` (covariant) is just an instance of the core.  ⇒ `h3` rests on `GatedScanComplete`
**alone**, not on `GapRest ∧ ContractiblePairExists`. -/

/-- **`GateBlock ⇒ GateBlockR` at covariant** (defeq). -/
theorem gateBlockR_of_gateBlock_covariant (s : AdmittedState D Δ)
    (hp : s.p = .covariant) (hg : s.GateBlock) : s.GateBlockR := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  subst hp
  exact hg

/-- ⭐⭐⭐ **`GapRest` from the unified core.**  The covariant slice is an instance of
    `gated_covered_of_gatedScanComplete`; `GapRest`'s `¬IsSingle` and
    `¬(EndsInGate ∧ CrossableFront)` hypotheses are unused.  ⇒ `GapRest` is **not a separate
    input** to `h3` — `GatedScanComplete` covers it.  ⚠ [hypothesis: `GatedScanComplete` OPEN]. -/
theorem gapRest_of_gatedScanComplete (H : GatedScanComplete) : GateBlockServe.GapRest :=
  fun s hv hg _hns hp _hcross =>
    gated_covered_of_gatedScanComplete H s hv (gateBlockR_of_gateBlock_covariant s hp hg)

/-! ## §13 — ⚠ escape (a) is REFUTED: a `mutBorrowDeadRight` gate is NOT structurally read

The brief's escape (a) was: *a `mutBorrowDeadRight` element concludes at `mutBorrow`, so a
mutBorrow-structural chain is `GapHeadStructural` ⇒ out of domain.*  ⛔ **This does not hold.**
`SubtypeVT.descMutBorrow?` (`Step/Loans.lean:1172`) — the reader behind `composeMutBorrow` /
`GapHeadStructural` — fires **only** on the structural `Subtype-MutableBorrow` rule; a
`mutBorrowDeadRight` **gate** (a forget rule that merely *concludes at* `mutBorrow`) matches its
`| _ => none`.  So `composeMutBorrow` declines on a gate-containing chain: being mutBorrow-**shaped**
is not being mutBorrow-**structural**.  ⇒ escape (a) cannot close the atom. -/

/-- ⚠ **`descMutBorrow?` declines on a `mutBorrowDeadRight` gate** — the reader reads the RULE,
    not the endpoint shape.  Refutes escape (a): the gate is not `GapHeadStructural`-visible. -/
theorem descMutBorrow?_mutBorrowDeadRight_none {Γ : LftCtx} {v₀ : Value}
    {α : Option Lifetime} {τ_p τ_c : Value}
    (hdead : LftDead Γ α) (hf : ForgettableT D Δ Γ false v₀) (hpc : Compat D τ_p τ_c)
    (hc : Compat D v₀ (Value.mutBorrow α τ_p τ_c)) :
    SubtypeVT.descMutBorrow?
      (SubtypeVT.covariant (SubtypeT.mutBorrowDeadRight (v₀ := v₀) rfl hdead hf hpc hc))
      = none := by
  simp only [SubtypeVT.descMutBorrow?]

/-! ## §14 — ⭐⭐⭐ ESCAPE (b): "you cannot revive a dead borrow" (deadness propagates)

laneQuant's `bot`-vs-`mutBorrow` asymmetry, formalised.  `bot ≤ bot` is a gate in **both**
directions (no lifetime), so `invBotElem` is inhabited.  For `mutBorrow`, subtyping
`mutBorrow(dead α) ≤ mutBorrow(β)` **forces `β` dead** — by the structural rule
(`LftGe Γ α β = LftLe Γ β α`, then `LftDead.leDead`) or by the `mutBorrowDeadRight` gate (its
own `LftDead` premise).  ⇒ you cannot go from a dead borrow to a **live** one, and the
backward half of an invariant `mutBorrowDeadRight` element (which must reach the live shared
middle) is uninhabited. -/

/-- ⭐⭐⭐ **DEADNESS PROPAGATES through `mutBorrow` subtyping.**  Local `SubtypeT` inversion:
    only the structural `mutBorrow` rule and the `mutBorrowDeadRight` gate conclude
    `mutBorrow → mutBorrow`, and each forces the target lifetime dead.  This is the
    "can't revive a dead borrow" fact — non-circular, no `Reachable`, no witness. -/
theorem mutBorrowDead_le_imp_dead {Γ : LftCtx} {α β : Option Lifetime}
    {τ_p τ_c τ'_p τ'_c : Value}
    (h : SubtypeT D Δ Γ (Value.mutBorrow α τ_p τ_c) (Value.mutBorrow β τ'_p τ'_c))
    (hα : LftDead Γ α) : LftDead Γ β := by
  cases h
  case mutBorrow hge _ _ heq1 heq2 =>
      rw [Value.mutBorrow.injEq] at heq1 heq2
      obtain ⟨rfl, _, _⟩ := heq1
      obtain ⟨rfl, _, _⟩ := heq2
      exact LftDead.leDead hα hge
  case mutBorrowDeadRight _ _ _ _ heq =>
      rw [Value.mutBorrow.injEq] at heq
      obtain ⟨rfl, _, _⟩ := heq
      assumption
  all_goals simp_all

/-- ⭐ **You cannot subtype a dead borrow to a LIVE one** — the crisp consequence of
    `mutBorrowDead_le_imp_dead`.  This is the uninhabitedness that kills an invariant
    `mutBorrowDeadRight` whose backward half must reach a **live** `mutBorrow` neighbour. -/
theorem no_revive_to_live {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Value}
    (h : SubtypeT D Δ Γ (Value.mutBorrow α τ_p τ_c) (Value.mutBorrow β τ'_p τ'_c))
    (hα : LftDead Γ α) (hβ : ¬ LftDead Γ β) : False :=
  hβ (mutBorrowDead_le_imp_dead h hα)

/-! ## §15 — the loan-arm consumer check on `[loan-dead-left, invBotElem]` at INVARIANT

Addendum 14's binding case: `invBotElem`'s predecessor concludes at `bot` and could be a
loan-dead-left elimination.  At **invariant**, that predecessor is a `Gen.both` (a D3
loan-family pair, `both(mutLoanDeadLeft, mutLoanRight)` — `IsInvGated` clause 3).  The
dead-left arms 11/12 read `Gen.asMutLoanDeadLeftFirst?` / `asShrLoanDeadLeftFirst?`, which are
**`| both _ _ => none`** — so they DECLINE on the invariant `both`.  ⇒ the brief's "head-read
elim ⇒ direct hit for arms 11/12" is FALSE at invariant. -/

/-- ⚠ **Arm 12's head reader declines on a `both`.**  `asMutLoanDeadLeftFirst?` fires only on a
    `base` element; at invariant the loan-dead-left pair is a `Gen.both`, so arm 12 declines. -/
theorem asMutLoanDeadLeftFirst?_both_none {a b : Value}
    (g₀ : Gen D Δ Γ .covariant a b) (g₁ : Gen D Δ Γ .covariant b a) :
    (Gen.both g₀ g₁).asMutLoanDeadLeftFirst? = none := by
  simp only [Gen.asMutLoanDeadLeftFirst?]

/-- ⚠ **Arm 11's head reader likewise declines on a `both`.** -/
theorem asShrLoanDeadLeftFirst?_both_none {a b : Value}
    (g₀ : Gen D Δ Γ .covariant a b) (g₁ : Gen D Δ Γ .covariant b a) :
    (Gen.both g₀ g₁).asShrLoanDeadLeftFirst? = none := by
  simp only [Gen.asShrLoanDeadLeftFirst?]

/-! ## §16 — the interior-invariant-gate arm: DOMAIN VIEW (bankable) + design

The unserved config (`[D3-loan-pair, invBotElem]`, Addendum 15) and laneH1's §A (`content ++
base(gate) ++ reverse(promise)`) share ONE shape: **a chain that `HoldsInvGated` (some element
is `IsInvGated`) but which arm 17 does not serve** (the gate is not a forget gate at *both*
ends).  The bankable domain view is `HoldsInvGated` (`GlobalCoverage.lean:1264`); `AllInvGated`
below is the sub-shape of the D3-loan-pair config (every element `IsInvGated`). -/

/-- **Every element of the chain is `IsInvGated`.**  The precise shape of the
    `[D3-loan-pair, invBotElem]` config (both elements `IsInvGated`: clause 3, clause 1). -/
def _root_.BorrowCheck.BC.GenChain.AllInvGated {p : Variance} :
    {a b : Value} → GenChain D Δ Γ p a b → Prop
  | _, _, .single g => Gen.IsInvGated g
  | _, _, .cons g t => Gen.IsInvGated g ∧ GenChain.AllInvGated t

/-- ⭐ **`AllInvGated ⟹ HoldsInvGated`** — the config lands in the interior-gate arm's domain
    (`HoldsInvGated`), which the arm must serve and which also contains laneH1's §A. -/
theorem holdsInvGated_of_allInvGated {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → c.AllInvGated → c.HoldsInvGated
  | _, _, .single _, h => h
  | _, _, .cons _ t, h => Or.inr (holdsInvGated_of_allInvGated t h.2)

/-- ⭐⭐⭐ **`AllInvGated ⟹ AllElemViewQ` (blockView).**  Every `IsInvGated` element is
    `HasElemViewQ` (right disjunct), so an all-`IsInvGated` chain is `blockView`.  ⇒ the
    interior-gate slice is **within `blockView`** — DISJOINT from laneH1's `Third`
    (`= ¬blockView ∧ …`).  laneH1's conjecture `Third ⊆ interior-gate slice` is **FALSE**. -/
theorem allElemViewQ_of_allInvGated {p : Variance} :
    {a b : Value} → (c : GenChain D Δ Γ p a b) → (hnr : c.NoRefl) →
    c.AllInvGated → c.AllElemViewQ hnr
  | _, _, .single _, _, h => Or.inr h
  | _, _, .cons _ t, hnr, h => ⟨Or.inr h.1, allElemViewQ_of_allInvGated t hnr.2 h.2⟩

/-! ## §17 — the `.both`-keyed reader foundation (bankable)

The interior-gate arm must read a `.both` head; the entire shipped loan/dead-left reader family
is `base`-keyed (`| both _ _ => none`).  ⭐ **The bridge is `InvSplit.Gen.halvesS`**: it projects a
`.both` (and a `.base`-invariant) into its two **covariant** halves, on which the *existing*
`base`-keyed readers fire.  So the arm's reader is `halvesS` + the shipped base loan readers — a
mirror of `composeMutLoanRightInv` (arm 18), **not** a wholly new reader. -/

/-- ⭐⭐ **`halvesS` on a `both` is its two halves, definitionally.**  The `.both`-keyed reader
    reduces to the shipped base readers on `g₀` (a→b) and `g₁` (b→a).  For the D3 loan pair
    `both(mutLoanDeadLeft, mutLoanRight)`, `g₀.asMutLoanDeadLeftFirst?` and
    `g₁.asMutLoanRightLast?` fire — exactly `IsInvGated` clause 3. -/
theorem halvesS_both {a b : Value} (g₀ : Gen D Δ Γ .covariant a b)
    (g₁ : Gen D Δ Γ .covariant b a) :
    InvSplit.Gen.halvesS (Gen.both g₀ g₁) rfl = (g₀, g₁) := rfl

end GapInvLoanFamily
end BorrowCheck.BC

/-! ## §3 — GENERATED AUDIT -/

section Audit
#print axioms BorrowCheck.BC.GapInvLoanFamily.asForgetGate?_none_of_mutLoan
#print axioms BorrowCheck.BC.GapInvLoanFamily.asForgetGate?_none_of_shrLoan
#print axioms BorrowCheck.BC.GapInvLoanFamily.gen_asForgetGate?_none_of_base_mutLoan
#print axioms BorrowCheck.BC.GapInvLoanFamily.gen_asForgetGate?_none_of_base_shrLoan
#print axioms BorrowCheck.BC.GapInvLoanFamily.composeMutLoan_isSome_eq
#print axioms BorrowCheck.BC.GapInvLoanFamily.composeShrLoan_isSome_eq
#print axioms BorrowCheck.BC.GapInvLoanFamily.asMutLoanB?_both_isSome
#print axioms BorrowCheck.BC.GapInvLoanFamily.asShrLoanB?_both_isSome
#print axioms BorrowCheck.BC.GapInvLoanFamily.asMutLoan?_single_both_isSome
#print axioms BorrowCheck.BC.GapInvLoanFamily.asShrLoan?_single_both_isSome
#print axioms BorrowCheck.BC.GapInvLoanFamily.gapHeadStructural_of_asMutLoan?_isSome
#print axioms BorrowCheck.BC.GapInvLoanFamily.gapHeadStructural_of_asShrLoan?_isSome
#print axioms BorrowCheck.BC.GapInvLoanFamily.gapInvConsResidue_of_gapInvCons
#print axioms BorrowCheck.BC.GapInvLoanFamily.composeForgetGateInv_none_of_covHalf_none
#print axioms BorrowCheck.BC.GapInvLoanFamily.composeForgetGateInv_none_of_reverse_covHalf_none
#print axioms BorrowCheck.BC.GapInvLoanFamily.composeLoanCancel_isSome_eq
#print axioms BorrowCheck.BC.GapInvLoanFamily.gapInvConsResidue_of_contractiblePairExists
#print axioms BorrowCheck.BC.GapInvLoanFamily.not_gateBlock_of_invariant
#print axioms BorrowCheck.BC.GapInvLoanFamily.block3_invariant_covered_of_contractiblePairExists
#print axioms BorrowCheck.BC.GapInvLoanFamily.invariant_gated_covered_of_contractiblePairExists
#print axioms BorrowCheck.BC.GapInvLoanFamily.covered_of_composeForgetGate_isSome
#print axioms BorrowCheck.BC.GapInvLoanFamily.gated_covered_of_gatedScanComplete
#print axioms BorrowCheck.BC.GapInvLoanFamily.gatedScanComplete_invariant_of_contractiblePairExists
#print axioms BorrowCheck.BC.GenChain.asLoanCancelBlk?_isSome_of_hasContractiblePair
#print axioms BorrowCheck.BC.GapInvLoanFamily.contractiblePairExists_of_domainHasContractiblePair
#print axioms BorrowCheck.BC.GapInvLoanFamily.subtypeT_pairContract_bot_left_none
#print axioms BorrowCheck.BC.GapInvLoanFamily.gapInvConsResidue_of_restrictedArm19
#print axioms BorrowCheck.BC.GapInvLoanFamily.restrictedArm19_of_restrictedDomainHasContractiblePair
#print axioms BorrowCheck.BC.GapInvLoanFamily.gapRest_of_gatedScanComplete
#print axioms BorrowCheck.BC.GapInvLoanFamily.descMutBorrow?_mutBorrowDeadRight_none
#print axioms BorrowCheck.BC.GapInvLoanFamily.mutBorrowDead_le_imp_dead
#print axioms BorrowCheck.BC.GapInvLoanFamily.no_revive_to_live
#print axioms BorrowCheck.BC.GapInvLoanFamily.asMutLoanDeadLeftFirst?_both_none
#print axioms BorrowCheck.BC.GapInvLoanFamily.asShrLoanDeadLeftFirst?_both_none
#print axioms BorrowCheck.BC.GenChain.AllInvGated
#print axioms BorrowCheck.BC.GapInvLoanFamily.holdsInvGated_of_allInvGated
#print axioms BorrowCheck.BC.GapInvLoanFamily.allElemViewQ_of_allInvGated
#print axioms BorrowCheck.BC.GapInvLoanFamily.halvesS_both
end Audit
