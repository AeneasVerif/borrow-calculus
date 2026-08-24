import BorrowCheck.BC.Proofs.Transitivity.Scratch.FallThrough
import BorrowCheck.BC.Proofs.Transitivity.Scratch.InvGatedServe

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockRepair — laneGB.

  ⭐⭐ **Repair of the `GateBlock` seam recorded as a KNOWN DEFECT in
  `FallThrough.lean` §GB.1.**

  The defect: `AdmittedState.GateBlock` is `s.w.1.AnyGate`, and `AnyGate` reads
  `Gen.asForgetGate?`, which is **identically `none` off covariant**
  (`Gen.asForgetGate?_eq_none_of_invariant`, `_of_contravariant`).  So the old
  block is covariant-only in content, and `InvGatedServe.ceChain2` — an
  **invariant** chain whose tail element is a `Subtype-SharedBorrow-Dead-Right`
  gate — is misclassified into block 4 ("gate-free").

  ⭐ **The repair, ADDITIVE (this module only adds; `FallThrough.lean` is frozen).**
  Re-base the predicate on the **covariant halves** the invariant arm itself
  reads: `composeForgetGateInv` consults `GenChain.forgetGateBack?` on
  `w.1.covHalf` and on `w.1.reverse.covHalf` (`SubtypeTCompose.lean:1767`).  The
  new predicate `GenChain.GateBlockCov` reads `AnyGate` on those covariant
  halves at `invariant`, and coincides with the old `AnyGate` at `covariant`.

  ⭐ **Non-vacuity is preserved.**  The new cover theorem
  `AdmittedState.blocks_exhaustive'` has **no hypotheses**, `V` stays a
  parameter, and the four blocks are indexed by the domain — exactly the
  properties that made `blocks_exhaustive` safe where `globalCoverageA` was not.

  ⭐⭐ **Acceptance test**: `InvGatedServe.ceChain2` **IS** in the repaired gate
  block (`ceChain2_gateBlockCov`), and — being a two-element chain — lands in
  **block 3** (`gate ∧ ¬IsSingle`), the arm-19 block, not in block 4.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC

open InvGatedServe

/-! ## §1 — THE REPAIRED GATE PREDICATE, RE-BASED ON THE COVARIANT HALVES -/

/-- ⭐⭐ **The gate block predicate, re-based on the covariant halves.**

    Each polarity reads the chain the way `composeFuel`'s gate arms read it:

    * `covariant`     — `composeForgetGate` reads `forgetGateBackOr?` on `w.1`
      directly, so the block is `c.AnyGate` (identical to the old `GateBlock`
      here — nothing covariant is lost);
    * `contravariant` — `composeForgetGateContra` reads the chain through its
      reversal (`GenChain.reverse` turns the contravariant chain into the
      covariant chain the `F` machinery expects), so the block is
      `c.reverse.AnyGate`;
    * `invariant`     — `composeForgetGateInv` reads `forgetGateBack?` on
      **both** `w.1.covHalf` and `w.1.reverse.covHalf`, so the block is
      `c.covHalf.AnyGate ∨ c.reverse.covHalf.AnyGate`.

    ⚠ Stated as `cases p` (not a structural `match`) for the same reason
    `composeForgetGateInv` is: `GenChain.covHalf` only typechecks at `invariant`,
    and `cases p` refines the chain's type in each branch. -/
def GenChain.GateBlockCov {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) : Prop := by
  cases p with
  | covariant => exact c.AnyGate
  | contravariant => exact c.reverse.AnyGate
  | invariant => exact c.covHalf.AnyGate ∨ c.reverse.covHalf.AnyGate

/-- ⭐ At `covariant` the repaired predicate is **defeq** to the old `AnyGate`, so
    everything the old block served at covariant (`laneH3`'s §G, via
    `anyGate_of_endsInGate`) is still in the new block. -/
theorem GenChain.gateBlockCov_covariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b) :
    c.GateBlockCov ↔ c.AnyGate := Iff.rfl

/-- ⭐ The invariant reading, unfolded: a gate somewhere in **either** covariant
    half. -/
theorem GenChain.gateBlockCov_invariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .invariant a b) :
    c.GateBlockCov ↔ (c.covHalf.AnyGate ∨ c.reverse.covHalf.AnyGate) := Iff.rfl

/-- The repaired block on a packaged state — reads `s.w.1`, the **normalised**
    chain, exactly as every arm does. -/
def AdmittedState.GateBlockR {D : DeclCtx} {Δ : TyVarCtx}
    (s : AdmittedState D Δ) : Prop := s.w.1.GateBlockCov

/-! ## §2 — THE REPAIRED COVER: exhaustive, hypothesis-free, `V` a parameter -/

/-- ⭐⭐ **THE REPAIRED COVER IS EXHAUSTIVE.**  Every admitted state falls in one
    of four blocks, for **every** viewing predicate `V`, using the repaired gate
    predicate `GateBlockR`.

    ⛔ Like `AdmittedState.blocks_exhaustive`, this has **NO hypotheses**, so it
    cannot be vacuous — the failure that killed `globalCoverageA`.  `V` is a
    parameter, not pinned to `GenChain.AllElemViewQ`. -/
theorem AdmittedState.blocks_exhaustive' {D : DeclCtx} {Δ : TyVarCtx}
    (V : AdmittedState D Δ → Prop) (s : AdmittedState D Δ) :
    (¬ V s)
    ∨ (V s ∧ s.GateBlockR ∧ s.IsSingle)
    ∨ (V s ∧ s.GateBlockR ∧ ¬ s.IsSingle)
    ∨ (V s ∧ ¬ s.GateBlockR) := by
  by_cases hv : V s
  · by_cases hg : s.GateBlockR
    · rcases s.isSingle_or_not with hs | hs
      · exact Or.inr (Or.inl ⟨hv, hg, hs⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hv, hg, hs⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hv, hg⟩))
  · exact Or.inl hv

/-- ⭐ **The repaired cover, in the form the restatement consumes.**  If every
    block is served, every admitted state is served. -/
theorem AdmittedState.covered_of_blocks' {D : DeclCtx} {Δ : TyVarCtx}
    (V : AdmittedState D Δ → Prop)
    (h1 : ∀ s : AdmittedState D Δ, ¬ V s → s.Covered)
    (h2 : ∀ s : AdmittedState D Δ, V s → s.GateBlockR → s.IsSingle → s.Covered)
    (h3 : ∀ s : AdmittedState D Δ, V s → s.GateBlockR → ¬ s.IsSingle → s.Covered)
    (h4 : ∀ s : AdmittedState D Δ, V s → ¬ s.GateBlockR → s.Covered)
    (s : AdmittedState D Δ) : s.Covered := by
  rcases AdmittedState.blocks_exhaustive' V s with h | ⟨hv, hg, hs⟩ | ⟨hv, hg, hs⟩ | ⟨hv, hg⟩
  · exact h1 s h
  · exact h2 s hv hg hs
  · exact h3 s hv hg hs
  · exact h4 s hv hg

/-- ⭐⭐ …and therefore the whole obligation, in one line, off the repaired cover.
    ⛔ Hypotheses, not results. -/
theorem coverageProviderN_of_blocks' {D : DeclCtx} {Δ : TyVarCtx}
    (V : AdmittedState D Δ → Prop)
    (h1 : ∀ s : AdmittedState D Δ, ¬ V s → s.Covered)
    (h2 : ∀ s : AdmittedState D Δ, V s → s.GateBlockR → s.IsSingle → s.Covered)
    (h3 : ∀ s : AdmittedState D Δ, V s → s.GateBlockR → ¬ s.IsSingle → s.Covered)
    (h4 : ∀ s : AdmittedState D Δ, V s → ¬ s.GateBlockR → s.Covered) :
    CoverageProviderN D Δ :=
  coverageProviderN_iff_forall_covered.mpr
    (fun s => AdmittedState.covered_of_blocks' V h1 h2 h3 h4 s)

/-! ## §3 — ⭐⭐ THE ACCEPTANCE TEST: `ceChain2` IS IN THE REPAIRED GATE BLOCK

The old `GateBlock` put `ceChain2` in block 4 (`GenChain.not_anyGate_of_invariant`
proves `¬ (ceChain2).AnyGate`).  The repaired `GateBlockCov` puts it in the gate
block, because its **forward** covariant half `ceChain2.covHalf` ends in a gate
(the tail element's forward half is `Subtype-SharedBorrow-Dead-Right`). -/

variable {Δ : TyVarCtx} {Γ : LftCtx}

/-- ⭐ `ceChain2`'s forward covariant half contains a gate.  Its last element's
    forward half is the `Subtype-SharedBorrow-Dead-Right` gate, so `EndsInGate`
    holds by `rfl` and `anyGate_of_endsInGate` lifts it to `AnyGate`. -/
theorem ceChain2_covHalf_anyGate (Z : Value) :
    (ceChain2 (Δ := Δ) (Γ := Γ) Z).covHalf.AnyGate :=
  GenChain.anyGate_of_endsInGate _ (by rfl)

/-- ⭐⭐ **THE OLD PREDICATE MISCLASSIFIED `ceChain2` — proved.**  The old block
    (`AnyGate` on the invariant chain directly) does **not** contain it. -/
theorem ceChain2_not_old_gateBlock (Z : Value) :
    ¬ (ceChain2 (Δ := Δ) (Γ := Γ) Z).AnyGate :=
  GenChain.not_anyGate_of_invariant _

/-- ⭐⭐⭐ **THE REPAIRED PREDICATE DOES contain `ceChain2`.**  The state the old
    seam sent to block 4 lands in the gate block. -/
theorem ceChain2_gateBlockCov (Z : Value) :
    (ceChain2 (Δ := Δ) (Γ := Γ) Z).GateBlockCov :=
  (GenChain.gateBlockCov_invariant _).mpr (Or.inl (ceChain2_covHalf_anyGate Z))

/-- `ceChain2` is a two-element chain, so it is not a single. -/
theorem ceChain2_not_single (Z : Value) :
    ¬ ∃ g, (ceChain2 (Δ := Δ) (Γ := Γ) Z) = GenChain.single g := by
  rintro ⟨g, h⟩
  simp only [ceChain2] at h
  exact absurd h (by simp)

/-- ⭐ **The block-3 shape, at the state level.**  `GateBlockR` and `IsSingle`
    read only `s.w.1`, so a state that satisfies `V`, whose normalised chain is
    in the repaired gate block and is not a single, lands in **block 3**
    (`V ∧ GateBlockR ∧ ¬IsSingle`) of `blocks_exhaustive'` — never in block 4.

    ⚠ The classification is a property of `s.w.1` alone; a concrete
    `AdmittedState` additionally carries the normalisation witness `hw` and a
    `ComposeRec` budget, neither of which the classification consults, and whose
    dependent endpoints make a `s.w.1 = ceChain2 Z` hypothesis ill-typed at a
    state of unfixed polarity.  The witnessing premises are exactly the two
    chain-level facts `ceChain2_gateBlockCov` and `ceChain2_not_single`. -/
theorem AdmittedState.in_block3_of_gateBlockCov {D : DeclCtx} {Δ' : TyVarCtx}
    (V : AdmittedState D Δ' → Prop) (s : AdmittedState D Δ')
    (hv : V s) (hg : s.w.1.GateBlockCov) (hns : ¬ s.IsSingle) :
    V s ∧ s.GateBlockR ∧ ¬ s.IsSingle := ⟨hv, hg, hns⟩

/-! ## §4 — ⭐ BLOCK 4 IS STILL NONEMPTY, AND THE 2/3 SPLIT IS STILL FORCED

The repair moves gated invariant states **out** of block 4, but block 4
(`gate-free`) is not emptied: any chain with no forget-gate in either covariant
half stays there.  `InvGatedServe.ceEntry2` — a covariant chain of two
`Subtype-Adt` congruences — is such a witness. -/

/-- ⭐ **Block 4 remains nonempty.**  `ceEntry2` is gate-free: its elements are
    ADT congruences, which no forget-gate view reads. -/
theorem ceEntry2_not_gateBlockCov (T : String) (Z : Value) :
    ¬ (ceEntry2 (Δ := Δ) (Γ := Γ) T Z).GateBlockCov := by
  have h1 : (Gen.base (SubtypeVT.covariant (ceParent2 (Δ := Δ) (Γ := Γ) T Z))).asForgetGate?
      = none := rfl
  have h2 : (Gen.base (SubtypeVT.covariant (ceParent2' (Δ := Δ) (Γ := Γ) T Z))).asForgetGate?
      = none := rfl
  rw [GenChain.gateBlockCov_covariant]
  simp only [ceEntry2, GenChain.AnyGate, h1, h2, Option.isSome_none,
    Bool.false_eq_true, or_self, not_false_eq_true]

/-! ⭐ **The 2/3 split is still the right seam.**  Block 2 (`gate ∧ IsSingle`) and
block 3 (`gate ∧ ¬IsSingle`) must stay separate because arm 19
(`composeLoanCancel`) is **structurally blind at length one**
(`FallThrough.GenChain.asLoanCancelBlk?_single_eq_none`, and
`AdmittedState.arm19_blind_of_single`): a one-element normalised chain has no
adjacent pair, so the scanning contraction arm can never fire on block 2, and the
length seam is a genuine property of the domain — unchanged by the repair, which
only re-bases the *gate* axis, not the *length* axis.  `ceChain2` is two
elements (`ceChain2_not_single`), so it lands in **block 3**, the arm-19 block. -/

/-! ## §5 — GENERATED AUDIT — scope BY FILE PATH; validate on a WRAPPING control
    (`declineInhabitedWeak_of_declineInhabited`); measure on a FORCED rebuild. -/

section Audit
#print axioms BorrowCheck.BC.GenChain.GateBlockCov
#print axioms BorrowCheck.BC.GenChain.gateBlockCov_covariant
#print axioms BorrowCheck.BC.GenChain.gateBlockCov_invariant
#print axioms BorrowCheck.BC.AdmittedState.GateBlockR
#print axioms BorrowCheck.BC.AdmittedState.blocks_exhaustive'
#print axioms BorrowCheck.BC.AdmittedState.covered_of_blocks'
#print axioms BorrowCheck.BC.coverageProviderN_of_blocks'
#print axioms BorrowCheck.BC.ceChain2_covHalf_anyGate
#print axioms BorrowCheck.BC.ceChain2_not_old_gateBlock
#print axioms BorrowCheck.BC.ceChain2_gateBlockCov
#print axioms BorrowCheck.BC.ceChain2_not_single
#print axioms BorrowCheck.BC.AdmittedState.in_block3_of_gateBlockCov
#print axioms BorrowCheck.BC.ceEntry2_not_gateBlockCov
end Audit

end BorrowCheck.BC
