import BorrowCheck.BC.Proofs.Transitivity.Scratch.ArmMatrix
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FallThrough
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockRepair
import BorrowCheck.BC.Proofs.Transitivity.Scratch.InvGatedDispatch
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1Empty
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ScanDecline
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Hole11Fuse
import BorrowCheck.BC.Proofs.Transitivity.Scratch.InvContractServe

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.GateBlockServe —
  `laneBlock23`.  Serving lemmas for the two gate blocks of
  `AdmittedState.blocks_exhaustive` (FallThrough.lean §GB / §P5):

  * block 2 — `V ∧ GateBlock ∧ IsSingle`   (gate somewhere, one element);
  * block 3 — `V ∧ GateBlock ∧ ¬IsSingle`  (gate somewhere, ≥ 2 elements).

  ⭐ This module only ADDS — zero channel-3 exposure.  It is UNREGISTERED;
  verify with an explicit `lake build …GateBlockServe`, never `lake build Scratch`.
-/

namespace BorrowCheck.BC
namespace GateBlockServe

open ArmMatrix

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — Arm 15 (`composeForgetGate`) lifted from its reader

`ArmMatrix` characterises the *reader* `GenChain.forgetGateBackOr?`.  These two
lemmas lift that to `composeForgetGate.isSome` itself, at the covariant branch
where the arm is live. -/

/-- Arm 15's `isSome` is exactly its reader's `isSome`, on a covariant chain. -/
theorem composeForgetGate_covariant_isSome_iff
    {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    (composeForgetGate hD hwa c w rec).isSome = true ↔
      (GenChain.forgetGateBackOr? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 hwa).isSome = true := by
  simp only [composeForgetGate]
  cases h : GenChain.forgetGateBackOr? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 hwa with
  | none => simp
  | some v => simp

/-- ⭐ **Arm 15 fires on a covariant chain that ends in a gate and is `Shaped`**,
    for every `rec` (the `rec`-free sufficient condition, lifted from
    `ArmMatrix.forgetGateBackOr_isSome_of_endsInGate_of_shaped`). -/
theorem composeForgetGate_isSome_of_endsInGate_of_shaped
    {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (he : w.1.EndsInGate) (hs : ArmMatrix.Shaped w.1) :
    (composeForgetGate hD hwa c w rec).isSome = true :=
  (composeForgetGate_covariant_isSome_iff hD hwa c w rec).mpr
    (ArmMatrix.forgetGateBackOr_isSome_of_endsInGate_of_shaped hD _ w.1 he hs hwa)

/-- ⭐ **Arm 15 DECLINES on a covariant chain that does not end in a gate**, for
    every `rec` — the necessary condition, lifted from
    `ArmMatrix.forgetGateBackOr_eq_none_of_not_endsInGate`.  So `EndsInGate` is a
    *necessary* condition for arm 15 to fire. -/
theorem composeForgetGate_eq_none_of_not_endsInGate
    {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hne : ¬ w.1.EndsInGate) :
    composeForgetGate hD hwa c w rec = none := by
  simp only [composeForgetGate,
    ArmMatrix.forgetGateBackOr_eq_none_of_not_endsInGate hD _ w.1 hne hwa]

/-! ## §2 — `AnyGate` is identically false off covariant (contravariant half)

FallThrough §GB.1 ships `GenChain.not_anyGate_of_invariant`; the contravariant
mirror is not in the tree.  It follows from
`Gen.asForgetGate?_eq_none_of_contravariant` exactly as the invariant one does. -/

/-- ⛔ **No contravariant chain is in the gate block.**  Mirror of
    `GenChain.not_anyGate_of_invariant`. -/
theorem _root_.BorrowCheck.BC.GenChain.not_anyGate_of_contravariant
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} : {a b : Value} →
    (c : GenChain D Δ Γ .contravariant a b) → ¬ c.AnyGate
  | _, _, .single g, h => by
      simp only [GenChain.AnyGate, Gen.asForgetGate?_eq_none_of_contravariant g rfl,
        Option.isSome_none, Bool.false_eq_true] at h
  | _, _, .cons g t, h => by
      simp only [GenChain.AnyGate, Gen.asForgetGate?_eq_none_of_contravariant g rfl,
        Option.isSome_none, Bool.false_eq_true, false_or] at h
      exact GenChain.not_anyGate_of_contravariant t h

/-! ## §3 — BLOCK 2 (`V ∧ GateBlock ∧ IsSingle`) is SERVED by arm 15

`GateBlock` (= `w.1.AnyGate`) forces the chain covariant (§2 + §GB.1), and
`IsSingle` forces it to be `single g` with `g.asForgetGate?.isSome`.  A one-element
covariant gate chain is served by arm 15 with no transport step
(`ArmMatrix.forgetGateBackOr_isSome_of_single_gate`) — for every `rec`. -/

/-- ⭐⭐ **BLOCK 2 IS SERVED.**  Every admitted state with a gate somewhere and a
    one-element normalised chain is covered — by arm 15, unconditionally on `rec`.
    (`V` plays no role, so it is not required.) -/
theorem block2_served (s : AdmittedState D Δ)
    (hg : s.GateBlock) (hs : s.IsSingle) : s.Covered := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  simp only [AdmittedState.GateBlock] at hg
  simp only [AdmittedState.IsSingle] at hs
  cases p with
  | covariant =>
      obtain ⟨g, hgs⟩ := hs
      rw [hgs] at hg
      simp only [GenChain.AnyGate] at hg
      have harm : (composeForgetGate hD hwa c w recur).isSome = true := by
        refine (composeForgetGate_covariant_isSome_iff hD hwa c w recur).mpr ?_
        rw [hgs]
        exact ArmMatrix.forgetGateBackOr_isSome_of_single_gate hD
          ⟨(c.comp₁, c.decl, c.mass), recur⟩ g hwa hg
      -- arm 15 is the 15th of the 19 disjuncts of `Covered`
      iterate 14 (apply Or.inr)
      exact Or.inl harm
  | contravariant => exact absurd hg (GenChain.not_anyGate_of_contravariant _)
  | invariant => exact absurd hg (GenChain.not_anyGate_of_invariant _)

/-! ## §4 — Arm 17 (`composeForgetGateInv`) characterisation

Arm 17 fires (invariant only) exactly when BOTH covariant halves are served by
the shipped `forgetGateBack?`: `w.1.covHalf` (running `a → b`) and
`w.1.reverse.covHalf` (running `b → a`).  It uses the shipped `forgetGateBack?`
(not the `Or`/`Walk` fallback), so `ArmMatrix`'s `EndsInGate` bracket applies to
each half directly. -/

/-- Arm 17's `isSome` is the conjunction of its two half-readers, on an invariant
    chain. -/
theorem composeForgetGateInv_invariant_isSome_iff
    {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .invariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass)) :
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true ↔
      (GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1.covHalf hwa).isSome = true ∧
      (GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1.reverse.covHalf hwb).isSome = true := by
  simp only [composeForgetGateInv]
  cases h1 : GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1.covHalf hwa with
  | none => simp
  | some v =>
      cases h2 : GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1.reverse.covHalf hwb with
      | none => simp
      | some v' => simp

/-- ⭐ **Arm 17 FIRES** on an invariant chain whose two covariant halves each end
    in a gate and are `Shaped` — for every `rec`.  The precise sufficient
    condition, lifted per half from
    `ArmMatrix.forgetGateBack_isSome_of_endsInGate_of_shaped`. -/
theorem composeForgetGateInv_isSome_of_both
    {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .invariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (he1 : w.1.covHalf.EndsInGate) (hs1 : ArmMatrix.Shaped w.1.covHalf)
    (he2 : w.1.reverse.covHalf.EndsInGate) (hs2 : ArmMatrix.Shaped w.1.reverse.covHalf) :
    (composeForgetGateInv hD hwa hwb c w rec).isSome = true :=
  (composeForgetGateInv_invariant_isSome_iff hD hwa hwb c w rec).mpr
    ⟨ArmMatrix.forgetGateBack_isSome_of_endsInGate_of_shaped hD _ w.1.covHalf he1 hs1 hwa,
     ArmMatrix.forgetGateBack_isSome_of_endsInGate_of_shaped hD _ w.1.reverse.covHalf he2 hs2 hwb⟩

/-- ⭐ **Arm 17 DECLINES** when the forward half does not end in a gate — for
    every `rec`.  So `w.1.covHalf.EndsInGate` is *necessary*.  (The backward-half
    mirror is symmetric.) -/
theorem composeForgetGateInv_eq_none_of_not_endsInGate_covHalf
    {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .invariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hne : ¬ w.1.covHalf.EndsInGate) :
    composeForgetGateInv hD hwa hwb c w rec = none := by
  simp only [composeForgetGateInv,
    ArmMatrix.forgetGateBack_eq_none_of_not_endsInGate hD _ w.1.covHalf hne hwa]

/-! ## §5 — BLOCK 3 (`V ∧ GateBlock ∧ ¬IsSingle`), OLD predicate: the arm-15
    sub-block, and why the OLD block is not served in full by any gate arm.

⚠ **This section concerns the OLD `GateBlock` (`AnyGate` on `w.1`).  §7 supersedes
it against laneGB's repaired `GateBlockR`, where the invariant `ceChain2` IS in
block 3 and is SERVED by arm 19 unconditionally.**

⛔ **Under the OLD `GateBlock`**, `GateBlock` (= `w.1.AnyGate`) forces the chain
covariant (§2) — so the invariant `ceChain2` is NOT in block 3 as OLD-defined
(§GB.1; it lands in block 4), and the arm-19 route does not apply *there*.

`AnyGate` is gate-ANYWHERE, but arm 15 requires the gate at the END
(`ArmMatrix.forgetGateBackOr_eq_none_of_not_endsInGate`).  A covariant chain with
a gate at its head/middle but not its last element is in block 3 yet declined by
arm 15, and no other arm is guaranteed.  Hence the honest results are:

* the arm-15 SUB-block, served with an added hypothesis (ADMIT-AND-SERVE); and
* the structural gap `AnyGate ⊬ EndsInGate`, exhibited as a theorem. -/

/-- ⭐ **BLOCK 3, arm-15 sub-block — SERVED with an added hypothesis.**  A block-3
    state whose normalised chain additionally ENDS in a gate and is `Shaped` is
    covered by arm 15, for every `rec`.  ⚠ `EndsInGate ∧ Shaped` is a genuine
    *added* hypothesis (kept usable per the disposition rule), not implied by
    `GateBlock`. -/
theorem block3_served_of_endsInGate_shaped (s : AdmittedState D Δ)
    (hg : s.GateBlock) (_hns : ¬ s.IsSingle)
    (he : ∀ h : s.p = .covariant, (h ▸ s.w.1).EndsInGate)
    (hs : ∀ h : s.p = .covariant, ArmMatrix.Shaped (h ▸ s.w.1)) : s.Covered := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  simp only [AdmittedState.GateBlock] at hg
  cases p with
  | covariant =>
      have harm : (composeForgetGate hD hwa c w recur).isSome = true :=
        composeForgetGate_isSome_of_endsInGate_of_shaped hD hwa c w recur (he rfl) (hs rfl)
      iterate 14 (apply Or.inr)
      exact Or.inl harm
  | contravariant => exact absurd hg (GenChain.not_anyGate_of_contravariant _)
  | invariant => exact absurd hg (GenChain.not_anyGate_of_invariant _)

/-- ⛔ **THE STRUCTURAL GAP, as a theorem.**  `AnyGate` (the block predicate) does
    NOT imply `EndsInGate` (arm 15's necessary condition): a chain whose head is a
    gate and whose tail is gate-free has `AnyGate` but not `EndsInGate`.  ⇒ arm 15
    cannot serve block 3 in full, and this is why block 3 is OPEN. -/
theorem anyGate_not_imp_endsInGate
    {a m b : Value} (g : Gen D Δ Γ .covariant a m) (t : GenChain D Δ Γ .covariant m b)
    (hgate : g.asForgetGate?.isSome = true) (htail : ¬ (GenChain.cons g t).EndsInGate) :
    (GenChain.cons g t).AnyGate ∧ ¬ (GenChain.cons g t).EndsInGate :=
  ⟨GenChain.anyGate_cons_of_head g t hgate, htail⟩

/-! ## §7 — BLOCK 3 RE-BASED ONTO laneGB's REPAIRED PREDICATE `GateBlockR`

`GateBlockRepair` (landed) re-bases the gate block on the covariant halves:
`GateBlockCov` reads `AnyGate` on `w.1` (covariant), on `w.1.reverse` (contra),
and on `w.1.covHalf ∨ w.1.reverse.covHalf` (invariant).  So block 3
(`V ∧ GateBlockR ∧ ¬IsSingle`) now contains the invariant `ceChain2` — the arm-19
witness — which the old covariant-only predicate misclassified into block 4. -/

open InvGatedServe BotReach

/-- ⭐ **BLOCK 3 (repaired) — the per-polarity serving dispatch.**  A block-3 state
    is covered given, at its polarity, the arm that reads that polarity:

    * covariant — arm 15 fires from `EndsInGate ∧ Shaped` on `w.1`;
    * contravariant — arm 16 (`composeForgetGateContra`) fires;
    * invariant — arm 17 (`composeForgetGateInv`) OR arm 19 (`composeLoanCancel`)
      fires.

    ⚠ These are genuine *added* hypotheses, not free (see
    `ceChain2_block3_member_all_gate_arms_decline`): `GateBlockR` reads `AnyGate`
    (gate anywhere), the arms read the gate at a fixed END. -/
theorem block3R_served (s : AdmittedState D Δ) (_hns : ¬ s.IsSingle)
    (hcov : ∀ h : s.p = .covariant,
        (h ▸ s.w.1).EndsInGate ∧ ArmMatrix.Shaped (h ▸ s.w.1))
    (hcontra : ∀ _h : s.p = .contravariant,
        (composeForgetGateContra s.hD s.hwb s.c s.w s.recur).isSome = true)
    (hinv : ∀ _h : s.p = .invariant,
        (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true) :
    s.Covered := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  cases p with
  | covariant =>
      obtain ⟨he, hsh⟩ := hcov rfl
      have harm := composeForgetGate_isSome_of_endsInGate_of_shaped hD hwa c w recur he hsh
      iterate 14 (apply Or.inr)
      exact Or.inl harm
  | contravariant =>
      have harm := hcontra rfl
      iterate 15 (apply Or.inr)
      exact Or.inl harm
  | invariant =>
      rcases hinv rfl with h17 | h19
      · iterate 16 (apply Or.inr)
        exact Or.inl h17
      · iterate 18 (apply Or.inr)
        exact h19

/-- ⭐⭐ **THE DECISIVE COSTLY WITNESS (answers §2).**  `ceChain2` is an
    **in-domain** block-3 member — invariant, `GateBlockCov`, not a single, and a
    genuine admitted-quality chain (`Reachable`/`Fresh`/`Normalised` all proved in
    `InvGatedServe`) — on which **all three gate arms DECLINE**.  ⇒ the gate-arm
    hypotheses of `block3R_served` are **costly, not free** (`EndsInGate ∧ Shaped`
    and arm 17's both-ends condition are narrowings, not free hypotheses).
    ⭐ But this witness is nonetheless **SERVED — by arm 19, unconditionally** (see
    `ceChain2_block3_dispatch`); the contraction row it needs has already landed. -/
theorem ceChain2_block3_member_all_gate_arms_decline (Z : Value) (hD : E.WellFormed)
    (hwa hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (rec : ComposeRec E Δ ((ceChain2 (Δ := Δ) (Γ := Γ) Z).comp₁,
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).decl, (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass)) :
    (ceChain2 (Δ := Δ) (Γ := Γ) Z).GateBlockCov
    ∧ (¬ ∃ g, (ceChain2 (Δ := Δ) (Γ := Γ) Z) = GenChain.single g)
    ∧ composeForgetGate hD hwa (ceChain2 (Δ := Δ) (Γ := Γ) Z) (ceW2 Z) rec = none
    ∧ composeForgetGateContra hD hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) (ceW2 Z) rec = none
    ∧ composeForgetGateInv hD hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) (ceW2 Z) rec = none := by
  refine ⟨ceChain2_gateBlockCov Z, ceChain2_not_single Z, ?_, ?_, ?_⟩
  · simp only [composeForgetGate]
  · simp only [composeForgetGateContra]
  · exact ce2_composeForgetGateInv_none Z hD hwa hwb (ceW2 Z) (ceW2_val Z) rec

/-- ⭐⭐⭐ **THE COMPLETE BLOCK-3 DISPATCH VERDICT FOR THE HARD WITNESS.**
    `ceChain2` — the invariant block-3 member on which all nineteen arms once
    declined — has: all three **gate arms decline** (they read the gate at an END;
    ceChain2's gate is in the forward covariant half only), and **arm 19 FIRES,
    UNCONDITIONALLY** — because the `(comparison, gate)` contraction row has
    already landed into the shipped `SubtypeVT.pairContract?`, so ceChain2's only
    adjacent pair contracts and the scan (`asLoanCancelBlk?`) claims it.

    ⇒ **the invariant/contraction class of block 3 is SERVED with NO pending
    edit** — the round-1 "conditional on `IsLanded`" framing is superseded
    (`IsLanded` routes to the *further* `pairContractG?` widening, which ceChain2
    does not need).  The positive fact is `InvGatedDispatch.ce2_composeLoanCancel_isSome`. -/
theorem ceChain2_block3_dispatch (Z : Value) (hD : E.WellFormed)
    (hwa hwb : Value.WellFormed E Δ (.shrBorrow none Z))
    (hr : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Reachable)
    (hf : (ceChain2 (Δ := Δ) (Γ := Γ) Z).Fresh)
    (rec : ComposeRec E Δ ((ceChain2 (Δ := Δ) (Γ := Γ) Z).comp₁,
      (ceChain2 (Δ := Δ) (Γ := Γ) Z).decl, (ceChain2 (Δ := Δ) (Γ := Γ) Z).mass)) :
    (ceChain2 (Δ := Δ) (Γ := Γ) Z).GateBlockCov
    ∧ (¬ ∃ g, (ceChain2 (Δ := Δ) (Γ := Γ) Z) = GenChain.single g)
    ∧ composeForgetGate hD hwa (ceChain2 (Δ := Δ) (Γ := Γ) Z) (ceW2 Z) rec = none
    ∧ composeForgetGateContra hD hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) (ceW2 Z) rec = none
    ∧ composeForgetGateInv hD hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) (ceW2 Z) rec = none
    ∧ (composeLoanCancel hwa hwb (ceChain2 (Δ := Δ) (Γ := Γ) Z) hr hf (ceW2 Z) rec).isSome = true := by
  refine ⟨ceChain2_gateBlockCov Z, ceChain2_not_single Z, ?_, ?_, ?_, ?_⟩
  · simp only [composeForgetGate]
  · simp only [composeForgetGateContra]
  · exact ce2_composeForgetGateInv_none Z hD hwa hwb (ceW2 Z) (ceW2_val Z) rec
  · exact InvGatedDispatch.ce2_composeLoanCancel_isSome (Γ := Γ) Z hD hwa hwb hr hf rec

/-! ## §8 — `h3` ON THE **OLD** BLOCK, at `V := Block1Empty.blockView`

⭐ Project decision (laneIntegrate `Residual.lean`): the headline
`HevQuantN ∧ h3 ∧ h4 ⟹ Subtype.trans` closes through the **OLD** cover, with
`h3 : ∀ s, blockView s → s.GateBlock → ¬IsSingle → s.Covered`.  The old
`GateBlock` (= `w.1.AnyGate`) is **covariant-only in content** (§2), so `h3` is a
statement purely about **covariant** ≥2 chains with a gate somewhere — the
invariant `ceChain2` class does **not** arise here.

⭐⭐ **The covariant gate block reduces to arm 15 ∨ arm 19.**  Reading the
contraction rows of `SubtypeT.pairContract?` (`Step/Loans.lean:3827`) and the gate
endpoints (`SubtypeT.bot : v₁ = .bot τ_b`; `shrBorrowDeadRight`/`mutBorrowDeadRight`
have borrow right ends), the structure is:
* a gate's right endpoint is a `bot`/borrow value, and **only a gate rule or the
  matching congruence can start there** — so the element *after* a gate is either
  another gate (⇒ `EndsInGate` propagates to the chain's end ⇒ **arm 15**) or a
  matching `shrBorrow`/`mutBorrow` comparison (⇒ the `(gate, comparison)` row 1/2
  of `SubtypeT.pairContract?` fires ⇒ **arm 19**).
⇒ the "interior gate, no contractible pair" class is **empty by endpoint
propagation** (see the report's emptiness argument).  This theorem packages that
reduction: `h3` follows from the covariant gate block being served by arm 15 or
arm 19. -/

/-- ⭐ Inject arm 15 or arm 19 into `Covered` (disjuncts 15 and 19 of 19). -/
theorem covered_of_arm15_or_arm19 (s : AdmittedState D Δ)
    (h : (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
       ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true) :
    s.Covered := by
  rcases h with h15 | h19
  · iterate 14 (apply Or.inr)
    exact Or.inl h15
  · iterate 18 (apply Or.inr)
    exact h19

/-- ⭐⭐ **`h3` ON THE OLD BLOCK, REDUCED TO THE COVARIANT GATE-BLOCK COVERAGE.**
    The exact shape `Residual.trans_of_residual` consumes, obtained from the single
    residual `Hserve` — "every covariant block-3 state is served by arm 15 or arm
    19".  `blockView` and `GateBlock` are threaded so the residual may use them
    (`GateBlock` in particular forces covariant, so `Hserve` never faces an
    invariant/contravariant state). -/
theorem h3_oldBlock_of_covGateServed
    (Hserve : ∀ {D' : DeclCtx} {Δ' : TyVarCtx} (s : AdmittedState D' Δ'),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
        (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true) :
    ∀ {D' : DeclCtx} {Δ' : TyVarCtx} (s : AdmittedState D' Δ'),
      Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle → s.Covered :=
  fun s hv hg hns => covered_of_arm15_or_arm19 s (Hserve s hv hg hns)

/-! ## §9 — `Hserve` FACTORED INTO EXACTLY THE TWO GAPS

`GateBlock` (= `AnyGate`) forces the chain covariant (`covariant_of_gateBlock`), so
every state `Hserve` faces is covariant.  Splitting on `EndsInGate` reduces `Hserve`
— hence `h3` — to precisely two lemmas:

* **`GapArm15`** (gap 2) — arm-15 totality on a covariant gate-ending chain;
* **`GapArm19`** (gap 1) — arm-19 firing on a covariant chain whose gate is
  *interior* (not at the end).

⭐ `Hserve_of_gaps` proves `Hserve ⟸ GapArm15 ∧ GapArm19`, so
`h3 = h3_oldBlock_of_covGateServed (Hserve_of_gaps H15 H19)`.  These two are the
**smallest remaining statements** whose proof closes `h3`. -/

/-- ⭐ `GateBlock` forces the chain covariant. -/
theorem covariant_of_gateBlock (s : AdmittedState D Δ) (hg : s.GateBlock) :
    s.p = .covariant := by
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  simp only [AdmittedState.GateBlock] at hg
  cases p with
  | covariant => rfl
  | contravariant => exact absurd hg (GenChain.not_anyGate_of_contravariant _)
  | invariant => exact absurd hg (GenChain.not_anyGate_of_invariant _)

/-- ⭐⭐ **GAP (2), as a named predicate.**  Arm-15 totality: every covariant
    `blockView` gate state (≥2) whose normalised chain **ends in a gate** is served
    by arm 15.  ⚠ This is exactly "the transport (T2) succeeds on a normalised
    gate-ending chain"; `EndsInGate ∧ Shaped` is a *sufficient* instance
    (`composeForgetGate_isSome_of_endsInGate_of_shaped`), and `Shaped` is **not**
    free (front `mutBorrow`/loan elements have non-forget-immediate left ends —
    `forgetShape?` fires only on `bot`/`lit`/`shrBorrow`). -/
def GapArm15 : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
    ∀ h : s.p = .covariant, (h ▸ s.w.1).EndsInGate →
    (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true

/-- ⭐⭐ **GAP (1), as a named predicate.**  Arm-19 on an interior gate: every
    covariant `blockView` gate state (≥2) whose normalised chain does **not** end
    in a gate is served by arm 19 (its scan finds a contractible pair).  ⚠ The
    base-element case is closed by endpoint propagation; the residue is
    `subst`/`both` symbolic successors of a gate (`declSub` excluded by
    `AllUses NDS`, `flip` by `FlipFree`/`Block1Residue.flip_of_base_not_flipFree`). -/
def GapArm19 : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
    ∀ h : s.p = .covariant, ¬ (h ▸ s.w.1).EndsInGate →
    (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true

/-- ⭐⭐ **`Hserve` FROM THE TWO GAPS.**  A covariant gate state either ends in a
    gate (arm 15, `GapArm15`) or has an interior gate (arm 19, `GapArm19`). -/
theorem Hserve_of_gaps (H15 : GapArm15) (H19 : GapArm19) :
    ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
      (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
      ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true := by
  intro D Δ s hv hg hns
  have hp := covariant_of_gateBlock s hg
  by_cases he : (hp ▸ s.w.1).EndsInGate
  · exact Or.inl (H15 s hv hg hns hp he)
  · exact Or.inr (H19 s hv hg hns hp he)

/-- ⭐⭐⭐ **`h3` ON THE OLD BLOCK, FROM THE TWO GAPS.**  The whole of `h3` now rests
    on `GapArm15` (gap 2) and `GapArm19` (gap 1) — nothing else. -/
theorem h3_oldBlock_of_gaps (H15 : GapArm15) (H19 : GapArm19) :
    ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle → s.Covered :=
  h3_oldBlock_of_covGateServed (fun s hv hg hns => Hserve_of_gaps H15 H19 s hv hg hns)

/-! ## §10 — THE (T2) TRANSPORT, CHARACTERISED AT `composeForgetGate`

⭐ `GapArm15` is exactly "arm-15's (T2) `forgetBack` transport succeeds across the
front of a normalised gate-ending chain".  `ArmMatrix` supplies the socket at the
*reader* level; this lifts the **decline** direction to `composeForgetGate` itself:
arm 15 declines the instant a **front** element cannot carry any forgettability
backwards — whatever gate the tail ends in.

⚠ **This is why `GapArm15` may fail** (verdict OPEN): `forgetBack` is **not** total
(`GateBridge2.forgetBackTotalOn_allBase_false` — refuted at every budget, via
`forgetAdt`'s covariant guard failing on an **invariant** ADT parameter), so a
gate-ending chain whose front carries such an element is declined by arm 15.  ⭐ The
missing piece to a *refutation* is an **in-domain** witness (an `AdmittedState` with
that front, `blockView`, `EndsInGate`, `Reachable`, `Fresh`, `hw`) — which I do not
have, so I do not claim `GapArm15` false. -/

/-- ⭐⭐ **THE (T2) DECLINE, at arm 15.**  If the head element of the normalised
    chain cannot carry any forgettability backwards, `composeForgetGate` (arm 15)
    declines — regardless of the gate at the tail's end.  Lifts
    `ArmMatrix.forgetGateBackOr_cons_eq_none_of_step` through
    `composeForgetGate`'s covariant reader. -/
theorem composeForgetGate_eq_none_of_front_step
    {a m b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g : Gen D Δ Γ .covariant a m) (t : GenChain D Δ Γ .covariant m b)
    (w : Normalised (GenChain.cons g t))
    (rec : ComposeRec D Δ ((GenChain.cons g t).comp₁, (GenChain.cons g t).decl,
      (GenChain.cons g t).mass))
    (hw1 : w.1 = GenChain.cons g t)
    (hstep : ∀ hf : ForgettableT D Δ Γ false m,
        Gen.forgetStepOr? ⟨((GenChain.cons g t).comp₁, (GenChain.cons g t).decl,
          (GenChain.cons g t).mass), rec⟩ g hf = none) :
    composeForgetGate hD hwa (GenChain.cons g t) w rec = none := by
  have hnone : GenChain.forgetGateBackOr? hD
      ⟨((GenChain.cons g t).comp₁, (GenChain.cons g t).decl, (GenChain.cons g t).mass), rec⟩
      w.1 hwa = none := by
    rw [hw1]
    exact ArmMatrix.forgetGateBackOr_cons_eq_none_of_step hD _ g t hstep hwa
  simp only [composeForgetGate, hnone]

/-! ## §11 — `GapArm15Transportable`: the CROSSABLE-FRONT sub-block, SERVED

⭐ The honest sub-block of `GapArm15`: arm 15 fires on a covariant `EndsInGate`
chain **whose front elements each carry any forgettability backwards**.  This is an
ADD (a hypothesis the transportable states satisfy), ⛔ **not** a narrowing of the
admitted set.  `composeForgetGate_eq_none_of_front_step` (§10) is its exact converse. -/

/-- **A crossable front**: every non-last element carries any (`ins = false`)
    forgettability backwards through `Gen.forgetStepOr?`.  The last element is
    unconstrained (it is the gate). -/
def CrossableFront (gc : FrozenGC D Δ) :
    {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | _, _, .single _ => True
  | _, _, .cons g t =>
      (∀ hf : ForgettableT D Δ Γ false _, (Gen.forgetStepOr? gc g hf).isSome = true)
      ∧ CrossableFront gc t

/-- ⭐ **`Shaped ⇒ CrossableFront`** — the crossable-front condition is genuinely
    *wider* than `Shaped`: a forget-immediate left endpoint crosses any
    forgettability (`ArmMatrix.forgetStep_isSome_of_shape`), so every `Shaped`
    chain is crossable.  ⇒ the sub-block strictly contains the `Shaped` one. -/
theorem crossableFront_of_shaped (gc : FrozenGC D Δ) :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b), ArmMatrix.Shaped c →
      CrossableFront gc c := by
  intro a b c
  induction c with
  | single g => intro _; exact True.intro
  | cons g t ih =>
      intro hs
      obtain ⟨hsh, hst⟩ := hs
      refine ⟨fun hf => ?_, ih hst⟩
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsh
      exact ArmMatrix.forgetStep_isSome_of_shape gc g hf r hr

/-- ⭐⭐ **The `walk` fires on an `EndsInGate`, crossable-front chain** — for every
    `gc`.  The transport succeeds at every step because the crossable-front
    hypothesis supplies exactly the `forgetStepOr?` success the walk consumes. -/
theorem forgetGateBackWalk?_isSome_of_endsInGate_of_crossable (hD : D.WellFormed)
    (gc : FrozenGC D Δ) :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b), c.EndsInGate →
      CrossableFront gc c → ∀ hwa : a.WellFormed D Δ,
        (GenChain.forgetGateBackWalk? hD gc c hwa).isSome = true := by
  intro a b c
  induction c with
  | single g =>
      intro he _ hwa
      simp only [GenChain.EndsInGate] at he
      simpa only [GenChain.forgetGateBackWalk?] using he
  | cons g t ih =>
      intro he hcr hwa
      simp only [GenChain.EndsInGate] at he
      obtain ⟨hcross, hct⟩ := hcr
      simp only [GenChain.forgetGateBackWalk?]
      have hwt := (Subtype.wellFormed_compat hD g.denote.out_cov.toProp).1.mp hwa
      have hIH := ih he hct hwt
      cases hw : GenChain.forgetGateBackWalk? hD gc t hwt with
      | none => rw [hw] at hIH; exact absurd hIH (by simp)
      | some v =>
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hcross v.2)
          simp only [hr, Option.isSome_some]

/-- ⭐ …and hence the dispatched reader, and arm 15 itself. -/
theorem composeForgetGate_isSome_of_endsInGate_of_crossable
    {a b : Value} (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant a b) (w : Normalised c)
    (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (he : w.1.EndsInGate)
    (hcr : CrossableFront ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1) :
    (composeForgetGate hD hwa c w rec).isSome = true := by
  refine (composeForgetGate_covariant_isSome_iff hD hwa c w rec).mpr ?_
  have hw := forgetGateBackWalk?_isSome_of_endsInGate_of_crossable hD
    ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 he hcr hwa
  -- `forgetGateBackOr?` ≥ the walk
  simp only [GenChain.forgetGateBackOr?]
  cases hb : GenChain.forgetGateBack? hD ⟨(c.comp₁, c.decl, c.mass), rec⟩ w.1 hwa with
  | some v => simp
  | none => simpa using hw

/-- ⭐⭐ **`GapArm15Transportable`, as a named `Prop`.**  Arm 15 fires on every
    covariant `blockView` gate state (≥2) that ends in a gate **and has a crossable
    front**.  ⚠ The crossable-front hypothesis is an *added* one, satisfied by the
    transportable states (`crossableFront_of_shaped` shows it is at least as wide as
    `Shaped`); it is **not** a narrowing of the admitted set. -/
def GapArm15Transportable : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
    (∀ h : s.p = .covariant, (h ▸ s.w.1).EndsInGate) →
    (∀ h : s.p = .covariant,
      CrossableFront ⟨(s.c.comp₁, s.c.decl, s.c.mass), s.recur⟩ (h ▸ s.w.1)) →
    (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true

/-- ⭐⭐ **`GapHeadStructural`, as a named `Prop`** (reassigned to `laneBlock1`).  A
    covariant `blockView` gate state (≥2) whose front is **not** crossable is served
    by *some* arm — its head is structural (ADT/box/tuple/loan/borrow), served by the
    matching structural arm, whatever gate sits in the tail.  ⛔ Not built here. -/
def GapHeadStructural : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
    ∀ h : s.p = .covariant,
    ¬ CrossableFront ⟨(s.c.comp₁, s.c.decl, s.c.mass), s.recur⟩ (h ▸ s.w.1) →
    s.Covered

/-! ## §12 — `GapArm15Transportable` is **PROVED**, and the CORRECTED `Hserve`

⭐ Because the crossable-front hypothesis is exactly what arm 15's transport needs
(`composeForgetGate_isSome_of_endsInGate_of_crossable`), `GapArm15Transportable` is
not merely a residual — it is a **theorem**.  ⇒ the honest residual shrinks to a
single `GapRest` (the states arm 15 does **not** serve), and the corrected `Hserve`
replaces round-4's too-strong `arm 15 ∨ arm 19`. -/

/-- ⭐⭐ **`GapArm15Transportable` — PROVED.**  Every covariant gate state (≥2) that
    ends in a gate and has a crossable front is served by arm 15. -/
theorem gapArm15Transportable : GapArm15Transportable := by
  intro D Δ s hv hg hns he hcr
  obtain ⟨Γ, p, a, b, hD, hwa, hwb, c, hr, hf, w, hw, recur⟩ := s
  simp only [AdmittedState.GateBlock] at hg
  cases p with
  | covariant =>
      exact composeForgetGate_isSome_of_endsInGate_of_crossable hD hwa c w recur
        (he rfl) (hcr rfl)
  | contravariant => exact absurd hg (GenChain.not_anyGate_of_contravariant _)
  | invariant => exact absurd hg (GenChain.not_anyGate_of_invariant _)

/-- ⭐⭐ **The corrected residual.**  A covariant `blockView` gate state (≥2) that
    arm 15 does **not** serve — i.e. it does not both end in a gate and have a
    crossable front — is nonetheless covered.  ⛔ This is the honest replacement for
    round-4's `Hserve`; it decomposes into `GapArm19` (`¬EndsInGate`, contraction)
    and `GapHeadStructural` (`¬CrossableFront`, structural head), both sibling-owned. -/
def GapRest : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
    ∀ h : s.p = .covariant,
    ¬ ((h ▸ s.w.1).EndsInGate ∧
        CrossableFront ⟨(s.c.comp₁, s.c.decl, s.c.mass), s.recur⟩ (h ▸ s.w.1)) →
    s.Covered

/-- ⭐⭐⭐ **`h3` ON THE OLD BLOCK, FROM THE CORRECTED RESIDUAL.**  The transportable
    states are served by arm 15 (proved); everything else is `GapRest`.  ⇒ `h3`
    rests on `GapRest` alone — a strictly weaker obligation than round-4's
    `GapArm15 ∧ GapArm19`, and one that is honest (no unprovable premise). -/
theorem h3_oldBlock_of_rest (Hrest : GapRest) :
    ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
      Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle → s.Covered := by
  intro D Δ s hv hg hns
  have hp := covariant_of_gateBlock s hg
  by_cases hc : (hp ▸ s.w.1).EndsInGate ∧
      CrossableFront ⟨(s.c.comp₁, s.c.decl, s.c.mass), s.recur⟩ (hp ▸ s.w.1)
  · refine covered_of_arm15_or_arm19 s (Or.inl (gapArm15Transportable s hv hg hns
      (fun h => ?_) (fun h => ?_)))
    · rw [Subsingleton.elim h hp]; exact hc.1
    · rw [Subsingleton.elim h hp]; exact hc.2
  · exact Hrest s hv hg hns hp hc

/-! ## §13 — THE ARM-19 DECLINE SOCKET, and the `[gate, subst]` verdict

⭐ Parallel to §10's arm-15 socket: this pins exactly where **arm 19** gives up on a
length-2 chain — its scan tests only the single pair (`asLoanCancelBlk?`'s
`.cons g (.single h)` clause; no recursion, RULE 39), so it declines the moment that
pair neither steps nor contracts **and the right element is not `base`**.

⚠ **This is the crux for `GapArm19`.**  A `[gate, subst@mutBorrow]` adjacency is
exactly `rightNotBase` (the `subst` is symbolic), the shared middle is a `.mutBorrow`
(so `hm` holds), and `pairStep?`/`pairContract?` decline — ⇒ **arm 19 cannot serve it**.
⭐ **But `subst@mutBorrow` is `¬blockView`** (read only by the *widened*
`HasElemViewQWide`, not the shipped `HasElemViewQ` — `Block1Residue`, `Block1Reach`), so
that adjacency lands in **block 1, not block 3** — outside `GapArm19`'s domain.  ⇒ `h3`
is **decoupled** from block 1's 20th arm at the current pinned `blockView` (see report). -/

/-- ⭐⭐ **The arm-19 decline socket** (polarity-general — serves `GapArm19` at
    covariant and `hinv`'s `GapInvCons` at invariant).  `composeLoanCancel` declines
    on a length-2 normalised chain whose single pair neither steps nor contracts and
    whose right element is not `base`.  Lifts
    `ScanDecline.asLoanCancelBlk?_cons_single_eq_none_rightNotBase` through
    `composeLoanCancel`'s reader. -/
theorem composeLoanCancel_eq_none_of_cons_single_rightNotBase {p : Variance}
    {a m b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hw1 : w.1 = GenChain.cons g (GenChain.single h))
    (hstep : g.pairStep? h = none) (hpc : g.pairContract? h = none)
    (hm : ∀ (α : Option Lifetime) (τ : Value), m ≠ .shrBorrow α τ)
    (hmR : h.asMutBorrowBlkFF? = none)
    (hnb : ∀ k : SubtypeVT D Δ Γ p m b, h ≠ Gen.base k) :
    composeLoanCancel hwa hwb c hr hf w rec = none := by
  have hv : GenChain.asLoanCancelBlk? w.1 = none := by
    rw [hw1]
    exact ScanDecline.asLoanCancelBlk?_cons_single_eq_none_rightNotBase
      g h hstep hpc hm hmR hnb
  simp only [composeLoanCancel]
  split
  case h_1 => rfl
  case h_2 hsome => rw [hv] at hsome; exact absurd hsome (by simp)

/-! ## §14 — THE ARM-19 **SERVE** SOCKET (positive; polarity-general)

⭐ The positive counterpart to §13: `composeLoanCancel` (arm 19) **fires** on a
length-2 chain whose single pair contracts.  Polarity-general — it serves the
contraction sub-case of **`GapArm19`** (covariant, e.g. a `[comparison, gate]`
adjacency) and of **`HinvReduce.GapInvCons`** (invariant, e.g. `ceChain2`).  ⭐ This
is the tool `laneIntegrate` needs for `GapInvCons`'s contraction case. -/

/-- ⭐⭐ **The arm-19 serve socket** (polarity-general).  If the head pair of a
    length-2 normalised chain contracts (`pairContractBlk?` fires), arm 19 serves
    the state.  Lifts `Hole11Fuse.asLoanCancelBlk?_isSome_of_pairContractBlk?_single`
    through `InvContractServe.composeLoanCancel_isSome_of_asLoanCancelBlk`. -/
theorem composeLoanCancel_isSome_of_cons_single_pairContractBlk {p : Variance}
    {a m b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hw1 : w.1 = GenChain.cons g (GenChain.single h))
    (hpc : (g.pairContractBlk? h).isSome = true) :
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true := by
  refine InvContractServe.composeLoanCancel_isSome_of_asLoanCancelBlk
    hwa hwb c hr hf w rec ?_
  rw [hw1]
  exact Hole11Fuse.asLoanCancelBlk?_isSome_of_pairContractBlk?_single g h hpc

/-! ## §15 — THE VIEWABLE-`subst` RESIDUE IS CLOSED: the shared-borrow branch SERVED

⭐⭐ The last residue of `GapArm19`/`GapInvCons` was `[gate, viewable-subst]`.  By
endpoint propagation a `Gen.subst`'s endpoints are both `σ.substDecl T_d …`
(`SubtypeTGen.lean:137`), whose outer shape is σ's (`Value.substDecl` preserves it,
`Proofs/SubstDecl.lean:916/921`).  A gate's right endpoint is `bot`/`shrBorrow`/`mutBorrow`
(`SubtypeT.bot : v₁ = .bot τ_b`, etc.), so a gate-adjacent `subst` has σ ∈
{`bot`,`shrBorrow`,`mutBorrow`}; `bot`/`var`/`lit` are normalised away (`handOut?`,
`Block1Reach`), `mutBorrow` is `¬blockView` (block 1's, round 7), and **`shrBorrow` is
SERVED** — `asShrBorrowF?` fires on a `subst` (`GatedContraContract:132`), so
`contractShrBlk?` contracts the `[gate, subst@shrBorrow]` pair.  This lemma is that
branch, at arm 19. -/

/-- ⭐⭐ **The shared-borrow gate/block pair is served by arm 19.**  A covariant
    `shrBorrowDeadRight` gate followed by any element whose `asShrBorrowF?` fires
    (a `subst@shrBorrow` in particular) — `composeLoanCancel` claims it.  Closes the
    `σ = shrBorrow` branch of the viewable-`subst` residue. -/
theorem composeLoanCancel_isSome_of_shrGate_shrBlock
    {w τ_p : Value} {α : Option Lifetime} {b : Value}
    (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ .covariant w b) (hr : c.Reachable) (hf : c.Fresh)
    (wn : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    (hd : LftDead Γ α) (hfw : ForgettableT D Δ Γ false w)
    (hcc : Compat D w (.shrBorrow α τ_p))
    (head : Gen D Δ Γ .covariant (.shrBorrow α τ_p) b) (hD : D.WellFormed)
    (hwa : (w : Value).WellFormed D Δ) (hpos : 0 < head.declSize)
    (hbb : head.asShrBorrowF?.isSome = true)
    (hw1 : wn.1 = GenChain.cons
      (Gen.base (SubtypeVT.covariant
        (SubtypeT.shrBorrowDeadRight (v₀ := w) (v₁ := .shrBorrow α τ_p) rfl hd hfw hcc)))
      (GenChain.single head)) :
    (composeLoanCancel hwa hwb c hr hf wn rec).isSome = true := by
  refine composeLoanCancel_isSome_of_cons_single_pairContractBlk hwa hwb c hr hf wn rec
    _ head hw1 ?_
  simp only [Gen.pairContractBlk?]
  cases hpc : (Gen.base (SubtypeVT.covariant
      (SubtypeT.shrBorrowDeadRight (v₀ := w) (v₁ := .shrBorrow α τ_p) rfl hd hfw hcc))).pairContract? head with
  | some r => simp
  | none =>
      rw [dif_pos ⟨hD, hwa⟩]
      have hcs := Hole11Fuse.contractShrBlk?_isSome_gate (m := .shrBorrow α τ_p)
        rfl hd hfw hcc head hD hwa hpos hbb
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hcs
      simp only [hv, Option.orElse_some, Option.map_some, Option.isSome_some]

end GateBlockServe
end BorrowCheck.BC

/-! ## §6 — AXIOM AUDIT (scoped by FILE PATH).

Control (instrument defect 7): a LONG positive control that exercises the
wrapping defect. -/

#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited

#print axioms BorrowCheck.BC.GateBlockServe.composeForgetGate_covariant_isSome_iff
#print axioms BorrowCheck.BC.GateBlockServe.composeForgetGate_isSome_of_endsInGate_of_shaped
#print axioms BorrowCheck.BC.GateBlockServe.composeForgetGate_eq_none_of_not_endsInGate
#print axioms BorrowCheck.BC.GenChain.not_anyGate_of_contravariant
#print axioms BorrowCheck.BC.GateBlockServe.block2_served
#print axioms BorrowCheck.BC.GateBlockServe.composeForgetGateInv_invariant_isSome_iff
#print axioms BorrowCheck.BC.GateBlockServe.composeForgetGateInv_isSome_of_both
#print axioms BorrowCheck.BC.GateBlockServe.composeForgetGateInv_eq_none_of_not_endsInGate_covHalf
#print axioms BorrowCheck.BC.GateBlockServe.block3_served_of_endsInGate_shaped
#print axioms BorrowCheck.BC.GateBlockServe.anyGate_not_imp_endsInGate
#print axioms BorrowCheck.BC.GateBlockServe.block3R_served
#print axioms BorrowCheck.BC.GateBlockServe.ceChain2_block3_member_all_gate_arms_decline
#print axioms BorrowCheck.BC.GateBlockServe.ceChain2_block3_dispatch
#print axioms BorrowCheck.BC.GateBlockServe.covered_of_arm15_or_arm19
#print axioms BorrowCheck.BC.GateBlockServe.h3_oldBlock_of_covGateServed
#print axioms BorrowCheck.BC.GateBlockServe.covariant_of_gateBlock
#print axioms BorrowCheck.BC.GateBlockServe.GapArm15
#print axioms BorrowCheck.BC.GateBlockServe.GapArm19
#print axioms BorrowCheck.BC.GateBlockServe.Hserve_of_gaps
#print axioms BorrowCheck.BC.GateBlockServe.h3_oldBlock_of_gaps
#print axioms BorrowCheck.BC.GateBlockServe.composeForgetGate_eq_none_of_front_step
#print axioms BorrowCheck.BC.GateBlockServe.CrossableFront
#print axioms BorrowCheck.BC.GateBlockServe.crossableFront_of_shaped
#print axioms BorrowCheck.BC.GateBlockServe.forgetGateBackWalk?_isSome_of_endsInGate_of_crossable
#print axioms BorrowCheck.BC.GateBlockServe.composeForgetGate_isSome_of_endsInGate_of_crossable
#print axioms BorrowCheck.BC.GateBlockServe.GapArm15Transportable
#print axioms BorrowCheck.BC.GateBlockServe.GapHeadStructural
#print axioms BorrowCheck.BC.GateBlockServe.gapArm15Transportable
#print axioms BorrowCheck.BC.GateBlockServe.GapRest
#print axioms BorrowCheck.BC.GateBlockServe.h3_oldBlock_of_rest
#print axioms BorrowCheck.BC.GateBlockServe.composeLoanCancel_eq_none_of_cons_single_rightNotBase
#print axioms BorrowCheck.BC.GateBlockServe.composeLoanCancel_isSome_of_cons_single_pairContractBlk
#print axioms BorrowCheck.BC.GateBlockServe.composeLoanCancel_isSome_of_shrGate_shrBlock
