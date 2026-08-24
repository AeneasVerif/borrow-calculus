import BorrowCheck.BC.Proofs.Transitivity.Scratch.ArmMatrix
import BorrowCheck.BC.Proofs.Transitivity.Scratch.FallThrough
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec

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

/-! ## §5 — BLOCK 3 (`V ∧ GateBlock ∧ ¬IsSingle`): the arm-15 sub-block, and why
    the block is NOT served in full by any current arm.

⛔ **Verdict: OPEN under the current `GateBlock` predicate.**  `GateBlock`
(= `w.1.AnyGate`) forces the chain covariant (§2) — so the invariant `ceChain2`
is NOT in block 3 as currently defined (§GB.1; it lands in block 4), and the
arm-19 route (`InvContractServe.ce2_served_of_landed`) does not apply here.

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
