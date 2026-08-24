import BorrowCheck.BC.Proofs.Transitivity.Scratch.GatedBorrowRow
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GatedWire

/-!
  Scratch.GatedShrBlockDecline — **laneH1's UNREGISTERED WORKING MODULE.**

  ⛔ **Do not register this yet.**  Per the supervisor's *"registration is a
  freeze, not a milestone"*: `GatedEndpoints`, `GatedReduce`, `GatedBorrowRow`
  and `GatedWire` are registered and **frozen**; all further laneH1 work happens
  here until it is stable.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.

  ## Purpose

  §11 of `reports/report-laneH1-hgated.md` retracts an over-claim: I had reported
  "twelve of fifteen `ViewFires` disjuncts **proved** to decline" on the block
  residue when what existed were *element*- and *pair*-level ingredients and a
  prose argument.  This module proves the **chain-level** statement, or names
  precisely what is missing.

  ⚠⚠ **The supervisor's hazard is live in exactly one place here** and is handled
  explicitly: `Gen.pairContract?` opens with
  `@dite _ (D.WellFormed ∧ a.WellFormed D Δ) (Classical.propDecidable _)`, which
  neither reduces nor fires on its own.  ⛔ It is **not** argued through — it is
  split with `dif_pos` against the `hD`/`hwa` actually in scope, and the branch
  behind it is then computed.

  ## ⭐ Two RULE 39 near-misses found while doing this, both recorded

  * `GenChain.asMutLoanSame?`'s `.cons` none-branch is **not** `| none => none`:
    it holds R1's fold `| .single blk => GenChain.endReadArm? g blk`, which fires
    on exactly the shape studied here.  It declines only because
    `GenChain.endReadArm?` is `| .contravariant, _, _ => none`.
  * ⭐ `GenChain.asShrLoanRight?` has the **same** fold —
    `GenChain.shrEndReadArm?` — i.e. **the shared end-read mirror HAS LANDED**
    since the reports this lane was briefed from.  It, too, is covariant-only.
    ⚠ Any lane still treating "the shared end-read arm is missing" as current is
    working from a stale premise; what is missing is a `[block, gate]`
    *contraction*, which is a different arm.
-/

namespace BorrowCheck.BC
namespace GatedShrBlockDecline

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the left-endpoint pin the frozen module does not have -/

/-- `Gen.asShrBorrowB?` pins the **left** endpoint too. -/
theorem shrBorrow_left {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (h : g.asShrBorrowB?.isSome = true) : ∃ α τ_a, a = .shrBorrow α τ_a := by
  rcases Option.isSome_iff_exists.mp h with ⟨w, _⟩
  exact ⟨w.1, w.2.1, w.2.2.2.2.1.down⟩

/-! ## §2 — what the contravariant forget gate declines, at the ELEMENT level -/

/-- The gate is not a mutable-loan introduction. -/
theorem gate_asMutLoanSameLast?_none {p : Variance} {m x : Value}
    (h : Gen D Δ Γ p m x) (hgate : h.asForgetGateFirst?.isSome = true) :
    h.asMutLoanSameLast? = none := by
  obtain ⟨hh, rfl⟩ := GatedBorrowRow.base_of_forgetGateFirst h hgate
  cases hh with
  | covariant _ => simp [Gen.asForgetGateFirst?, SubtypeVT.asForgetGateFirst?] at hgate
  | invariant _ _ => simp [Gen.asForgetGateFirst?, SubtypeVT.asForgetGateFirst?] at hgate
  | contravariant h₀ =>
      cases h₀ <;>
        first
          | rfl
          | simp [Gen.asForgetGateFirst?, SubtypeVT.asForgetGateFirst?] at hgate

/-- The gate is not a shared-loan introduction. -/
theorem gate_asShrLoanRightLast?_none {p : Variance} {m x : Value}
    (h : Gen D Δ Γ p m x) (hgate : h.asForgetGateFirst?.isSome = true) :
    h.asShrLoanRightLast? = none := by
  obtain ⟨hh, rfl⟩ := GatedBorrowRow.base_of_forgetGateFirst h hgate
  cases hh with
  | covariant _ => simp [Gen.asForgetGateFirst?, SubtypeVT.asForgetGateFirst?] at hgate
  | invariant _ _ => simp [Gen.asForgetGateFirst?, SubtypeVT.asForgetGateFirst?] at hgate
  | contravariant h₀ =>
      cases h₀ <;>
        first
          | rfl
          | simp [Gen.asForgetGateFirst?, SubtypeVT.asForgetGateFirst?] at hgate

/-! ## §3 — the pair level: ⭐ THE `dite` IS SPLIT, NOT ARGUED THROUGH -/

/-- A shared-borrow **block** is not a `Gen.base`: on a `base`,
    `Gen.asShrBorrowB?` and `Gen.asShrBorrow?` are the *same function*
    (`asShrBorrowB? → asShrBorrowF? → asShrBorrowBlk? → descShrBorrow?`, which is
    `asShrBorrow?`'s `base` arm verbatim), so `hgb` and `hg0` cannot both hold. -/
theorem not_base_of_block {p : Variance} {a m : Value}
    (hg : SubtypeVT D Δ Γ p a m)
    (hgb : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) hg).asShrBorrowB?.isSome = true)
    (hg0 : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) hg).asShrBorrow? = none) : False := by
  rw [show (Gen.base (D := D) (Δ := Δ) (Γ := Γ) hg).asShrBorrowB?
        = (Gen.base (D := D) (Δ := Δ) (Γ := Γ) hg).asShrBorrow? from rfl, hg0] at hgb
  exact absurd hgb (by simp)

/-- ⭐⭐ **`Gen.pairContract?` declines on a block — with the classical `dite`
    SPLIT EXPLICITLY.**

    ⚠⚠ `Gen.pairContract?` opens with
    `@dite _ (D.WellFormed ∧ a.WellFormed D Δ) (Classical.propDecidable _)`.
    That term neither reduces nor fires on its own, so *"it declines because `g`
    is not a `base`"* is a statement about **reducibility**, not semantics — the
    exact hazard that made arm 19 resist `rfl` for another lane.  Here the
    positive branch is selected with `dif_pos` against the `hD`/`hwa` that are
    genuinely in scope, and the constructor match **behind** it is what yields
    `none`. -/
theorem pairContract_none_of_block {p : Variance} {a m x : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m x)
    (hgb : g.asShrBorrowB?.isSome = true) (hg0 : g.asShrBorrow? = none) :
    g.pairContract? h = none := by
  unfold Gen.pairContract?
  rw [dif_pos ⟨hD, hwa⟩]
  cases g with
  | base hg => exact absurd (not_base_of_block hg hgb hg0) not_false
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

/-- ⭐ **`Gen.pairStep?` declines on a block.**  `Gen.pairStep?` is
    `cancel?` then `pairRewriteStep?`, and both are `base` × `base`. -/
theorem pairStep_none_of_block {p : Variance} {a m x : Value}
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m x)
    (hgb : g.asShrBorrowB?.isSome = true) (hg0 : g.asShrBorrow? = none) :
    g.pairStep? h = none := by
  cases g with
  | base hg => exact absurd (not_base_of_block hg hgb hg0) not_false
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

/-- ⭐ **…and therefore `Gen.pairContractBlk?` does too**, on the minimal shape:
    its only addition over `Gen.pairContract?` is `Gen.contractShrBlk?`, which
    `GatedBorrowRow.contractShrBlk_none_of_gate_right` kills whenever the RIGHT
    element is the gate. -/
theorem pairContractBlk_none_of_block {a m x : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g : Gen D Δ Γ .contravariant a m) (h : Gen D Δ Γ .contravariant m x)
    (hgb : g.asShrBorrowB?.isSome = true) (hg0 : g.asShrBorrow? = none)
    (hgate : h.asForgetGateFirst?.isSome = true) :
    g.pairContractBlk? h = none :=
  GatedBorrowRow.pairContractBlk_eq_pairContract_of_gate_right hD hwa g h hgate
    (pairContract_none_of_block hD hwa g h hgb hg0)

/-! ## §4 — the remaining element-level gate declines -/

theorem gate_asMutLoanRightFirst?_none {p : Variance} {m x : Value}
    (h : Gen D Δ Γ p m x) (hgate : h.asForgetGateFirst?.isSome = true) :
    h.asMutLoanRightFirst? = none := by
  obtain ⟨hh, rfl⟩ := GatedBorrowRow.base_of_forgetGateFirst h hgate
  cases hh with
  | covariant _ => simp [Gen.asForgetGateFirst?, SubtypeVT.asForgetGateFirst?] at hgate
  | invariant _ _ => simp [Gen.asForgetGateFirst?, SubtypeVT.asForgetGateFirst?] at hgate
  | contravariant h₀ =>
      cases h₀ <;>
        first
          | rfl
          | simp [Gen.asForgetGateFirst?, SubtypeVT.asForgetGateFirst?] at hgate

/-- ⭐ **A block is never gated** — all four of `Gen.IsGated`'s views answer
    `none` on every non-`base` constructor. -/
theorem not_isGated_of_block {p : Variance} {a m : Value} (g : Gen D Δ Γ p a m)
    (hgb : g.asShrBorrowB?.isSome = true) (hg0 : g.asShrBorrow? = none) :
    ¬ Gen.IsGated g := by
  cases g with
  | base hg => exact absurd (not_base_of_block hg hgb hg0) not_false
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rintro (hx | hx | hx | hx) <;> exact absurd hx (by simp [Gen.asMutLoanRightLast?,
        Gen.asForgetGate?, Gen.asForgetGateFirst?, Gen.asMutLoanRightFirst?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      rintro (hx | hx | hx | hx) <;> exact absurd hx (by simp [Gen.asMutLoanRightLast?,
        Gen.asForgetGate?, Gen.asForgetGateFirst?, Gen.asMutLoanRightFirst?])
  | flip _ =>
      rintro (hx | hx | hx | hx) <;> exact absurd hx (by simp [Gen.asMutLoanRightLast?,
        Gen.asForgetGate?, Gen.asForgetGateFirst?, Gen.asMutLoanRightFirst?])
  | both _ _ =>
      rintro (hx | hx | hx | hx) <;> exact absurd hx (by simp [Gen.asMutLoanRightLast?,
        Gen.asForgetGate?, Gen.asForgetGateFirst?, Gen.asMutLoanRightFirst?])

theorem asMutLoanRightFirst?_none_of_block {p : Variance} {a m : Value}
    (g : Gen D Δ Γ p a m) (hgb : g.asShrBorrowB?.isSome = true)
    (hg0 : g.asShrBorrow? = none) : g.asMutLoanRightFirst? = none := by
  cases g with
  | base hg => exact absurd (not_base_of_block hg hgb hg0) not_false
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | flip _ => rfl
  | both _ _ => rfl

/-! ## §5 — ⭐⭐⭐ THE CHAIN-LEVEL DECLINE -/

/-- ⭐⭐⭐ **ALL FIFTEEN `ViewFires` DISJUNCTS DECLINE on the minimal block
    residue** — a shared-borrow **block** immediately in front of a contravariant
    forget gate.

    ⚠ This is the theorem §10.4 of the lane report *claimed* and §11 retracted.
    It is now proved at the **chain** level, not argued from element-level
    ingredients.

    Combined with `GatedWire.gateResidual_iff_shrBlockRow`, the consequence is
    exact: **`Assembly.GateResidual` at contravariant is TRUE iff this shape is
    uninhabited.** -/
theorem viewFires_false_on_shrBlockGate (hD : D.WellFormed) (ctor : Nat)
    {a m x : Value} (g : Gen D Δ Γ .contravariant a m)
    (h : Gen D Δ Γ .contravariant m x)
    (hnr : (GenChain.cons g (GenChain.single h)).NoRefl)
    (hwa : a.WellFormed D Δ)
    (hgb : g.asShrBorrowB?.isSome = true) (hg0 : g.asShrBorrow? = none)
    (hgate : h.asForgetGateFirst?.isSome = true) :
    ¬ (GenChain.cons g (GenChain.single h)).ViewFires hnr hD ctor := by
  obtain ⟨αa, τa, ha⟩ := shrBorrow_left g hgb
  have hgSB := GatedBorrowRow.gate_asShrBorrowB?_none h hgate
  have hgMLS := gate_asMutLoanSameLast?_none h hgate
  have hgSLR := gate_asShrLoanRightLast?_none h hgate
  have hgMLRF := gate_asMutLoanRightFirst?_none h hgate
  have hgMLRL : h.asMutLoanRightLast? = none :=
    GatedReduce.mutLoanRightLast_none_of_ne_covariant h (by simp)
  have hgMLRLg : g.asMutLoanRightLast? = none :=
    GatedReduce.mutLoanRightLast_none_of_ne_covariant g (by simp)
  have hps := pairStep_none_of_block g h hgb hg0
  have hpc := pairContractBlk_none_of_block hD hwa g h hgb hg0 hgate
  have hgf := asMutLoanRightFirst?_none_of_block g hgb hg0
  unfold GenChain.ViewFires
  rintro (h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15)
  -- 1-2, 5-7, 11-12: killed by the LEFT endpoint `a = .shrBorrow …`
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h1
    exact Value.noConfusion (ha.symm.trans w.2.2.1.down)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h2
    exact Value.noConfusion (ha.symm.trans w.2.2.1.down)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h3
    rcases w.ha with hx | ⟨n, υs, hx⟩ <;> exact Value.noConfusion (ha.symm.trans hx)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h4
    rcases w.ha with ⟨hx, _⟩ | ⟨υs, hx, _⟩ <;>
      exact Value.noConfusion (ha.symm.trans hx)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h5
    exact Value.noConfusion (ha.symm.trans w.2.2.2.2.1.down)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h6
    exact Value.noConfusion (ha.symm.trans w.2.2.2.2.1.down)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h7
    exact Value.noConfusion (ha.symm.trans w.2.2.2.2.2.2.1.down)
  -- 8: the strict uniform walk, killed at the gate
  · simp only [GenChain.asShrBorrow?, hgSB] at h8
    exact absurd h8 (by simp)
  -- 9: R1's fold `endReadArm?` is covariant-only
  · simp only [GenChain.asMutLoanSame?, hgMLS, GenChain.endReadArm?] at h9
    exact absurd h9 (by simp)
  -- 10: the SHARED fold `shrEndReadArm?` is covariant-only too
  · simp only [GenChain.asShrLoanRight?, hgSLR, GenChain.shrEndReadArm?] at h10
    exact absurd h10 (by simp)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h11
    exact Value.noConfusion (ha.symm.trans w.2.2.2.1.down)
  · obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp h12
    exact Value.noConfusion (ha.symm.trans w.2.2.2.1.down)
  -- 13: both `asMutLoanRightLast?` reads are covariant-only
  · simp only [GenChain.asMutLoanRight?, hgMLRL, hgMLRLg] at h13
    exact absurd h13 (by simp)
  -- 14: ⭐ the `dite` was split in `pairContract_none_of_block`
  · simp only [GenChain.asLoanCancelBlk?, hps, hpc] at h14
    exact absurd h14 (by simp)
  -- 15: a block is not gated, and the scan cannot cross it
  · rcases h15 with hig | hscan
    · exact not_isGated_of_block g hgb hg0 hig
    · simp only [GenChain.asMutLoanRightFirstScan?, hgf, hgMLRF] at hscan
      exact absurd hscan (by simp)

/-! ## §6 — ⭐⭐⭐ THE DECISIVE COROLLARY -/

/-- ⭐⭐⭐ **ONE INHABITANT OF THE SHAPE REFUTES `Hgated`.**

    This is the whole of laneH1's remaining question, reduced to a single
    existence statement.  It is a *conditional* refutation stated as a theorem:
    the conditional part is discharged the moment anyone exhibits the four
    ingredients, and ⚠ **no `Reachable`, `Fresh` or `Normalised` obligation is
    among them** — `Assembly.GateResidual` carries none, because `viewFiresAQ`
    carries none.

    ⚠ RULE 59 is satisfied *by construction* here: the hypotheses of this theorem
    are **literally** the hypotheses of `Assembly.GateResidual` instantiated at
    the shape, so a witness cannot be out of domain. -/
theorem gateResidual_false_of_inhabited (hD : D.WellFormed) (ctor : Nat)
    {a m x : Value} (g : Gen D Δ Γ .contravariant a m)
    (h : Gen D Δ Γ .contravariant m x)
    (hnr : (GenChain.cons g (GenChain.single h)).NoRefl)
    (hwa : a.WellFormed D Δ) (hff : g.pushFlip? = none)
    (hgb : g.asShrBorrowB?.isSome = true) (hg0 : g.asShrBorrow? = none)
    (hgate : h.asForgetGateFirst?.isSome = true) :
    ¬ Assembly.GateResidual D Δ Γ .contravariant hD ctor := by
  intro HG
  exact viewFires_false_on_shrBlockGate hD ctor g h hnr hwa hgb hg0 hgate
    (GatedWire.shrBlockRow_of_gateResidual hD ctor HG g (GenChain.single h) hnr
      hwa hff hgb hg0 hgate)

/-! ## §7 — ⭐ THE SIDE CONDITION FOR THE `[block, gate]` CONTRACTION, SETTLED

`reports/report-laneH1-hgated.md` §13.3 flagged one step of the proposed
`[block, gate]` shared contraction as *"not a mechanical mirror — check this
first"*: whether `LftDead` propagates the **other way** along the lifetime order
at `contravariant`.  ⭐ **It does, and the contravariant case is EASIER than the
covariant one.**  Read at source:

* `LftComp` is *definitionally* `LftGe` at covariant and **`LftLe` at
  contravariant** (`BC/Subtyping.lean`, `def LftComp`);
* `LftDead.leDead : LftDead Γ α → LftLe Γ β α → LftDead Γ β`
  (`BC/Lifetime.lean`) wants an **`LftLe`**.

So the covariant arm (`BlockCtorScope.contractShrGateBlk`) must route through
`LftGe`, while the contravariant orientation supplies `LftLe` **on the nose**.
⇒ ⚠ **§13.3's warning is withdrawn: this is not an obstruction, and `laneH4`
should not budget for it.** -/

/-- ⭐ **The `[block, gate]` contraction's lifetime side condition, discharged.**
    At `contravariant` the block's own `LftComp` is exactly the `LftLe` that
    `LftDead.leDead` consumes, so the gate's deadness transfers from the block's
    RIGHT endpoint to its LEFT one — which is the direction the mirror needs. -/
theorem lftDead_transfer_contra {Γ : LftCtx} {α β : Option Lifetime}
    (hd : LftDead Γ β) (hlc : LftComp Γ .contravariant α β) : LftDead Γ α :=
  LftDead.leDead hd hlc

/-! ## §8 — ⭐⭐⭐ THE INHABITATION WITNESS

⭐ **The construction is far cheaper than §14.3 budgeted, for a reason worth
recording: `Gen.subst` takes `T_d : TypeDecl` as a PARAMETER and never requires
`T_d ∈ D`.**  So no `DeclCtx` has to be built at all — the witness works over an
**arbitrary** well-formed `D`, an arbitrary `Δ`, and an arbitrary `Γ`.

⭐ And the lifetime obligation is free: `TypeDecl.lftArg αs α` is
`(αs[i]?).getD none`, so with `αs = []` the substituted lifetime is **`none`**,
and `LftDead Γ none` is `LftDead.empty` in **every** context. -/

/-- A one-lifetime, zero-type-variable declaration.  ⚠ Not required to be in `D`. -/
def Tw : TypeDecl where
  lifetimes := [⟨⟨"w"⟩, .contravariant⟩]
  typeVars := []
  constructors := []
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

/-- The block's **declared** type: a shared borrow at the bound lifetime. -/
def σw : Value := .shrBorrow (some ⟨"w"⟩) (.lit .i32)

/-- …and its instantiation at the empty argument lists. -/
def aw : Value := .shrBorrow none (.lit .i32)

theorem substDecl_σw : σw.substDecl Tw [] [] = aw := by
  simp [σw, aw, Value.substDecl, TypeDecl.lftArg, Tw]

/-- ⭐ **The shared-borrow BLOCK**, at `contravariant`, over an arbitrary
    well-formed `D`. -/
noncomputable def blockW (hD : D.WellFormed) :
    Gen D Δ Γ .contravariant (σw.substDecl Tw [] []) (σw.substDecl Tw [] []) :=
  Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := .contravariant) Tw σw [] [] [] []
    (WfVariance.shrBorrow (i := 0) (by simp [Tw]) rfl rfl rfl (WfVariance.lit rfl))
    (by simp [σw, Value.WellFormed]) (by simp [σw, Value.ArityOk])
    (by intro l hl
        have hl0 : l = 0 := by simp only [Tw, List.length_cons, List.length_nil] at hl; omega
        subst hl0
        exact LftLe.refl rfl)
    (by intro j hj; simp [Tw] at hj)
    ⟨hD, rfl, rfl, by simp, by simp, rfl⟩
    (by intro i hi; simp [Tw] at hi)

/-- ⭐ **The contravariant `Subtype-SharedBorrow-Dead-Right` GATE** sitting behind
    it.  `LftDead` is `LftDead.empty` because the substituted lifetime is `none`;
    forgettability of a shared borrow is outright. -/
noncomputable def gateW :
    Gen D Δ Γ .contravariant (σw.substDecl Tw [] []) (σw.substDecl Tw [] []) :=
  Gen.base (.contravariant
    (SubtypeT.shrBorrowDeadRight (v₀ := σw.substDecl Tw [] [])
      (v₁ := σw.substDecl Tw [] []) (α := none) (τ := .lit .i32)
      substDecl_σw LftDead.empty (ForgettableT.shrBorrow substDecl_σw)
      (by rw [substDecl_σw]; exact Compat.refl' aw)))

/-! ## §9 — the six side facts, and the verdict -/

theorem blockW_isRefl (hD : D.WellFormed) :
    (blockW (D := D) (Δ := Δ) (Γ := Γ) hD).isRefl? = none := rfl

theorem blockW_pushFlip (hD : D.WellFormed) :
    (blockW (D := D) (Δ := Δ) (Γ := Γ) hD).pushFlip? = none := rfl

theorem blockW_asShrBorrowB (hD : D.WellFormed) :
    (blockW (D := D) (Δ := Δ) (Γ := Γ) hD).asShrBorrowB?.isSome = true := rfl

theorem blockW_asShrBorrow (hD : D.WellFormed) :
    (blockW (D := D) (Δ := Δ) (Γ := Γ) hD).asShrBorrow? = none := rfl

theorem gateW_isRefl : (gateW (D := D) (Δ := Δ) (Γ := Γ)).isRefl? = none := rfl

theorem noRefl_W (hD : D.WellFormed) :
    (GenChain.cons (blockW (D := D) (Δ := Δ) (Γ := Γ) hD)
      (GenChain.single gateW)).NoRefl :=
  And.intro (blockW_isRefl hD) gateW_isRefl

theorem gateW_forgetGateFirst :
    (gateW (D := D) (Δ := Δ) (Γ := Γ)).asForgetGateFirst?.isSome = true := rfl

theorem aw_wellFormed : (σw.substDecl Tw [] []).WellFormed D Δ := by
  rw [substDecl_σw]; simp [aw, Value.WellFormed]

/-- ⛔⛔⛔ **`Hgated` IS FALSE.**

    `Assembly.GateResidual` at `contravariant` is refuted, for **every**
    well-formed `D`, **every** `Δ` and **every** `Γ`.

    ⚠ **RULE 59 is satisfied by construction, not by inspection**: the
    hypotheses of `gateResidual_false_of_inhabited` are *literally*
    `Assembly.GateResidual`'s, instantiated at this pair, so the witness cannot
    be out of domain.  For the record, each is discharged here and none is
    assumed:
    * `NoRefl` — `blockW_isRefl` ✣ `gateW_isRefl`, both `rfl`;
    * `a.WellFormed D Δ` — `aw_wellFormed`;
    * `FlipFree` — `blockW_pushFlip`, `rfl`;
    * `Gen.IsCmp` — via `blockW_asShrBorrowB`, `rfl`;
    * the block-ness discriminator — `blockW_asShrBorrow`, `rfl`;
    * the gate — `gateW_forgetGateFirst`, `rfl`.

    ⚠ **And `Reachable` / `Fresh` / `Normalised` are NOT hypotheses of
    `GateResidual`** (§10.1), so their absence here is not a gap in the witness —
    it is a fact about the statement `globalCoverageA` binds. -/
theorem gateResidual_false (hD : D.WellFormed) (ctor : Nat) :
    ¬ Assembly.GateResidual D Δ Γ .contravariant hD ctor :=
  gateResidual_false_of_inhabited hD ctor (blockW hD) gateW
    (noRefl_W hD) aw_wellFormed (blockW_pushFlip hD)
    (blockW_asShrBorrowB hD) (blockW_asShrBorrow hD) gateW_forgetGateFirst

/-- ⛔ …and therefore the shape really is a **dispatch gap**: on this chain every
    one of `ViewFires`' fifteen disjuncts declines. -/
theorem ceChain_viewFires_false (hD : D.WellFormed) (ctor : Nat) :
    ¬ (GenChain.cons (blockW (D := D) (Δ := Δ) (Γ := Γ) hD)
        (GenChain.single gateW)).ViewFires (noRefl_W hD) hD ctor :=
  viewFires_false_on_shrBlockGate hD ctor (blockW hD) gateW
    (noRefl_W hD) aw_wellFormed
    (blockW_asShrBorrowB hD) (blockW_asShrBorrow hD) gateW_forgetGateFirst

end GatedShrBlockDecline
end BorrowCheck.BC

section Audit
-- ⭐ EXHAUSTIVE: one `#print axioms` per theorem.
#print axioms BorrowCheck.BC.GatedShrBlockDecline.shrBorrow_left
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gate_asMutLoanSameLast?_none
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gate_asShrLoanRightLast?_none
#print axioms BorrowCheck.BC.GatedShrBlockDecline.not_base_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.pairContract_none_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.pairStep_none_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.pairContractBlk_none_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gate_asMutLoanRightFirst?_none
#print axioms BorrowCheck.BC.GatedShrBlockDecline.not_isGated_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.asMutLoanRightFirst?_none_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.viewFires_false_on_shrBlockGate
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gateResidual_false_of_inhabited
#print axioms BorrowCheck.BC.GatedShrBlockDecline.lftDead_transfer_contra
#print axioms BorrowCheck.BC.GatedShrBlockDecline.substDecl_σw
#print axioms BorrowCheck.BC.GatedShrBlockDecline.blockW_isRefl
#print axioms BorrowCheck.BC.GatedShrBlockDecline.blockW_pushFlip
#print axioms BorrowCheck.BC.GatedShrBlockDecline.blockW_asShrBorrowB
#print axioms BorrowCheck.BC.GatedShrBlockDecline.blockW_asShrBorrow
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gateW_isRefl
#print axioms BorrowCheck.BC.GatedShrBlockDecline.noRefl_W
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gateW_forgetGateFirst
#print axioms BorrowCheck.BC.GatedShrBlockDecline.aw_wellFormed
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gateResidual_false
#print axioms BorrowCheck.BC.GatedShrBlockDecline.ceChain_viewFires_false
end Audit
