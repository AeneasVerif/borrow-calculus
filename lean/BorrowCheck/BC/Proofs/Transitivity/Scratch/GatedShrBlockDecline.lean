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

  ## ⛔⛔ ERRATA (`laneUses`) — the two bullets above are NOW FALSE

  ⛔ *"It declines only because `GenChain.endReadArm?` is `| .contravariant, _, _ => none`"*
  and *"It, too, is covariant-only"* were **true when written and are false now.**  The
  laneLoan **§L1** landing replaced both outright declines with real arms:

  ```lean
  | .contravariant, g, blk => GenChain.endReadArmCon? g blk   -- Step/Loans.lean:2734
  | .invariant,     g, blk => GenChain.endReadArmInv? g blk   -- :2735
  ```

  (and the same for `GenChain.shrEndReadArm?` at `:2981-2982`).  ⭐ **This module's own results
  are unaffected** — they never cited the polarity restriction, and `lake build Scratch` is green
  — but the *stated reason* above no longer holds, and a lane that reuses it will be wrong.
  ⭐ The correct current reason for a `.cons g (.single blk)` decline is
  `GenChain.endReadArm?_eq_none_of_head` / `_of_blk`, which decide **all three** polarities from
  the head view resp. the block view alone.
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

/-! ## ⛔⛔⛔ **OBITUARY (laneShr, at the landing of the contravariant row).**

The five declarations that stood here —

* `pairContractBlk_none_of_block`
* `viewFires_false_on_shrBlockGate`
* `gateResidual_false_of_inhabited`
* `gateResidual_false`
* `ceChain_viewFires_false`

— were laneH1's **refutation of `Hgated`**: an inhabited chain `⟨blockW, gateW⟩`
on which *all fifteen* `ViewFires` disjuncts decline.

⭐⭐ **They are now FALSE, and that is the point of the landing.**
`Gen.contractShrBlkContra?` (`Step/BlockCancel.lean`) fires on exactly that pair,
so `Gen.pairContractBlk?` claims it, `GenChain.asLoanCancelBlk?` claims the
chain, and **`ViewFires` disjunct 14 holds**.

⛔ **A theorem asserting the tree is incomplete must not survive the repair that
completes it.**  Retired with an obituary, not deleted silently, and **not cited
against the repair** — it was a correct statement about the *previous* tree.

⚠ The witnesses themselves (`Tw`, `σw`, `aw`, `blockW`, `gateW`, `noRefl_W`,
`aw_wellFormed` and the six `rfl` side facts) are **kept**: they are still the
inhabitation certificate for the residue cell, and
`GatedContraContract.contractShrBlkContra?_isSome_W` now uses them to prove the
row *fires* where they once proved it declined. -/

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

/-! ## §6 — ⭐⭐⭐ THE DECISIVE COROLLARY -/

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

end GatedShrBlockDecline
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.GatedShrBlockDecline.shrBorrow_left
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gate_asMutLoanSameLast?_none
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gate_asShrLoanRightLast?_none
#print axioms BorrowCheck.BC.GatedShrBlockDecline.not_base_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.pairContract_none_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.pairStep_none_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gate_asMutLoanRightFirst?_none
#print axioms BorrowCheck.BC.GatedShrBlockDecline.not_isGated_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.asMutLoanRightFirst?_none_of_block
#print axioms BorrowCheck.BC.GatedShrBlockDecline.lftDead_transfer_contra
#print axioms BorrowCheck.BC.GatedShrBlockDecline.Tw
#print axioms BorrowCheck.BC.GatedShrBlockDecline.σw
#print axioms BorrowCheck.BC.GatedShrBlockDecline.aw
#print axioms BorrowCheck.BC.GatedShrBlockDecline.substDecl_σw
#print axioms BorrowCheck.BC.GatedShrBlockDecline.blockW
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gateW
#print axioms BorrowCheck.BC.GatedShrBlockDecline.blockW_isRefl
#print axioms BorrowCheck.BC.GatedShrBlockDecline.blockW_pushFlip
#print axioms BorrowCheck.BC.GatedShrBlockDecline.blockW_asShrBorrowB
#print axioms BorrowCheck.BC.GatedShrBlockDecline.blockW_asShrBorrow
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gateW_isRefl
#print axioms BorrowCheck.BC.GatedShrBlockDecline.noRefl_W
#print axioms BorrowCheck.BC.GatedShrBlockDecline.gateW_forgetGateFirst
#print axioms BorrowCheck.BC.GatedShrBlockDecline.aw_wellFormed
end Audit
