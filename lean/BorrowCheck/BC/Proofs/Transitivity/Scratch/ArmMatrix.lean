/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ArmMatrix — machine-checked
  *decline* demonstrations for lane `lanematrix3`'s coverage matrix
  (`reports/report-lanematrix-arm-coverage.md`).

  Nothing here is used by the construction.  Every theorem is a **claim about a
  guard**, proved on the actual guard by `rfl` wherever the guard permits, so
  that no statement in the report rests on a docstring or on a reading.

  ⚠ These are ELEMENT-level declines.  An element read by no element view is a
  *necessary* condition for a decline-set witness, not a sufficient one: the
  chain-level views also have to decline, and the witness has to satisfy
  `Reachable` and `Fresh`.  See §5 of the report.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace ArmMatrix

/-! ## §A  The gated rules ARE read — the covariant column

Reproved here rather than cited, so the report's §1 stands on `rfl`. -/

theorem asForgetGate_bot_isSome {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ_b : Value} (hf : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ) :
    (Gen.asForgetGate? (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (.bot (v₀ := τ) (v₁ := .bot τ_b) rfl rfl hf hc)))).isSome
      = true := rfl

theorem asForgetGate_mutBorrowDeadRight_isSome {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a : Value} {α : Option Lifetime} {τ_p τ_c : Value}
    (hd : LftDead Γ α) (hf : ForgettableT D Δ Γ false a)
    (hpc : Compat D τ_p τ_c) (hc : Compat D a (.mutBorrow α τ_p τ_c)) :
    (Gen.asForgetGate? (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (.mutBorrowDeadRight (v₀ := a) (v₁ := .mutBorrow α τ_p τ_c)
        rfl hd hf hpc hc)))).isSome = true := rfl

theorem asForgetGate_shrBorrowDeadRight_isSome {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a : Value} {α : Option Lifetime} {τ : Value}
    (hd : LftDead Γ α) (hf : ForgettableT D Δ Γ false a)
    (hc : Compat D a (.shrBorrow α τ)) :
    (Gen.asForgetGate? (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
      (.covariant (.shrBorrowDeadRight (v₀ := a) (v₁ := .shrBorrow α τ)
        rfl hd hf hc)))).isSome = true := rfl

/-! ## §B  …and the contravariant column, by the mirror view -/

theorem asForgetGateFirst_bot_isSome {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ_b : Value} (hf : ForgettableT D Δ Γ false τ) (hc : Compat D τ_b τ) :
    (Gen.asForgetGateFirst? (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
      (p := .contravariant)
      (.contravariant (.bot (v₀ := τ) (v₁ := .bot τ_b) rfl rfl hf hc)))).isSome
      = true := rfl

theorem asForgetGateFirst_mutBorrowDeadRight_isSome {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {b : Value} {α : Option Lifetime}
    {τ_p τ_c : Value} (hd : LftDead Γ α) (hf : ForgettableT D Δ Γ false b)
    (hpc : Compat D τ_p τ_c) (hc : Compat D b (.mutBorrow α τ_p τ_c)) :
    (Gen.asForgetGateFirst? (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
      (p := .contravariant)
      (.contravariant (.mutBorrowDeadRight (v₀ := b)
        (v₁ := .mutBorrow α τ_p τ_c) rfl hd hf hpc hc)))).isSome = true := rfl

theorem asForgetGateFirst_shrBorrowDeadRight_isSome {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {b : Value} {α : Option Lifetime} {τ : Value}
    (hd : LftDead Γ α) (hf : ForgettableT D Δ Γ false b)
    (hc : Compat D b (.shrBorrow α τ)) :
    (Gen.asForgetGateFirst? (Gen.base (D := D) (Δ := Δ) (Γ := Γ)
      (p := .contravariant)
      (.contravariant (.shrBorrowDeadRight (v₀ := b) (v₁ := .shrBorrow α τ)
        rfl hd hf hc)))).isSome = true := rfl

/-! ## §C  ⭐ THE INVARIANT MISMATCH — an element read by NO element view

`Gen.base (.invariant h₀ h₁)` with

* `h₀ = Subtype-MutableLoan`      : `&mutloan^α τ ≤ &mutloan^β τ'`
* `h₁ = Subtype-MutableLoan-Same` : `&mutloan^β τ' ≤ &mutloan^α τ`

Both halves are legitimate derivations of the calculus, and the element is a
perfectly ordinary `invariant` element.  Every `invariant` view in the
development demands a *matched pair* — `descMutLoan?` wants `mutLoan` on both
sides — so this element is read by none of them. -/

section InvMismatch

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable {α β : Option Lifetime} {τ τ' : Value}
variable (hle : LftLe Γ α β) (c₀ : SubtypeT D Δ Γ τ τ')
variable (c₁ : SubtypeT D Δ Γ (.mutLoan β τ') τ)

/-- The element under test. -/
noncomputable def gMismatch : Gen D Δ Γ .invariant (.mutLoan α τ) (.mutLoan β τ') :=
  Gen.base (.invariant
    (.mutLoan (v₀ := .mutLoan α τ) (v₁ := .mutLoan β τ') rfl rfl hle c₀)
    (.mutLoanSame (v₀ := .mutLoan β τ') (v₁ := .mutLoan α τ) rfl rfl c₁))

theorem gMismatch_isRefl : (gMismatch hle c₀ c₁).isRefl? = none := rfl

theorem gMismatch_asMutLoan : (gMismatch hle c₀ c₁).asMutLoan? = none := rfl

theorem gMismatch_asShrLoan : (gMismatch hle c₀ c₁).asShrLoan? = none := rfl

theorem gMismatch_asMutBorrow : (gMismatch hle c₀ c₁).asMutBorrow? = none := rfl

theorem gMismatch_asShrBorrow : (gMismatch hle c₀ c₁).asShrBorrow? = none := rfl

theorem gMismatch_asMutLoanSameLast :
    (gMismatch hle c₀ c₁).asMutLoanSameLast? = none := rfl

theorem gMismatch_asShrLoanRightLast :
    (gMismatch hle c₀ c₁).asShrLoanRightLast? = none := rfl

theorem gMismatch_asMutLoanDeadLeftFirst :
    (gMismatch hle c₀ c₁).asMutLoanDeadLeftFirst? = none := rfl

theorem gMismatch_asShrLoanDeadLeftFirst :
    (gMismatch hle c₀ c₁).asShrLoanDeadLeftFirst? = none := rfl

theorem gMismatch_asMutLoanRightLast :
    (gMismatch hle c₀ c₁).asMutLoanRightLast? = none := rfl

theorem gMismatch_asMutLoanRightFirst :
    (gMismatch hle c₀ c₁).asMutLoanRightFirst? = none := rfl

theorem gMismatch_asForgetGate :
    (gMismatch hle c₀ c₁).asForgetGate? = none := rfl

theorem gMismatch_asForgetGateFirst :
    (gMismatch hle c₀ c₁).asForgetGateFirst? = none := rfl

theorem gMismatch_asBox :
    (gMismatch hle c₀ c₁).asBox? (gMismatch_isRefl hle c₀ c₁) = none := rfl

theorem gMismatch_asTuple :
    (gMismatch hle c₀ c₁).asTuple? (gMismatch_isRefl hle c₀ c₁) = none := rfl

theorem gMismatch_asAdtHeader :
    (gMismatch hle c₀ c₁).asAdtHeader? = none := rfl

theorem gMismatch_asAdtField (hD : D.WellFormed) (k : Nat) :
    Gen.asAdtField? hD k (gMismatch hle c₀ c₁) = none := rfl

/-! ### §C.2  The `B`-variants and the block variants decline too

These are the views the *chain*-level `.cons` branches call on the head element
(RULE 39: the `F`/`B`/`Le` variants are separate functions with separate
none-branches, so each is checked on its own). -/

theorem gMismatch_asMutLoanB : (gMismatch hle c₀ c₁).asMutLoanB? = none := rfl

theorem gMismatch_asShrLoanB : (gMismatch hle c₀ c₁).asShrLoanB? = none := rfl

theorem gMismatch_asMutBorrowB :
    (gMismatch hle c₀ c₁).asMutBorrowB? = none := rfl

theorem gMismatch_asShrBorrowB :
    (gMismatch hle c₀ c₁).asShrBorrowB? = none := rfl

theorem gMismatch_asBoxB :
    (gMismatch hle c₀ c₁).asBoxB? (gMismatch_isRefl hle c₀ c₁) = none := rfl

theorem gMismatch_asTupleB :
    (gMismatch hle c₀ c₁).asTupleB? (gMismatch_isRefl hle c₀ c₁) = none := rfl

theorem gMismatch_asMutLoanBlk :
    (gMismatch hle c₀ c₁).asMutLoanBlk? = none := rfl

theorem gMismatch_asShrLoanBlk :
    (gMismatch hle c₀ c₁).asShrLoanBlk? = none := rfl

theorem gMismatch_asShrBorrowBlk :
    (gMismatch hle c₀ c₁).asShrBorrowBlk? = none := rfl

theorem gMismatch_asMutBorrowBlkF :
    (gMismatch hle c₀ c₁).asMutBorrowBlkF? = none := rfl

theorem gMismatch_asUnfoldFields :
    (gMismatch hle c₀ c₁).asUnfoldFields? = none := rfl

theorem gMismatch_asUnfoldFieldsBlk :
    (gMismatch hle c₀ c₁).asUnfoldFieldsBlk? = none := rfl

theorem gMismatch_asAdtStructFields :
    (gMismatch hle c₀ c₁).asAdtStructFields? = none := rfl

/-! ### §C.3  Normalisation cannot touch it either

`handOut?` and `pushFlip?` are the two rewriting steps `normaliseFullFlip`
performs; both decline, so a chain of these elements is already `Normal`,
`NoRefl` and `FlipFree` — i.e. it survives normalisation unchanged and reaches
the dispatch cascade. -/

theorem gMismatch_handOut : (gMismatch hle c₀ c₁).handOut? = none := rfl

theorem gMismatch_pushFlip : (gMismatch hle c₀ c₁).pushFlip? = none := rfl

end InvMismatch

/-! ## §D  The adjacent-pair views decline on a *pair* of mismatch elements

Arm 19 `composeLoanCancel` reads adjacent pairs, so a two-element chain of
mismatch elements has to be checked against those as well. -/

section InvMismatchPair

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable {α β γ : Option Lifetime} {τ τ' τ'' : Value}
variable (hle : LftLe Γ α β) (c₀ : SubtypeT D Δ Γ τ τ')
variable (c₁ : SubtypeT D Δ Γ (.mutLoan β τ') τ)
variable (hle' : LftLe Γ β γ) (d₀ : SubtypeT D Δ Γ τ' τ'')
variable (d₁ : SubtypeT D Δ Γ (.mutLoan γ τ'') τ')

theorem pair_cancel :
    (gMismatch hle c₀ c₁).cancel? (gMismatch hle' d₀ d₁) = none := rfl

theorem pair_asShrBorrowF :
    (gMismatch hle' d₀ d₁).asShrBorrowF? = none := rfl

theorem pair_pairContract :
    (gMismatch hle c₀ c₁).pairContract? (gMismatch hle' d₀ d₁) = none := by
  unfold Gen.pairContract?
  split <;> rfl

theorem pair_pairContractBlk :
    (gMismatch hle c₀ c₁).pairContractBlk? (gMismatch hle' d₀ d₁) = none :=
  -- ⭐ laneShr: `gMismatch` is a `Gen.base`, so the contravariant row's
  -- `0 < declSize` guard is false and the base-keyed variant applies unchanged.
  Gen.pairContractBlk?_eq_none_of_noShrBorrow_base _ _
    (pair_pairContract hle c₀ c₁ hle' d₀ d₁)
    (pair_asShrBorrowF hle' d₀ d₁) rfl

theorem pair_pairStep :
    (gMismatch hle c₀ c₁).pairStep? (gMismatch hle' d₀ d₁) = none := rfl

end InvMismatchPair


/-! ## §E  ⭐ THE CHAIN-LEVEL DECLINE

A two-element chain of §C's mismatch element.  Every chain-level view that
`composeFuel`'s nineteen arms consult is shown `= none`, by `rfl`.

⚠ What this does and does not establish.  It establishes that **if** such a
chain reaches the dispatch cascade, **every** arm declines and control reaches
`composeFuel`'s trailing `| none => sorry` (RULE 83: the `sorry` is named by its
position in `composeFuel`, not by a line number — this said `:2101`, which now
points at the `composeMutLoanRightInv` arm, thirteen lines above it).  It does
**not** establish that such a
chain is `Reachable` and `Fresh` (RULE 59) — that is the inhabitation question
the sister lanes own.  The chain is however shown to be `NoRefl`, and its
elements decline `handOut?` and `pushFlip?` (§C.3), so normalisation leaves it
alone. -/

section InvMismatchChain

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable {α β γ : Option Lifetime} {τ τ' τ'' : Value}
variable (hle : LftLe Γ α β) (c₀ : SubtypeT D Δ Γ τ τ')
variable (c₁ : SubtypeT D Δ Γ (.mutLoan β τ') τ)
variable (hle' : LftLe Γ β γ) (d₀ : SubtypeT D Δ Γ τ' τ'')
variable (d₁ : SubtypeT D Δ Γ (.mutLoan γ τ'') τ')

/-- The chain under test: `&mutloan^α τ → &mutloan^β τ' → &mutloan^γ τ''` at
    `invariant`, both elements being §C's mismatch element. -/
noncomputable def cMismatch :
    GenChain D Δ Γ .invariant (.mutLoan α τ) (.mutLoan γ τ'') :=
  .cons (gMismatch hle c₀ c₁) (.single (gMismatch hle' d₀ d₁))

theorem cMismatch_noRefl : (cMismatch hle c₀ c₁ hle' d₀ d₁).NoRefl :=
  ⟨gMismatch_isRefl hle c₀ c₁, gMismatch_isRefl hle' d₀ d₁⟩

/-- arm 1 `composeBox` -/
theorem cMismatch_asBox :
    GenChain.asBox? (cMismatch hle c₀ c₁ hle' d₀ d₁)
      (cMismatch_noRefl hle c₀ c₁ hle' d₀ d₁) = none := rfl

/-- arm 2 `composeTuple` -/
theorem cMismatch_asTuple :
    GenChain.asTuple? (cMismatch hle c₀ c₁ hle' d₀ d₁)
      (cMismatch_noRefl hle c₀ c₁ hle' d₀ d₁) = none := rfl

/-- arm 3 `composeAdt` (through `composeHeader`) -/
theorem cMismatch_asAdtHeader :
    GenChain.asAdtHeader? (cMismatch hle c₀ c₁ hle' d₀ d₁) = none := rfl

/-- arm 4 `composeField` -/
theorem cMismatch_asAdtField (hD : D.WellFormed) (k : Nat) :
    GenChain.asAdtField? hD k (cMismatch hle c₀ c₁ hle' d₀ d₁) = none := rfl

/-- arm 5 `composeMutLoan` -/
theorem cMismatch_asMutLoan :
    (cMismatch hle c₀ c₁ hle' d₀ d₁).asMutLoan? = none := rfl

/-- arm 6 `composeShrLoan` -/
theorem cMismatch_asShrLoan :
    (cMismatch hle c₀ c₁ hle' d₀ d₁).asShrLoan? = none := rfl

/-- arm 7 `composeMutBorrow` -/
theorem cMismatch_asMutBorrow :
    (cMismatch hle c₀ c₁ hle' d₀ d₁).asMutBorrow? = none := rfl

/-- arm 8 `composeShrBorrow` -/
theorem cMismatch_asShrBorrow :
    (cMismatch hle c₀ c₁ hle' d₀ d₁).asShrBorrow? = none := rfl

/-- arm 9 `composeMutLoanSame`.

    ⭐⭐ **De-anonymised by `laneUses` (channel-4 hardening).**  This was `:= rfl`.  `cMismatch`
    is `.cons g (.single blk)`, the one shape whose `asMutLoanSame?` runs through
    `GenChain.endReadArm?` — and the laneLoan §L1 landing gave that arm real `contravariant` /
    `invariant` cases.  ⛔ So from §L1 onwards this `= none` **also** depends on the *front*
    element declining `asMutLoanSameLast?`, a dependence the bare `rfl` recorded nowhere and
    which `lean_references` could not see because no lemma was named.
    ⭐ The two facts it needs were already proved by name **six lines above**
    (`gMismatch_asMutLoanSameLast`); citing them costs nothing and makes the site
    grep-visible to the next landing. -/
theorem cMismatch_asMutLoanSame :
    (cMismatch hle c₀ c₁ hle' d₀ d₁).asMutLoanSame? = none :=
  GenChain.asMutLoanSame?_cons_single_eq_none _ _
    (gMismatch_asMutLoanSameLast hle' d₀ d₁)
    (GenChain.endReadArm?_eq_none_of_head _ _ (gMismatch_asMutLoanSameLast hle c₀ c₁))

/-- arm 10 `composeShrLoanRight`.  ⭐ De-anonymised by `laneUses` for the same reason as arm 9;
    see that docstring. -/
theorem cMismatch_asShrLoanRight :
    (cMismatch hle c₀ c₁ hle' d₀ d₁).asShrLoanRight? = none :=
  GenChain.asShrLoanRight?_cons_single_eq_none _ _
    (gMismatch_asShrLoanRightLast hle' d₀ d₁)
    (GenChain.shrEndReadArm?_eq_none_of_head _ _ (gMismatch_asShrLoanRightLast hle c₀ c₁))

/-- arm 11 `composeMutLoanDeadLeft` -/
theorem cMismatch_asMutLoanDeadLeft :
    (cMismatch hle c₀ c₁ hle' d₀ d₁).asMutLoanDeadLeft? = none := rfl

/-- arm 12 `composeShrLoanDeadLeft` -/
theorem cMismatch_asShrLoanDeadLeft :
    (cMismatch hle c₀ c₁ hle' d₀ d₁).asShrLoanDeadLeft? = none := rfl

/-- arm 13 `composeMutLoanRight`'s own view (the arm is `covariant`-only) -/
theorem cMismatch_asMutLoanRight :
    (cMismatch hle c₀ c₁ hle' d₀ d₁).asMutLoanRight? = none := rfl

/-- arm 14 `composeMutLoanRightContra`'s own view (the arm is
    `contravariant`-only) -/
theorem cMismatch_asMutLoanRightFirstScan :
    (cMismatch hle c₀ c₁ hle' d₀ d₁).asMutLoanRightFirstScan? = none := rfl

/-- arms 17/18 — the `invariant` gate readings, on **both** covariant halves.

    ⚠ RULE 65: which arm reads which is not a one-to-one correspondence.
    **Arm 17** (`composeForgetGateInv`) reads `forgetGateBack?` on `w.1.covHalf`
    **and** on `w.1.reverse.covHalf`, so it needs *both* theorems below.
    **Arm 18** (`composeMutLoanRightInv`) opens with `forgetGateBack?` on
    `w.1.reverse.covHalf` and short-circuits there, so the **second** theorem
    alone decides it; its two later reads (`mutLoanRightForgetOr?` and
    `asMutLoanRight?` on `InvSplit.GenChain.covHalfS w.1`) are never reached on
    this chain and are deliberately not stated. -/
theorem cMismatch_forgetGateBack_covHalf (hD : D.WellFormed) (gc : FrozenGC D Δ)
    (hw : (Value.mutLoan α τ).WellFormed D Δ) :
    GenChain.forgetGateBack? hD gc
      (cMismatch hle c₀ c₁ hle' d₀ d₁).covHalf hw = none := rfl

theorem cMismatch_forgetGateBack_reverse_covHalf (hD : D.WellFormed)
    (gc : FrozenGC D Δ) (hw : (Value.mutLoan γ τ'').WellFormed D Δ) :
    GenChain.forgetGateBack? hD gc
      (cMismatch hle c₀ c₁ hle' d₀ d₁).reverse.covHalf hw = none := rfl

/-- arm 19 `composeLoanCancel` -/
theorem cMismatch_asLoanCancelBlk :
    (cMismatch hle c₀ c₁ hle' d₀ d₁).asLoanCancelBlk? = none := by
  have h1 := pair_pairStep hle c₀ c₁ hle' d₀ d₁
  have h2 := pair_pairContractBlk hle c₀ c₁ hle' d₀ d₁
  simp only [cMismatch, GenChain.asLoanCancelBlk?, h1, h2]

end InvMismatchChain


/-! ## §F  ⛔ NOT VACUOUS — the mismatch element is inhabited

RULE 59: a decline theorem quantified over hypotheses proves nothing if the
hypotheses are uninhabitable.  Here they are inhabited **unconditionally**, for
any `D`, `Δ`, `Γ` and any value `σ`, because `LftDead Γ none` is
`LftDead.empty` and `LftLe Γ none none` is `LftLe.refl rfl`.

The concrete chain is

    &mutloan^⊥ &mutloan^⊥ &mutloan^⊥ σ  →  &mutloan^⊥ &mutloan^⊥ σ
                                        →  &mutloan^⊥ σ

at `invariant`, each element being `inv(Subtype-MutableLoan,
Subtype-MutableLoan-Same)`. -/

section Inhabited

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (σ : Value)

/-- The forward half of element 2: `&mutloan^⊥ σ ≤ σ`, by
    `Subtype-MutableLoan-Dead-Left`. -/
def wDead : SubtypeT D Δ Γ (.mutLoan none σ) σ :=
  .mutLoanDeadLeft rfl rfl .empty (.refl rfl)

/-- Element 2 of the witness chain. -/
noncomputable def gW2 :
    Gen D Δ Γ .invariant (.mutLoan none (.mutLoan none σ)) (.mutLoan none σ) :=
  gMismatch (α := none) (β := none) (τ := .mutLoan none σ) (τ' := σ)
    (.refl rfl) (wDead σ) (.refl rfl)

/-- Element 1 of the witness chain. -/
noncomputable def gW1 :
    Gen D Δ Γ .invariant (.mutLoan none (.mutLoan none (.mutLoan none σ)))
      (.mutLoan none (.mutLoan none σ)) :=
  gMismatch (α := none) (β := none) (τ := .mutLoan none (.mutLoan none σ))
    (τ' := .mutLoan none σ) (.refl rfl) (wDead (.mutLoan none σ)) (.refl rfl)

/-- ⭐ **The witness chain exists.**  Every decline theorem of §C/§D/§E applies
    to it, instantiated at these arguments. -/
noncomputable def cW :
    GenChain D Δ Γ .invariant (.mutLoan none (.mutLoan none (.mutLoan none σ)))
      (.mutLoan none σ) :=
  cMismatch (α := none) (β := none) (γ := none)
    (τ := .mutLoan none (.mutLoan none σ)) (τ' := .mutLoan none σ) (τ'' := σ)
    (.refl rfl) (wDead (.mutLoan none σ)) (.refl rfl)
    (.refl rfl) (wDead σ) (.refl rfl)

/-- …and it is `NoRefl`, so normalisation does not collapse it to one element. -/
theorem cW_noRefl : (cW (D := D) (Δ := Δ) (Γ := Γ) σ).NoRefl :=
  cMismatch_noRefl _ _ _ _ _ _

end Inhabited


/-! ## §G  Two of the three side conditions, discharged

`Normalised (cW σ)` (with the identity witness — the chain is already `Normal`,
`NoRefl` and `FlipFree`, so `normaliseFullFlip` returns it unchanged) and
`Fresh (cW σ)` (the chain holds no ADT node at all, so its stamp list is
empty).

⚠ The third — `Reachable` — is **not** discharged here.  See §5.4 of the
report for the route (`entry → normalise → adtHeader → normalise → adtArg` at
an invariant type parameter). -/

section SideConditions

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (σ : Value)

theorem cW_normal : (cW (D := D) (Δ := Δ) (Γ := Γ) σ).Normal :=
  ⟨gMismatch_handOut _ _ _, gMismatch_handOut _ _ _⟩

theorem cW_flipFree : (cW (D := D) (Δ := Δ) (Γ := Γ) σ).FlipFree :=
  ⟨gMismatch_pushFlip _ _ _, gMismatch_pushFlip _ _ _⟩

theorem cW_nodes : (cW (D := D) (Δ := Δ) (Γ := Γ) σ).nodes = [] := by
  simp [cW, cMismatch, gMismatch, wDead, GenChain.nodes, Gen.nodes,
    SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.skel,
    DerivSkel.nodes, SubTag.isUnfold]

theorem cW_fresh : (cW (D := D) (Δ := Δ) (Γ := Γ) σ).Fresh := by
  simp only [GenChain.Fresh, GenChain.stamps, cW_nodes, DerivSkel.stamps]
  exact List.nodup_nil

/-- ⭐ The chain is its own normalisation. -/
noncomputable def cW_normalised : Normalised (cW (D := D) (Δ := Δ) (Γ := Γ) σ) :=
  ⟨cW σ, MLe.rfl _, cW_normal σ, cW_noRefl σ, (cW σ).covers_self,
    List.Subperm.refl _, cW_flipFree σ, fun _ hS => hS⟩

end SideConditions


/-! ## §H  ⭐ PART II — `composeForgetGate`'s TOTALITY: the (T1)/(T2) dichotomy

Arm 15 declines in exactly two ways (report Part II §10):

* **(T1)** the chain does not END in a gate rule — `rec`-INDEPENDENT, and the
  only half a chain-only exclusion lemma could ever address;
* **(T2)** some FRONT element cannot carry the accumulated `ForgettableT`
  backwards — this is where `gc` (hence `rec`) enters, through the single
  `gc`-consuming arm of `forgetDispatch`, `forgetMutBorrow`.

§H proves the (T1) half completely and `rec`-independently, and the two
`rec`-independent *positive* facts that bound (T2) from below. -/

section GateTotality

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable (hD : D.WellFormed) (gc : FrozenGC D Δ)

/-- ⭐ **(T1), shipped walk.**  A chain that does not end in a gate rule is
    declined by `forgetGateBack?` — **for every `gc`, hence for every `rec`.** -/
theorem forgetGateBack_eq_none_of_not_endsInGate :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b), ¬ c.EndsInGate →
      ∀ (hwa : a.WellFormed D Δ), GenChain.forgetGateBack? hD gc c hwa = none := by
  intro a b c
  induction c with
  | single g =>
      intro hne hwa
      simp only [GenChain.EndsInGate] at hne
      cases hg : g.asForgetGate? with
      | none => simpa only [GenChain.forgetGateBack?] using hg
      | some v => rw [hg] at hne; exact absurd rfl hne
  | cons g t ih =>
      intro hne hwa
      simp only [GenChain.EndsInGate] at hne
      simp only [GenChain.forgetGateBack?, ih hne _]

/-- ⭐ **(T1), fallback walk.**  Same statement for `forgetGateBackWalk?` — the
    two walks share their `.single` base case, so neither can rescue the other
    when the chain has no gate at its end. -/
theorem forgetGateBackWalk_eq_none_of_not_endsInGate :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b), ¬ c.EndsInGate →
      ∀ (hwa : a.WellFormed D Δ),
        GenChain.forgetGateBackWalk? hD gc c hwa = none := by
  intro a b c
  induction c with
  | single g =>
      intro hne hwa
      simp only [GenChain.EndsInGate] at hne
      cases hg : g.asForgetGate? with
      | none => simpa only [GenChain.forgetGateBackWalk?] using hg
      | some v => rw [hg] at hne; exact absurd rfl hne
  | cons g t ih =>
      intro hne hwa
      simp only [GenChain.EndsInGate] at hne
      simp only [GenChain.forgetGateBackWalk?, ih hne _]

/-- ⭐⭐ **(T1) for the dispatched view, and hence for arm 15 itself.**
    `composeForgetGate` declines on every covariant chain that does not end in
    `Subtype-Bot` / `-MutableBorrow-Dead-Right` / `-SharedBorrow-Dead-Right`,
    **whatever `rec` is**.  This is the chain-only half of H3, in full. -/
theorem forgetGateBackOr_eq_none_of_not_endsInGate {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (hne : ¬ c.EndsInGate)
    (hwa : a.WellFormed D Δ) :
    GenChain.forgetGateBackOr? hD gc c hwa = none := by
  simp only [GenChain.forgetGateBackOr?,
    forgetGateBack_eq_none_of_not_endsInGate hD gc c hne hwa,
    forgetGateBackWalk_eq_none_of_not_endsInGate hD gc c hne hwa]

/-- ⭐ **The converse at length one: arm 15 is TOTAL on a one-element gate
    chain, for every `gc`.**  No transport step is performed, so no splice, so
    no `rec` — the walk answers from `asForgetGate?` alone. -/
theorem forgetGateBackOr_isSome_of_single_gate {a b : Value}
    (g : Gen D Δ Γ .covariant a b) (hwa : a.WellFormed D Δ)
    (hg : g.asForgetGate?.isSome = true) :
    (GenChain.forgetGateBackOr? hD gc (GenChain.single g) hwa).isSome = true := by
  cases hq : g.asForgetGate? with
  | none => rw [hq] at hg; exact absurd hg (by simp)
  | some v =>
      simp only [GenChain.forgetGateBackOr?, GenChain.forgetGateBack?, hq]
      rfl

/-- ⭐ **A `rec`-free lower bound on (T2).**  The transport across a front
    element whose LEFT value is `⊥`, a literal or a shared borrow **never**
    fails: `forgetBack`'s first move is `forgetShape?`, which answers before any
    dispatch and therefore before any splice.  (Restated at the single-element
    chain the covariant walk actually passes; the general form is
    `forgetBack_isSome_of_forgetShape`, `FrontWalk.lean:125`.) -/
theorem forgetStep_isSome_of_shape {ins : Bool} {a b : Value}
    (g : Gen D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    (r : ForgettableT D Δ Γ ins a)
    (h : forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := ins) a = some r) :
    (Gen.forgetStepOr? gc g hf).isSome = true :=
  Gen.forgetStepOr?_isSome_of_orig gc g hf
    (forgetBack_isSome_of_forgetShape (GenChain.single g) hf gc r h)

end GateTotality


/-! ## §I  ⭐⭐ PART III — THE (T2) CLAUSE, AND A `rec`-FREE SUFFICIENT CONDITION

§H closed the (T1) half of arm 15's totality.  §I states the (T2) half as a
**socket**: one lemma whose hypothesis is exactly "the transport across this
front element declines", so that a splice-decline fact — e.g. `laneep3`'s
`splice_none_of_gate_size_ge_budget` — plugs straight in and yields a decline of
**arm 15 itself**, with no further chain reasoning.

And the dual: a condition on the chain alone under which arm 15 **cannot**
decline, **for every `gc` (hence every `rec`)**. -/

section GateT2

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable (hD : D.WellFormed) (gc : FrozenGC D Δ)

/-- The dispatched step declining forces its first alternative to decline: the
    shipped `forgetBack` call is literally `forgetStepOr?`'s first branch. -/
theorem forgetStepOr_eq_none_left {ins : Bool} {a b : Value}
    (g : Gen D Δ Γ .covariant a b) (hf : ForgettableT D Δ Γ ins b)
    (h : Gen.forgetStepOr? gc g hf = none) :
    forgetBack (GenChain.single g) hf gc = none := by
  cases hq : forgetBack (GenChain.single g) hf gc with
  | none => rfl
  | some r =>
      rw [Gen.forgetStepOr?, hq] at h
      exact absurd h (Option.some_ne_none _)

/-- ⭐⭐ **THE (T2) CLAUSE.**  If the front element cannot carry *any*
    forgettability backwards, arm 15's view declines on the whole chain —
    whatever the tail is, and whatever gate the tail ends in.

    ⭐ This is the socket for a splice-decline: a proof that
    `gc.splice?` refuses inside `forgetMutBorrow` for this `g` gives `hstep`,
    and `hstep` gives a decline of **arm 15**. -/
theorem forgetGateBackOr_cons_eq_none_of_step {a m b : Value}
    (g : Gen D Δ Γ .covariant a m) (t : GenChain D Δ Γ .covariant m b)
    (hstep : ∀ hf : ForgettableT D Δ Γ false m, Gen.forgetStepOr? gc g hf = none)
    (hwa : a.WellFormed D Δ) :
    GenChain.forgetGateBackOr? hD gc (GenChain.cons g t) hwa = none := by
  have h1 : GenChain.forgetGateBack? hD gc (GenChain.cons g t) hwa = none := by
    simp only [GenChain.forgetGateBack?]
    split
    · rfl
    · rename_i v _
      rw [forgetStepOr_eq_none_left gc g v.2 (hstep v.2)]
  have h2 : GenChain.forgetGateBackWalk? hD gc (GenChain.cons g t) hwa = none := by
    simp only [GenChain.forgetGateBackWalk?]
    split
    · rfl
    · rename_i v _
      rw [hstep v.2]
  simp only [GenChain.forgetGateBackOr?, h1, h2]

/-- **Every element's left endpoint is forget-immediate** (`⊥`, a literal or a
    shared borrow) — the shape at which `forgetBack` answers *before* any
    dispatch, hence before any splice.  The last element is unconstrained. -/
def Shaped {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    {a b : Value} → GenChain D Δ Γ .covariant a b → Prop
  | _, _, .single _ => True
  | a, _, .cons _ t =>
      (forgetShape? (D := D) (Δ := Δ) (Γ := Γ) (ins := false) a).isSome = true
        ∧ Shaped t

/-- ⭐⭐ **A `rec`-FREE SUFFICIENT CONDITION FOR ARM 15.**  A chain that ends in
    a gate rule and whose front endpoints are all forget-immediate is served —
    **for every `gc`, hence for every `rec`**.  No splice is ever reached, so
    the frozen budget is irrelevant.

    Together with §H's `forgetGateBackOr_eq_none_of_not_endsInGate` this brackets
    arm 15's totality from both sides: `EndsInGate` is necessary, and
    `EndsInGate ∧ Shaped` is sufficient. -/
theorem forgetGateBack_isSome_of_endsInGate_of_shaped :
    ∀ {a b : Value} (c : GenChain D Δ Γ .covariant a b), c.EndsInGate → Shaped c →
      ∀ (hwa : a.WellFormed D Δ),
        (GenChain.forgetGateBack? hD gc c hwa).isSome = true := by
  intro a b c
  induction c with
  | single g =>
      intro he _ hwa
      simp only [GenChain.EndsInGate] at he
      simpa only [GenChain.forgetGateBack?] using he
  | cons g t ih =>
      intro he hs hwa
      simp only [GenChain.EndsInGate] at he
      obtain ⟨hsh, hst⟩ := hs
      simp only [GenChain.forgetGateBack?]
      have hwt := (Subtype.wellFormed_compat hD g.denote.out_cov.toProp).1.mp hwa
      have hIH := ih he hst hwt
      cases hw : GenChain.forgetGateBack? hD gc t hwt with
      | none => rw [hw] at hIH; exact absurd hIH (by simp)
      | some v =>
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsh
          have hb := forgetBack_isSome_of_forgetShape (GenChain.single g) v.2 gc r hr
          obtain ⟨hfa, hfb⟩ := Option.isSome_iff_exists.mp hb
          simp only [hfb, Option.isSome_some]

/-- …and hence for the dispatched view, i.e. for arm 15 itself. -/
theorem forgetGateBackOr_isSome_of_endsInGate_of_shaped {a b : Value}
    (c : GenChain D Δ Γ .covariant a b) (he : c.EndsInGate) (hs : Shaped c)
    (hwa : a.WellFormed D Δ) :
    (GenChain.forgetGateBackOr? hD gc c hwa).isSome = true :=
  GenChain.forgetGateBackOr?_isSome_of_orig hD gc c hwa
    (forgetGateBack_isSome_of_endsInGate_of_shaped hD gc c he hs hwa)

end GateT2


/-! ## §J  ⭐⭐ THE MUTABLE/SHARED ASYMMETRY — **IT NO LONGER EXISTS.**  An
    obituary, stated at the guards

R1 folded an end-read arm into `GenChain.asMutLoanSame?`'s `cons`/`none` branch
and, for a while, no mirror existed on `GenChain.asShrLoanRight?`.  §J used to
state that difference as three theorems whose common content was *"the shared
view never looks at its head"*, so that the question *"should
`asShrLoanRight?` get the same arm?"* rested on machine-checked statements
rather than on a reading.

⭐ **Those three theorems are now FALSE — and that is a success, not a
regression.**  A sister lane landed the mirrored `GenChain.shrEndReadArm?` fold
into `asShrLoanRight?`'s `cons`/`none` branch (`Step/Loans.lean`, with its
reduction helpers alongside it), so on the shared side too the head **is** a
scrutinee, and the `[shrLoanRight introduction, shared-loan block]` shape that
used to reach the fall-through now fires.  The theorems below are the
restatements: each says what the guard now does, and each names the claim it
replaces.  ⛔ Nothing was deleted and nothing is `sorry`ed — the coverage gap
these theorems witnessed was closed by a fix, not papered over.

⚠ Honest residue.  Head-*irrelevance* survives at length ≥ 3
(`asShrLoanRight_cons_cons_head_irrelevant`): the fold promoted only the
chain's **second-to-last** element from irrelevant to scrutinee.  Accordingly
the old "a declining tail is fatal at any length" law survives only as the
`cons`-tail law below; the length-2 case it loses is not hidden — it is stated
positively, right above it, as the case that now *fires*. -/

section MutShrAsymmetry

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
variable {a m b : Value}

/-- ⭐ **The mutable view, post-R1: the HEAD is a scrutinee.**  On a two-element
    run whose tail declines, the answer is `GenChain.endReadArm? g blk` — which
    reads `g`.  (`GenChain.endReadArm?_isSome`, `Step/Loans.lean`, shows it can
    be `some`.) -/
theorem asMutLoanSame_cons_single_eq_endReadArm (g : Gen D Δ Γ p a m)
    (blk : Gen D Δ Γ p m b) (hb : blk.asMutLoanSameLast? = none) :
    (GenChain.cons g (GenChain.single blk)).asMutLoanSame?
      = GenChain.endReadArm? g blk := by
  simp only [GenChain.asMutLoanSame?, hb]

/-- ⭐ **The shared mirror, post-fold: the HEAD IS a scrutinee here too.**  Same
    chain shape and same hypothesis as the mutable twin above — and now the same
    answer: `GenChain.shrEndReadArm? g blk`, which reads `g`.
    (`GenChain.shrEndReadArm?_isSome`, `Step/Loans.lean`, shows it can be
    `some`.)

    ⚠ **Replaces `asShrLoanRight_cons_single_eq_none`**, which asserted the value
    was `none` outright, *for every* `g`.  That statement documented the coverage
    gap and became false the moment the shared fold landed. -/
theorem asShrLoanRight_cons_single_eq_shrEndReadArm (g : Gen D Δ Γ p a m)
    (blk : Gen D Δ Γ p m b) (hb : blk.asShrLoanRightLast? = none) :
    (GenChain.cons g (GenChain.single blk)).asShrLoanRight?
      = GenChain.shrEndReadArm? g blk := by
  simp only [GenChain.asShrLoanRight?, hb]

/-- ⭐⭐ **The gap, closed positively.**  Exactly the shape the old §J theorems
    said could never fire — a covariant `[shrLoanRight introduction,
    shared-loan block]` run — makes the shared view fire.  This is the shared
    twin of what R1 bought on the mutable side. -/
theorem asShrLoanRight_cons_single_isSome_of_intro
    (g : Gen D Δ Γ .covariant a m) (blk : Gen D Δ Γ .covariant m b)
    (hg : g.asShrLoanRightLast?.isSome = true)
    (hblk : blk.asShrLoanBlk?.isSome = true) :
    (GenChain.cons g (GenChain.single blk)).asShrLoanRight?.isSome = true :=
  GenChain.asShrLoanRight?_cons_single_isSome_of_arm _ _
    (GenChain.shrEndReadArm?_isSome _ _ hg hblk)

/-- **A declining tail is fatal from length 3 on — and only from there.**  ⚠
    **Replaces `asShrLoanRight_cons_eq_none_of_tail`** ("fatal at any length, so
    no front extension can ever rescue it"), which the fold falsified at length
    2 precisely.  Peeling a front element off a `cons` tail is still
    unconditional, because the fold scrutinises the head only when the tail is a
    `single`; the length-2 case this drops is the one stated positively
    immediately above, not a case quietly excluded. -/
theorem asShrLoanRight_cons_cons_eq_none_of_tail {m' : Value}
    (g : Gen D Δ Γ p a m) (g' : Gen D Δ Γ p m m') (t : GenChain D Δ Γ p m' b)
    (h : (GenChain.cons g' t).asShrLoanRight? = none) :
    (GenChain.cons g (GenChain.cons g' t)).asShrLoanRight? = none :=
  GenChain.asShrLoanRight?_cons_cons_eq_none g g' t h

/-- ⭐⭐ **Head-RELEVANCE, the sharpest form of the closure.**  Two heads with the
    same endpoints, over the same trailing shared-loan block, give **different**
    answers: the shared-loan introduction makes the view fire, the
    non-introduction leaves it `none`.

    ⚠ **Replaces `asShrLoanRight_cons_head_irrelevant`**, which asserted the
    exact opposite and closed with *"the post-R1 mutable view does not have this
    property: that is exactly what R1 removed"*.  The shared view does not have
    it either any more — the mutable/shared asymmetry §J was written to document
    was closed by the `shrEndReadArm?` fold. -/
theorem asShrLoanRight_cons_head_relevant
    (g g' : Gen D Δ Γ .covariant a m) (blk : Gen D Δ Γ .covariant m b)
    (hg : g.asShrLoanRightLast?.isSome = true)
    (hg' : g'.asShrLoanRightLast? = none)
    (hblk : blk.asShrLoanBlk?.isSome = true)
    (hlast : blk.asShrLoanRightLast? = none) :
    (GenChain.cons g (GenChain.single blk)).asShrLoanRight?.isSome
      ≠ (GenChain.cons g' (GenChain.single blk)).asShrLoanRight?.isSome := by
  have h₁ : (GenChain.cons g (GenChain.single blk)).asShrLoanRight?.isSome = true :=
    asShrLoanRight_cons_single_isSome_of_intro g blk hg hblk
  have h₂ : (GenChain.cons g' (GenChain.single blk)).asShrLoanRight? = none :=
    GenChain.asShrLoanRight?_cons_single_eq_none g' blk hlast
      (GenChain.shrEndReadArm?_eq_none_of_head g' blk hg')
  rw [h₁, h₂]
  simp

/-- **What survives of head-irrelevance: length ≥ 3.**  The fold promoted only
    the chain's second-to-last element to a scrutinee, so when the tail is
    itself a `cons` the head still cannot change whether the view fires. -/
theorem asShrLoanRight_cons_cons_head_irrelevant {m' : Value}
    (g g' : Gen D Δ Γ p a m) (g'' : Gen D Δ Γ p m m')
    (t : GenChain D Δ Γ p m' b) :
    (GenChain.cons g (GenChain.cons g'' t)).asShrLoanRight?.isSome
      = (GenChain.cons g' (GenChain.cons g'' t)).asShrLoanRight?.isSome := by
  cases h : (GenChain.cons g'' t).asShrLoanRight? with
  | none =>
      rw [GenChain.asShrLoanRight?_cons_cons_eq_none g g'' t h,
        GenChain.asShrLoanRight?_cons_cons_eq_none g' g'' t h]
      rfl
  | some w =>
      have ht : ((GenChain.cons g'' t).asShrLoanRight?).isSome = true := by
        rw [h]; rfl
      rw [GenChain.asShrLoanRight?_cons_isSome_of_tail g _ ht,
        GenChain.asShrLoanRight?_cons_isSome_of_tail g' _ ht]

end MutShrAsymmetry


/-! ## §K  ⭐ THE (T2b) REGION — WHAT CAN AND CANNOT BE SETTLED FROM THE CHAIN

Three facts that together fix the shape of the remaining question.

* `gcZero` — a **legitimate, `sorry`-free `FrozenGC`** requiring no
  `composeFuel`.  It exists because `ComposeRec D Δ (0,0,0)` is inhabited
  *vacuously*: `MLt m (0,0,0)` is false, so the recursion is never callable.
  ⇒ the `∀ gc` in §H/§I is quantification over a **non-empty** type, and every
  splice declines at it.
* ⛔ `frozenX_ne_zero` — **and `gcZero` is OUT OF ARM 15's DOMAIN.**
  `composeForgetGate` builds `gc = ⟨(c.comp₁, c.decl, c.mass), rec⟩`, and no
  chain has `decl = mass = 0` (`Gen.declSize_add_mass_pos` summed along the
  chain).  ⭐ **So nobody may refute H3 with `gcZero`** — RULE 59.
* ⇒ the honest residue is stated in report §22. -/

section FrozenZero

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-- Nothing is `MLt`-below the zero triple. -/
theorem mlt_zero_false (m : Nat × Nat × Nat) : ¬ MLt m (0, 0, 0) := by
  simp only [MLt]
  omega

/-- ⭐ **A `FrozenGC` that needs no `composeFuel`.**  Its recursion is callable
    only strictly below `(0,0,0)`, i.e. never — so it is definable outright and
    is `sorryAx`-free.  This is what makes every `∀ gc` statement in §H/§I
    non-vacuous without any circularity (`laneguard3` §B.1). -/
noncomputable def gcZero (D : DeclCtx) (Δ : TyVarCtx) : FrozenGC D Δ where
  X := (0, 0, 0)
  gcRec := fun {_ _ _ _} _ _ _ _ _ hlt => absurd hlt (mlt_zero_false _)

/-- At `gcZero` **every** splice declines, for a completely explicit reason. -/
theorem gcZero_splice_eq_none {Γ' : LftCtx} {x y : Value}
    (k : GenChain D Δ Γ' .covariant x y) : (gcZero D Δ).splice? k = none :=
  FrozenGC.splice?_eq_none _ k (fun h => mlt_zero_false _ h.2.2.2.2)

/-- Every chain charges something: `Gen.declSize_add_mass_pos`, summed. -/
theorem genChain_decl_add_mass_pos {a b : Value} (c : GenChain D Δ Γ p a b) :
    0 < c.decl + c.mass := by
  induction c with
  | single g =>
      simpa only [GenChain.decl, GenChain.mass] using g.declSize_add_mass_pos
  | cons g t ih =>
      simp only [GenChain.decl, GenChain.mass]
      have := g.declSize_add_mass_pos
      omega

/-- ⛔⛔ **`gcZero` can never be the `gc` arm 15 builds.**  `composeForgetGate`
    freezes `X = (c.comp₁, c.decl, c.mass)` for the chain it was called on, and
    that triple is never `(0,0,0)`.  Any "refutation" of H3 that instantiates
    `gcZero` is therefore **out of domain** (RULE 59). -/
theorem frozenX_ne_zero {a b : Value} (c : GenChain D Δ Γ p a b) :
    ((c.comp₁, c.decl, c.mass) : Nat × Nat × Nat) ≠ (0, 0, 0) := by
  intro h
  have hd : c.decl = 0 := congrArg (fun t => t.2.1) h
  have hm : c.mass = 0 := congrArg (fun t => t.2.2) h
  have := genChain_decl_add_mass_pos c
  omega

end FrozenZero

end ArmMatrix
end BorrowCheck.BC
