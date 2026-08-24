import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ChainCombination
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ContraPairContract

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleSegment —
  **the segment-scan half of HOLE 11/16, and a narrow/wide audit of HOLE 14.**

  ## ⚠⚠ The narrow/wide trap, third appearance — in MY area

  `composeLoanCancel` was repointed to `GenChain.asLoanCancelBlk?`
  (`SubtypeTCompose.lean:1776`).  But the coverage skeleton still speaks the
  **narrow** dialect in three places:

  | site | view used | shipped guard reads |
  |---|---|---|
  | `GenChain.ViewFires` (`GlobalCoverage.lean:278`) | `asLoanCancel?` | `asLoanCancelBlk?` |
  | `HOLE 9` `loanCancel_of_headMoves` | `asLoanCancel?` | `asLoanCancelBlk?` |
  | `Gen.PairMoves` (`GlobalCoverage.lean:197`) | `pairContract?` | `pairContractBlk?` |

  ⚠ **This closes, but only because the gap runs the safe way.**  `ViewFires`
  *supplies* the narrow fact and the guard *demands* the wide one, and
  `GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel?` converts narrow ⇒ wide.
  **Had the repoint gone the other way — guard narrow, skeleton wide — the
  crossing would be unavailable.**  §1 does the crossing explicitly so nothing
  rests on noticing it.

  ## ⚠⚠ HOLE 14's "the other eleven are identical" is FALSE — real count

  `HOLE 14` (`guard_isSome_of_view`) names **twelve** guards, states **one**
  (`composeBox`), and asserts the remaining eleven are *"identical … so `isSome`
  transfers by `split`"*.  Checked rather than assumed:

  * **11 statements are hidden**, not 0.
  * ⚠ **At least two are NOT identical**:
    * **`composeLoanCancel`** — matches `asLoanCancelBlk?`, so a `ViewFires`
      hypothesis (narrow) does **not** transfer by `split` alone; it needs the
      never-weaker bridge.  §1 supplies it.
    * **`composeMutLoanRightContra`** — `cases p` first (⇒ `none` at covariant),
      then matches **two** views in sequence (`mutLoanRightForgetFrontWalk?`
      *then* `asMutLoanRightFirst?`).  `isSome` cannot transfer from one view's
      `isSome` by `split` at all.

  So the honest count for HOLE 14 is **1 stated + 9 plausibly-mechanical + 2
  that need real work**, not "1 + 11 identical".

  ⚠ I did not edit `GlobalCoverage.lean`; this module is additive.
-/

namespace BorrowCheck.BC
namespace HoleSegment

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
variable {a b m : Value}

/-! ## §1 — HOLE 9 and HOLE 14, crossed to the view the guard actually reads -/

/-- ✅ **HOLE 9, in the wide dialect.**  `GenChain.headMoves` puts the chain in
    **`asLoanCancelBlk?`** — the view `composeLoanCancel` now guards on — not
    merely in `asLoanCancel?`. -/
theorem loanCancelBlk_of_headMoves (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hm : GenChain.headMoves g t) :
    (GenChain.cons g t).asLoanCancelBlk?.isSome = true :=
  -- ⭐ laneShr: `GlobalCoverage.loanCancel_of_headMoves` now concludes the WIDE
  -- view directly, so the `asLoanCancelBlk?_isSome_of_asLoanCancel?` step that
  -- used to be needed here is gone.  This lemma is now a restatement.
  GlobalCoverage.loanCancel_of_headMoves g t hm

/-- ✅✅ **The segment-scan path, end to end: `headMoves` ⇒ the guard fires.**

    This is `HOLE 9` composed with the `composeLoanCancel` instance of
    `HOLE 14` — the instance `HOLE 14` promised as "identical" and did not
    state, and which is **not** identical (see the module docstring). -/
theorem composeLoanCancel_isSome_of_headMoves
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (c : GenChain D Δ Γ p a b) (hr : c.Reachable) (hf : c.Fresh)
    (w : Normalised c) (rec : ComposeRec D Δ (c.comp₁, c.decl, c.mass))
    {x : Value} {g : Gen D Δ Γ p a x} {t : GenChain D Δ Γ p x b}
    (hw : w.1 = GenChain.cons g t) (hm : GenChain.headMoves g t) :
    (composeLoanCancel hwa hwb c hr hf w rec).isSome = true := by
  -- ⭐ laneShr: the hypothesis is now the WIDE view, which is exactly what
  -- `composeLoanCancel` guards on — so this is a direct `split`, and no longer
  -- needs `Coverage.composeLoanCancel_isSome`'s narrow-to-wide transfer.
  have hv : (GenChain.asLoanCancelBlk? w.1).isSome = true := by
    rw [hw]; exact GlobalCoverage.loanCancel_of_headMoves g t hm
  unfold composeLoanCancel
  split
  · rename_i hlc; rw [hlc] at hv; exact absurd hv (by simp)
  · rfl

/-! ## §2 — ⚠ the skeleton UNDER-claims: `PairMoves` is narrower than the guard

`Gen.PairMoves` is `pairStep?.isSome ∨ pairContract?.isSome` — the **narrow**
contraction.  Since `composeLoanCancel` now reads `pairContractBlk?`, a pair on
which only the **block** arm fires is a pair the shipped guard handles but which
`PairMoves` does **not** record.

⚠ So widening `PairMoves` to `PairMovesBlk` would let `HOLE 9` claim strictly
more chains at no cost to the guards.  That is a concrete, cheap improvement to
the coverage skeleton available *because* of the landing — offered here rather
than edited into `GlobalCoverage.lean`, which I do not own.
-/

/-- The pair admits a local step **in the dialect the shipped guard speaks**. -/
def PairMovesBlk (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) : Prop :=
  (g.pairStep? h).isSome = true ∨ (g.pairContractBlk? h).isSome = true

/-- ✅ **Widening is sound**: everything `Gen.PairMoves` claims, `PairMovesBlk`
    claims. -/
theorem pairMovesBlk_of_pairMoves {g : Gen D Δ Γ p a m} {h : Gen D Δ Γ p m b}
    (hm : Gen.PairMoves g h) : PairMovesBlk g h := by
  rcases hm with hs | hc
  · exact Or.inl hs
  · exact Or.inr (Gen.pairContractBlk?_isSome_of_pairContract? g h hc)

/-! ## §3 — ⚠ CONTROLS

A crossing lemma whose hypothesis is unsatisfiable proves nothing.  The
`(shrBorrowDeadRight, shrBorrow)` witness validated in
`Scratch/ContraPairContract.lean` (`control_positive_shrBorrow_claims`) is
reused here to show the antecedent is genuinely inhabited.
-/

/-- ✅ **POSITIVE CONTROL — `headMoves` is inhabited.**  The pair the
    contraction is written for really does move, so §1's antecedent is not
    vacuous and the lemmas above have content. -/
theorem control_headMoves_inhabited
    {α β : Option Lifetime} {τ : Value} {v₀ : Value}
    (hD : D.WellFormed) (hwa : v₀.WellFormed D Δ)
    (hd : LftDead Γ α) (hf : ForgettableT D Δ Γ false v₀)
    (hc : Compat D v₀ (.shrBorrow α τ))
    (hle : LftGe Γ α β) (hss : SharedSubtype D Δ Γ τ τ') :
    GenChain.headMoves
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.shrBorrowDeadRight (v₀ := v₀) (α := α) (τ := τ)
          rfl hd hf hc)))
      (GenChain.single
        (Gen.base (.covariant (SubtypeT.shrBorrow (α := α) (τ := τ) (β := β)
          (τ' := τ') rfl rfl hle hss)))) :=
  -- ⭐ laneShr: `headMoves`' right disjunct is now `pairContractBlk?`; the
  -- control still claims it, one `isSome_of` step later.
  Or.inr (Gen.pairContractBlk?_isSome_of_pairContract? _ _
    (ContraPairContract.control_positive_shrBorrow_claims hD hwa hd hf hc
      hle hss))

/-- ✅ **…and therefore the wide view fires on it**, closing the loop from a
    concrete witness all the way to the view `composeLoanCancel` reads. -/
theorem control_asLoanCancelBlk_fires
    {α β : Option Lifetime} {τ : Value} {v₀ : Value}
    (hD : D.WellFormed) (hwa : v₀.WellFormed D Δ)
    (hd : LftDead Γ α) (hf : ForgettableT D Δ Γ false v₀)
    (hc : Compat D v₀ (.shrBorrow α τ))
    (hle : LftGe Γ α β) (hss : SharedSubtype D Δ Γ τ τ') :
    (GenChain.cons
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.shrBorrowDeadRight (v₀ := v₀) (α := α) (τ := τ)
          rfl hd hf hc)))
      (GenChain.single
        (Gen.base (.covariant (SubtypeT.shrBorrow (α := α) (τ := τ) (β := β)
          (τ' := τ') rfl rfl hle hss))))).asLoanCancelBlk?.isSome = true :=
  loanCancelBlk_of_headMoves _ _
    (control_headMoves_inhabited hD hwa hd hf hc hle hss)

end HoleSegment
end BorrowCheck.BC
