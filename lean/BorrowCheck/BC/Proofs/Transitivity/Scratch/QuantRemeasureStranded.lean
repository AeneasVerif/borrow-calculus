/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.QuantRemeasureStranded —
  ⭐ **laneQuant's WORKING module (UNREGISTERED — do not add to `Scratch.lean`).**

  ⭐⭐ **RE-MEASUREMENT OF THE TWO STRANDED-NESS SCAFFOLDS AT `…QuantN` STRENGTH.**

  `ReachStranded.reachable_noStrandedIntro` / `.reachable_noStrandedElim` are
  22-case inductions over `GenChain.Reachable`, **every case `sorry`'d by design**,
  both stated assuming **`Reachable` only**.  `hsi`/`hse` are in fact asked of
  `w.1`, which additionally carries `Normal`, `NoRefl` and `FlipFree`.

  ------------------------------------------------------------------
  ⛔⛔ **THE HONEST HEADLINE: THIS FILE CONTAINS ALMOST NOTHING, BECAUSE MOST OF
  THE RE-MEASUREMENT WAS ALREADY DONE AND I DID NOT LOOK FIRST.**

  I wrote and compiled eight lemmas here before grepping for their statements.
  ⛔ **All eight were duplicates or subsumed:**

  | what I proved | already shipped, `sorry`-free |
  |---|---|
  | `subst`/`declSub`/`flip`/`both` are never introductions | `ReachStrandedTransport.isIntro_isBase` |
  | `subst`/`declSub`/`flip`/`both` are never eliminations | `ReachStrandedTransport.isElim_isBase`, `.not_isElim_flip` |
  | `NoStrandedIntro` from a pairwise fact | `ReachStrandedTransport.noStrandedIntro_iff` (an **iff** — strictly stronger) |
  | `NoStrandedElim` from a pairwise fact | `ReachStrandedTransport.noStrandedElim_iff` |

  ⭐ **All eight are deleted.**  Same lesson `Scratch/Assembly.lean` §4 records for
  Residual G — *"GREP FOR THE STATEMENT BEFORE PROVING IT"* — and I record the
  violation rather than quietly shipping duplicates.

  ------------------------------------------------------------------
  ⭐⭐ **THE MEASUREMENT, which is what survives:**

  1. **The 22-case `Reachable` induction is not needed for `hsi`/`hse` either.**
     `noStrandedIntro_iff` / `noStrandedElim_iff` reduce both predicates to
     `AllAdj QIntro` / `AllAdj QElim` **definitionally, per constructor**, and
     `AllAdj` is a two-case structural recursion over the chain.  No reachability
     appears anywhere in that reduction.  ⇒ **0 of 22 survive.**

  2. **Four of the five element rows of the pair matrix are already vacuous.**
     `QIntro g t` is vacuous unless `Gen.IsIntro g`; `QElim g t` is vacuous unless
     `t.headIsElim`; and `isIntro_isBase` / `isElim_isBase` say **only `Gen.base`
     can be either.**  ⇒ the 5 × 5 pair matrix collapses to **one row** for
     `QIntro` (`g = base`) and **one column** for `QElim` (`t.head = base`).

  ⇒ ⭐ **The true residue is ONE pair-cell for `hsi` and ONE for `hse`**, not
  twenty-one descent-transport lemmas each.  §1 names each as a single target.

  ⚠ ⛔ **What this does NOT say.**  It does not say the two cells are *easy*: the
  `QIntro` cell must still show a `base` introduction adjacent to an arbitrary
  head either meets another introduction, admits a local step, or fires the
  extended end read — genuine calculus.  It says the *count* is 1, not 21, and
  that the surrounding framework is already built and audited.

  ⛔ No negative result from the `Reachable`-only scaffolds is inherited.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.ReachStrandedTransport

namespace BorrowCheck.BC
namespace QuantRemeasureStranded

open GlobalCoverage ReachStrandedTransport

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! # §1 — the two surviving obligations, named

⚠ Stated with the *element* hypotheses rather than chain ones because
`GenChain.Normal` is `handOut? = none` **pointwise**, so this is exactly what a
`Normal` chain hands each adjacent position. -/

/-- ⭐ **THE WHOLE OF `hsi`, at `…QuantN` strength** — one pair-cell: a `base`
    introduction with `Normal`/`NoRefl`/`FlipFree` available. -/
def HsiCell (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance) : Prop :=
  ∀ {a m b : Value} (h : SubtypeVT D Δ Γ p a m) (t : GenChain D Δ Γ p m b),
    (Gen.base h).handOut? = none → (Gen.base h).isRefl? = none →
    t.Normal → t.NoRefl → t.FlipFree →
    QIntro (Gen.base h) t

/-- ⭐ **THE WHOLE OF `hse`, at `…QuantN` strength** — one pair-cell: an arbitrary
    left neighbour of a `base` elimination. -/
def HseCell (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance) : Prop :=
  ∀ {a m b : Value} (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b),
    g.handOut? = none → g.isRefl? = none →
    t.Normal → t.NoRefl → t.FlipFree →
    QElim g t

/-- ✅ **`HsiCell` discharges `hsi` on every `Normal`, `NoRefl`, `FlipFree`
    chain**, using only shipped apparatus.  ⭐ Note the complete absence of
    `Reachable`. -/
theorem noStrandedIntro_of_cell (H : HsiCell D Δ Γ p) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
      c.Normal → c.NoRefl → c.FlipFree → c.NoStrandedIntro
  | _, _, .single _, _, _, _ => trivial
  | _, _, .cons g t, hn, hnr, hff => by
      refine ⟨fun hi => ?_, noStrandedIntro_of_cell H t hn.2 hnr.2 hff.2⟩
      obtain ⟨h, rfl⟩ := isIntro_isBase g hi
      exact H h t hn.1 hnr.1 hn.2 hnr.2 hff.2 hi

/-- ✅ **`HseCell` discharges `hse` likewise.** -/
theorem noStrandedElim_of_cell (H : HseCell D Δ Γ p) :
    {a b : Value} → (c : GenChain D Δ Γ p a b) →
      c.Normal → c.NoRefl → c.FlipFree → c.NoStrandedElim
  | _, _, .single _, _, _, _ => trivial
  | _, _, .cons g t, hn, hnr, hff =>
      ⟨H g t hn.1 hnr.1 hn.2 hnr.2 hff.2,
        noStrandedElim_of_cell H t hn.2 hnr.2 hff.2⟩

end QuantRemeasureStranded
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.QuantRemeasureStranded.HsiCell
#print axioms BorrowCheck.BC.QuantRemeasureStranded.HseCell
#print axioms BorrowCheck.BC.QuantRemeasureStranded.noStrandedIntro_of_cell
#print axioms BorrowCheck.BC.QuantRemeasureStranded.noStrandedElim_of_cell
end Audit
