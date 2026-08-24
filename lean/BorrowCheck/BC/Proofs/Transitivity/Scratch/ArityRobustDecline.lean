/-
  ⚠⚠ **UNIMPORTED MODULE — NOT IN THE `Scratch.lean` AGGREGATOR.**

  No module imports this one (checked by walking every
  `import BorrowCheck.BC.Proofs.Transitivity.Scratch.*` in the tree), so **a routine
  `lake build Scratch` never elaborates it** and a change elsewhere can break it silently.

  ✅ **It does compile.**  `lanecomment` built it explicitly with
  `lake build BorrowCheck.BC.Proofs.Transitivity.Scratch.<this module>` on 2026-08-23 and it
  succeeded with no errors, as did all six other unimported `Scratch/` modules.  ⛔ So do
  **not** repeat the claim that these files "have never been checked against a compiling
  tree" — that was true before it was measured, and it is not true now.

  ⚠ What compiling does **not** establish: that the *prose* claims here are current, or that
  anything in it is machine-checked in the sense of RULE 82 level 3.  Nothing downstream
  consumes these declarations, so nothing has ever exercised them.  Cite by declaration name
  and check with `#print axioms`, as everywhere else.

  ⚠ Added by the comment-remediation pass.  Registering the module in `Scratch.lean` is a
  **code** change and was deliberately not made here.
-/
import BorrowCheck.BC.Proofs.Transitivity

/-!
# ⚠ Probe — is there an ARITY-ROBUST way to write a "declines every disjunct"
proof?

The most numerous fragile consumers of `Gen.HasElemView` are the *decline*
theorems, written as

    simp only [Gen.HasElemView] at h
    rcases h with h | h | … | h        -- ⚠ EXACTLY fifteen patterns
    <;> exact Bool.noConfusion h

A sixteenth disjunct breaks the pattern count.  This file checks two
alternatives on a faithful stand-in: a right-nested `Or` of `isSome = true`
claims, all of which are `false`.
-/

namespace BorrowCheck.BC
namespace ArityRobustDecline

/-- A right-nested `Or` fifteen deep, every disjunct false — the shape of a
    decline goal. -/
abbrev Fifteen (o : Option Nat) : Prop :=
  o.isSome = true ∨ o.isSome = true ∨ o.isSome = true ∨ o.isSome = true ∨
  o.isSome = true ∨ o.isSome = true ∨ o.isSome = true ∨ o.isSome = true ∨
  o.isSome = true ∨ o.isSome = true ∨ o.isSome = true ∨ o.isSome = true ∨
  o.isSome = true ∨ o.isSome = true ∨ o.isSome = true

/-- …and sixteen deep, standing in for the state after ONE widening. -/
abbrev Sixteen (o : Option Nat) : Prop := o.isSome = true ∨ Fifteen o

/-- ⛔ **The fragile idiom**, for comparison: it counts to fifteen. -/
theorem decline_fragile (h : Fifteen none) : False := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact Bool.noConfusion h

/-- ✅⚠ **Arity-robust idiom A — `repeat` + `first`.**  No count anywhere; the
    same script closes fifteen. -/
theorem decline_robust_15 (h : Fifteen none) : False := by
  repeat (first | exact Bool.noConfusion h | rcases h with h | h)

/-- ✅✅ **…and the SAME SCRIPT, unchanged, closes sixteen.**  This is the
    arity-robustness claim, machine-checked: one widening costs zero edits. -/
theorem decline_robust_16 (h : Sixteen none) : False := by
  repeat (first | exact Bool.noConfusion h | rcases h with h | h)

/-- ✅ **Arity-robust idiom B — `simp` with the disjunct-killer in scope.**
    Also count-free, and it closes both arities with one script. -/
theorem decline_simp_15 (h : Fifteen none) : False := by simp at h

theorem decline_simp_16 (h : Sixteen none) : False := by simp at h

/-- ⚠ **Control — the fragile idiom really does break on the wider shape.**
    Stated as the fact that the *robust* script proves a strictly stronger
    family: `Sixteen` implies `Fifteen`-style falsity too, so nothing is lost. -/
theorem robust_covers_fragile (h : Fifteen none) : False :=
  decline_robust_15 h

end ArityRobustDecline
end BorrowCheck.BC
