/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.MutBorrowFlipProbe —
  ⚠⚠ **THE ANSWER to "can `Gen.asMutBorrowF?`'s flip arm actually be BUILT?"**

  **YES.**  This file is the evidence: the arm below is complete, `sorry`-free,
  and depends only on `[propext, Classical.choice, Quot.sound]`.

  It was written because the proposal to add `Gen.asMutBorrowF?` to shipped
  `Step/Loans.lean` rested on *"every ingredient exists"* — and that is exactly
  how the `Γ.kill α` obstruction was mis-stated three times before dissolving on
  contact.  A prediction is not a result; this makes it one.

  ⚠⚠ **Two corrections to the proposal, both found by building it:**

  1. **`Gen.castVariance` is NOT needed.**  Matching `g : Gen … p a b` against
     `.flip g₀` unifies `p := q.reverse` with `g₀ : Gen … q b a`, so the ambient
     `p.reverse` is already `q.reverse.reverse` and **`Gen.flip` alone lands
     both children.**  The "step up" — that `mutBorrow` transports two `Gen`s at
     opposite variances where `asShrBorrowF?` transports only a `Prop` — is real
     in principle and **costs nothing here.**
  2. ⚠ Which is fortunate, because `Gen.castVariance` (`Step/Adt.lean:914`)
     reports `declSize`, `mass` and `roots` but **NOT `npromoAt` and NOT
     `nodes`** — and `asMutBorrow?`'s payload requires `Descends` (all three
     components) *and* a `nodes` bound.  Had the cast been needed, it would have
     had to be strengthened first.

  The only real step is one `Variance.reverse_reverse` rewrite under
  `LftComp.of_reverse` — **exactly what the sibling `Gen.asShrBorrowF?` already
  does at `Step/Loans.lean:1836`.**

  ⚠ **Scratch only.**  Nothing shipped is edited; this is the justification for
  a shipped edit, not the edit.
-/
import BorrowCheck.BC.Proofs.Transitivity.Step.Loans

namespace BorrowCheck.BC
namespace MutBorrowFlipProbe

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- The would-be flip arm, written against `Gen.asMutBorrow?`'s exact payload. -/
noncomputable def asMutBorrowF? {p : Variance} {a b : Value} :
    (g : Gen D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ_p : Value) ×' (τ_c : Value) ×'
      (β : Option Lifetime) ×' (τ'_p : Value) ×' (τ'_c : Value) ×'
      PLift (a = .mutBorrow α τ_p τ_c) ×' PLift (b = .mutBorrow β τ'_p τ'_c) ×'
      PLift (LftComp Γ p α β) ×'
      { gp : Gen D Δ Γ p.reverse τ_p τ'_p //
        Descends gp.measure g.measure ∧ gp.nodes.Subperm g.nodes } ×'
      { gc : Gen D Δ Γ p τ_c τ'_c //
        Descends gc.measure g.measure ∧ gc.nodes.Sublist g.nodes })
  | .flip g₀ => by
      -- ⚠ Matching `g : Gen … p a b` against `.flip g₀` unifies `p := q.reverse`
      -- with `g₀ : Gen … q b a`.  So the ambient `p.reverse` is `q.reverse.reverse`
      -- and **`Gen.flip` alone lands both children — no `castVariance` needed.**
      refine match h : g₀.asMutBorrow? with
        | none => none
        | some w => ?_
      exact some ⟨w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.1, w.2.1, w.2.2.1,
        w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
        ⟨LftComp.of_reverse (by
          rw [Variance.reverse_reverse]
          exact w.2.2.2.2.2.2.2.2.1.down)⟩,
        ⟨Gen.flip w.2.2.2.2.2.2.2.2.2.1.1, by
          simpa only [Gen.measure_flip] using w.2.2.2.2.2.2.2.2.2.1.2.1,
          by simpa only [Gen.nodes] using w.2.2.2.2.2.2.2.2.2.1.2.2⟩,
        ⟨Gen.flip w.2.2.2.2.2.2.2.2.2.2.1, by
          simpa only [Gen.measure_flip] using w.2.2.2.2.2.2.2.2.2.2.2.1,
          by simpa only [Gen.nodes] using w.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | g => g.asMutBorrow?

end MutBorrowFlipProbe
end BorrowCheck.BC

#print axioms BorrowCheck.BC.MutBorrowFlipProbe.asMutBorrowF?
