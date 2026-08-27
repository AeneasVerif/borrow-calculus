import BorrowCheck.BC.Proofs.Transitivity.Scratch.PartnerForgetStep

/-! # ⛔ CORRECTION TO CHECKPOINT 13's VERDICT — **laneFR2 IS RIGHT, AND BOTH RESULTS STAND**

laneFR2's charge: live's `MutBorrowLegP` has **free** endpoints, whereas in the row itself
`σ_c, σ_p` are components of `w` and `τ_c, τ_p` components of `x`, **pinned by the inversions** —
so reaching `TransAll` *"also grows `w` and `x`"*, and what the row really needs is **bounded**
transitivity.

⭐⭐⭐ **The charge is correct, and §1 turns it into a type.**  The reconciliation is exact:

| statement | verdict |
|---|---|
| `PartnerForgetStep.MutBorrowLegP` — the residue **as a standalone `Prop`**, endpoints free | ✅ `↔ TransAll` (checkpoint 13, unchanged) |
| the **row inside the assembly**, where `w` and `x` are fixed by the ambient goal | ⛔ **NOT `TransAll`** — the instance needed is at values **strictly below `w` and `x`** |

⇒ ⛔ **Checkpoint 13's verdict table over-stated.**  *"`PartnerForget` on `Subtype.rec` ⇒ ≡ TransAll"*
is true only of the **isolated** residue.  ⛔ It is **not** a refutation of the row in an assembly
that carries an induction hypothesis at smaller values, because there the residue is discharged
**by that hypothesis**, not by an appeal to the goal.
⭐ **The two results do not conflict; they are about different objects** — the very error shape the
supervisor flagged twice today, and this is the third instance, mine.

## ⭐⭐ WHY THE BOUND IS REAL **IN THE ASSEMBLY** AND NOT IN THE STANDALONE STATEMENT

⚠ A size hypothesis of the form `sizeOf σ_c < sizeOf w`, with `w` **universally quantified in the
row**, is **self-satisfying**: the consumer picks `w`, so it constrains nothing (checkpoint 11's
rule — *a bound is free when its index is ∀-quantified inside and the bounded terms are
consumer-supplied*).  ⛔ **That is why the standalone `↔` survives.**

⭐ In the assembly the quantifier flips: `w` and `x` are **fixed by the ambient goal**, and the
induction hypothesis is available at **everything strictly smaller**.  ⇒ the residue is then an
*instance* the IH already covers, and §1 proves the instance really is smaller — **all four
endpoints of the three legs are proper components.**

⇒ ⭐⭐⭐ **The escape is real, and it is the human's standing instruction**: values may appear in
the measure, but not alone — **the derivation structurally first, then the value size,
lexicographically.**  ⛔ Not a numeric measure alone, and ⛔ not the `SubtypeT` derivation measure.
-/

namespace BorrowCheck.BC
namespace PartnerForgetBound

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ## §1 — ⭐⭐⭐ THE MARGIN, AS A TYPE: **all four endpoints are proper components** -/

/-- ⭐⭐⭐ **The whole margin of the joint value-size recursion, in one statement.**

    In `PartnerForget`'s `mutBorrow` row the residual transitivity instance is
    `σ_c ≤ τ_c ≤ τ_p ≤ σ_p`, and **every one of its four endpoints is a strict
    component** of the two values the row is indexed by — `w = .mutBorrow γ σ_p σ_c`
    (the partner's source) and `x = .mutBorrow α τ_p τ_c` (the eliminated endpoint).

    ⇒ ⛔ the instance is **not** an appeal to the goal; it is an appeal to the goal
    **at strictly smaller values**, which a joint recursion carrying transitivity
    under a value-size component supplies from its own induction hypothesis. -/
theorem legs_below (γ α : Option Lifetime) (σ_p σ_c τ_p τ_c : Value) :
    sizeOf σ_c < sizeOf (Value.mutBorrow γ σ_p σ_c) ∧
      sizeOf σ_p < sizeOf (Value.mutBorrow γ σ_p σ_c) ∧
      sizeOf τ_c < sizeOf (Value.mutBorrow α τ_p τ_c) ∧
      sizeOf τ_p < sizeOf (Value.mutBorrow α τ_p τ_c) := by
  simp only [Value.mutBorrow.sizeOf_spec]
  omega

/-! ## §2 — the two statements that must not be conflated -/

/-- Transitivity **below a value bound** — what the row actually needs, and ⛔ what
    `PartnerForgetStep.MutBorrowLegP` is **not**, because there the bound's `n` is
    chosen by the consumer. -/
def TransBelow (D : DeclCtx) (Δ : TyVarCtx) (n : Nat) : Prop :=
  ∀ {Γ : LftCtx} {a b c : Value},
    sizeOf a < n → sizeOf b < n → sizeOf c < n →
    Subtype D Δ Γ a b → Subtype D Δ Γ b c → Subtype D Δ Γ a c

/-- ⭐ `TransAll` gives every `TransBelow`; ⛔ the converse at a **fixed** `n` does
    not, which is precisely the gap between the isolated residue and the row. -/
theorem transBelow_of_transAll (H : BundleGapShape.TransAll D Δ) (n : Nat) :
    TransBelow D Δ n :=
  fun _ _ _ h₀ h₁ => H h₀ h₁

/-- ⚠ …and conversely `TransBelow` **at every `n`** is `TransAll` — ⭐ so the bound
    buys something **only** while `n` is fixed by an ambient induction.  ⛔ That is
    the exact sense in which the row is *"bounded transitivity, not transitivity"*,
    and the exact sense in which it is **not** a refutation. -/
theorem transAll_of_forall_transBelow (H : ∀ n, TransBelow D Δ n) :
    BundleGapShape.TransAll D Δ :=
  fun {_ a b c} h₀ h₁ =>
    H (sizeOf a + sizeOf b + sizeOf c + 1) (by omega) (by omega) (by omega) h₀ h₁

/-! ## §3 — ⛔ WHAT IS STILL OPEN, NAMED

⛔ **The joint recursion is not assembled**, and this module does not assemble it.
What §1 establishes is the **margin** — that the residual instance lies strictly
below the row's own two values — which is the fact a value-size component must
exploit.  ⚠ *"Margin in hand" is a classification, not a proof*, exactly as
*"instrument in hand"* was.

⛔ And the standing obstruction to a **pure** value measure is unchanged and must be
respected by any assembly: `BC/Proofs/Transitivity.lean` records that
`sizeOf a + sizeOf b` is **arithmetically false** at `Subtype-Cons-Adt` and
`Subtype-Adt-Struct`, because substituting into a declared field type grows the
value without bound.  ⇒ ⭐ the value component can pay at `mutBorrow` **only if the
structural component pays at the two ADT-unfolding rules**, and a lexicographic
pair must be shown to descend at *both* — ⛔ **not** at one and hand-waved at the
other.
-/

end PartnerForgetBound
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.PartnerForgetBound.legs_below
#print axioms BorrowCheck.BC.PartnerForgetBound.transBelow_of_transAll
#print axioms BorrowCheck.BC.PartnerForgetBound.transAll_of_forall_transBelow
end Audit
