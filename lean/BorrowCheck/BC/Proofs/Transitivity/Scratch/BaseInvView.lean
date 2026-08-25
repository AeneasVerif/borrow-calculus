/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.BaseInvView —
  ⭐ **laneQuant — the `base`@invariant viewability frontier.**

  `base (invariant h₀ h₁)` is the last-but-one `HasElemViewQ` residue (with `both`).
  Per `Block1Both` §3, its SHAPE views read the **first half `h₀` alone**
  (`SubtypeVT.asBox? (.invariant h _) = h.asBox?`, `Step/Shapes.lean:215`), so a
  congruence-shaped `h₀` makes the invariant base viewable directly — only the gate
  case needs the `halvesS` marker (already served by
  `Block1Both.base_invariant_{gate,mutLoanRightGate}_hasElemViewQ`).

  This module lands the congruence combiners `h₀` reads box / tuple ⟹
  `HasElemViewQ (base (invariant h₀ h₁))`, reducing the `base`@invariant residue to
  the gate-cross sliver (`h₀` a gate whose opposite half `h₁` is not a matching
  gate) — the same intrinsic residue as `both`.

  ⛔ Nothing here edits any off-limits module.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace BaseInvView

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}

/-- ⭐ `base`@invariant with a **box**-shaped first half is viewed (disjunct 1). -/
theorem base_invariant_box_hasElemViewQ
    (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a)
    (hnr : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.invariant h₀ h₁)).isRefl? = none)
    (hb : (SubtypeVT.invariant (D := D) (Δ := Δ) (Γ := Γ) h₀ h₁).asBox?.isSome = true) :
    Gen.HasElemViewQ (Gen.base (SubtypeVT.invariant h₀ h₁)) hnr := by
  refine Or.inl (Or.inl ?_)
  refine Gen.asBoxB?_isSome_of_asBoxF? _ hnr (Gen.asBoxF?_isSome_of_asBox? _ hnr ?_)
  simp only [Gen.asBox?]
  cases hx : SubtypeVT.asBox? (SubtypeVT.invariant (D := D) (Δ := Δ) (Γ := Γ) h₀ h₁) with
  | none => rw [hx] at hb; exact absurd hb (by simp)
  | some w => rfl

/-- ⭐ `base`@invariant with a **tuple**-shaped first half is viewed (disjunct 2). -/
theorem base_invariant_tuple_hasElemViewQ
    (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a)
    (hnr : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.invariant h₀ h₁)).isRefl? = none)
    (ht : (SubtypeVT.invariant (D := D) (Δ := Δ) (Γ := Γ) h₀ h₁).asTuple?.isSome = true) :
    Gen.HasElemViewQ (Gen.base (SubtypeVT.invariant h₀ h₁)) hnr := by
  refine Or.inl (Or.inr (Or.inl ?_))
  refine Gen.asTupleB?_isSome_of_asTupleF? _ hnr (Gen.asTupleF?_isSome_of_asTuple? _ hnr ?_)
  simp only [Gen.asTuple?]
  cases hx : SubtypeVT.asTuple? (SubtypeVT.invariant (D := D) (Δ := Δ) (Γ := Γ) h₀ h₁) with
  | none => rw [hx] at ht; exact absurd ht (by simp)
  | some w => rfl

/-- ⭐ `base`@invariant with a **mutLoan** first half (⚠ the invariant reader
    `SubtypeVT.descMutLoan?` cases BOTH halves — so `h₀` AND `h₁` must be `mutLoan`,
    which the invariant relationship forces) is viewed (disjunct 4). -/
theorem base_invariant_mutLoan_hasElemViewQ
    (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a)
    (hnr : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.invariant h₀ h₁)).isRefl? = none)
    (hm : (SubtypeVT.invariant (D := D) (Δ := Δ) (Γ := Γ) h₀ h₁).descMutLoan?.isSome = true) :
    Gen.HasElemViewQ (Gen.base (SubtypeVT.invariant h₀ h₁)) hnr := by
  refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
  refine Gen.asMutLoanB?_isSome_of_F _ (Gen.asMutLoanF?_isSome_of_blk _ ?_)
  simp only [Gen.asMutLoanBlk?, Gen.asMutLoan?]
  cases hx : SubtypeVT.descMutLoan? (SubtypeVT.invariant (D := D) (Δ := Δ) (Γ := Γ) h₀ h₁) with
  | none => rw [hx] at hm; exact absurd hm (by simp)
  | some w => simp

/-- ⭐ `base`@invariant with a **shrLoan** first half (both halves, `descShrLoan?`)
    is viewed (disjunct 5). -/
theorem base_invariant_shrLoan_hasElemViewQ
    (h₀ : SubtypeT D Δ Γ a b) (h₁ : SubtypeT D Δ Γ b a)
    (hnr : (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (SubtypeVT.invariant h₀ h₁)).isRefl? = none)
    (hm : (SubtypeVT.invariant (D := D) (Δ := Δ) (Γ := Γ) h₀ h₁).descShrLoan?.isSome = true) :
    Gen.HasElemViewQ (Gen.base (SubtypeVT.invariant h₀ h₁)) hnr := by
  refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
  refine Gen.asShrLoanB?_isSome_of_F _ (Gen.asShrLoanF?_isSome_of_blk _ ?_)
  simp only [Gen.asShrLoanBlk?, Gen.asShrLoan?]
  cases hx : SubtypeVT.descShrLoan? (SubtypeVT.invariant (D := D) (Δ := Δ) (Γ := Γ) h₀ h₁) with
  | none => rw [hx] at hm; exact absurd hm (by simp)
  | some w => simp

end BaseInvView
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.BaseInvView.base_invariant_box_hasElemViewQ
#print axioms BorrowCheck.BC.BaseInvView.base_invariant_tuple_hasElemViewQ
#print axioms BorrowCheck.BC.BaseInvView.base_invariant_mutLoan_hasElemViewQ
#print axioms BorrowCheck.BC.BaseInvView.base_invariant_shrLoan_hasElemViewQ
end Audit
