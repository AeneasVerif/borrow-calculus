/-
  BorrowCheck.BC.LifetimeFormat — Formatting, notations, and tests for lifetimes
-/
import BorrowCheck.BC.Lifetime
import Mathlib.Data.Set.Basic

namespace BorrowCheck.BC

-- ═══════════════════════════════════════════════════════════════════════════
-- Formatting
-- ═══════════════════════════════════════════════════════════════════════════

instance : Repr Lifetime where
  reprPrec l _ := s!"'{l.name}"

instance : ToString Lifetime where
  toString l := s!"'{l.name}"

instance : ToString LftVar where
  toString
    | .free α => s!"'{α.name}"
    | .bound ⟨d, i⟩ => s!"⟨{d}, {i}⟩"

instance : Repr LftVar where
  reprPrec ℓ _ := toString ℓ

instance : ToString LftConstraint where
  toString c := s!"{c.shorter} ≤ {c.longer}"

instance : Repr LftConstraint where
  reprPrec c _ := toString c

-- ═══════════════════════════════════════════════════════════════════════════
-- Notations
-- ═══════════════════════════════════════════════════════════════════════════

/-- Notation: `Γ ⊢ₗ α ≤ β` (lifetime ordering) -/
scoped notation:50 Γ " ⊢ₗ " α " ≤ " β => LftLe Γ α β

/-- Notation: `Γ ⊢ₗ α ≃ β` -/
scoped notation:50 Γ " ⊢ₗ " α " ≃ " β => LftEq Γ α β

/-- Notation: `Γ ⊢ₗ α ≥ β` -/
scoped notation:50 Γ " ⊢ₗ " α " ≥ " β => LftGe Γ α β

/-- Notation: `Γ ⊢ₗ α †` -/
scoped notation:50 Γ " ⊢ₗ " α " †" => LftDead Γ α

-- ═══════════════════════════════════════════════════════════════════════════
-- Tests
-- ═══════════════════════════════════════════════════════════════════════════

private def la : Lifetime := ⟨"a"⟩
private def lb : Lifetime := ⟨"b"⟩

end BorrowCheck.BC
