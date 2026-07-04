/-
  BorrowCheck.BC.LifetimeFormat — Formatting, notations, and tests for lifetimes
-/
import BorrowCheck.BC.Lifetime

namespace BorrowCheck.BC

-- ═══════════════════════════════════════════════════════════════════════════
-- Formatting
-- ═══════════════════════════════════════════════════════════════════════════

instance : Repr Lifetime where
  reprPrec l _ := s!"'{l.name}"

instance : ToString Lifetime where
  toString l := s!"'{l.name}"

instance : ToString LftConstraint where
  toString c := s!"{c.longer} ≤ {c.shorter}"

instance : Repr LftConstraint where
  reprPrec c _ := toString c

instance : ToString LftCtx where
  toString ctx :=
    let parts := #[]
    let parts := ctx.live.foldl (init := parts) fun acc l => acc.push s!"{l}"
    let parts := ctx.dead.foldl (init := parts) fun acc l => acc.push s!"{l}†"
    let parts := ctx.constraints.foldl (init := parts) fun acc c => acc.push s!"{c}"
    "{" ++ ", ".intercalate parts.toList ++ "}"

instance : Repr LftCtx where
  reprPrec ctx _ := toString ctx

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

/--
info: {'a}
-/
#guard_msgs in #eval LftCtx.mk [la] [] []

/--
info: {'a, 'b†, 'a ≤ 'b}
-/
#guard_msgs in #eval LftCtx.mk [la] [lb] [la.le lb]

/--
info: {}
-/
#guard_msgs in #eval LftCtx.empty

-- Example proof: reflexivity
example : LftLe (LftCtx.mk [la] [] []) la la :=
  .refl la

-- Example proof: assumption
example : LftLe (LftCtx.mk [la, lb] [] [la.le lb]) la lb :=
  .assum la lb (List.Mem.head _)

-- Example proof: dead lifetime
example : LftDead (LftCtx.mk [] [la] []) la :=
  .mem la (List.Mem.head _)

end BorrowCheck.BC
