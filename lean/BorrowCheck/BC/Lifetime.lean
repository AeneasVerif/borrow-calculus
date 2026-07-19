/-
  BorrowCheck.BC.Lifetime — Lifetimes, lifetime contexts, and lifetime judgements
-/
import Mathlib.Data.Set.Basic
import BorrowCheck.DocGen.Attr

namespace BorrowCheck.BC

/-- A lifetime variable, represented by a name. -/
structure Lifetime where
  name : String
  deriving DecidableEq, Inhabited, Hashable

/-- The static lifetime -/
def Lifetime.static : Lifetime := ⟨ "static" ⟩

def Lifetime.isStatic (α : Lifetime) : Bool := α.name = "static"

/-- A lifetime constraint: `α ≤ β` means α is shorter than β (β outlives α). -/
structure LftConstraint where
  shorter : Lifetime
  longer : Lifetime
  deriving DecidableEq, Inhabited

/-- Build a constraint `α ≤ β` (α shorter, β longer). -/
def Lifetime.le (α β : Lifetime) : LftConstraint := { shorter := α, longer := β }

/-- Build a constraint `α ≥ β`, i.e., `β ≤ α` (β shorter, α longer). -/
def Lifetime.ge (α β : Lifetime) : LftConstraint := { shorter := β, longer := α }

/-- A lifetime context Γ: live lifetimes, dead lifetimes, frozen lifetimes, and constraints. -/
structure LftCtx where
  live : Set Lifetime
  /-- The frozen lifetimes are a subset of the live lifetimes -/
  frozen : Set Lifetime
  constraints : Set LftConstraint

/-- The empty lifetime context. -/
def LftCtx.empty : LftCtx := ⟨∅, ∅, ∅⟩

/-- `Γ ⊢ α` — live lifetime. -/
def LftLive (Γ : LftCtx) (α : Lifetime) : Prop := α ∈ Γ.live

-- ═══════════════════════════════════════════════════════════════════════════
-- Lifetime constraint judgement: Γ ⊢ α ≤ β
-- ═══════════════════════════════════════════════════════════════════════════

/-- `Γ ⊢ α ≤ β` — lifetime constraint judgement (α outlives β). -/
@[rules "Lifetime constraint rules", "Lft"]
inductive LftLe : LftCtx → Lifetime → Lifetime → Prop where
  /-- Lft-Refl: `Γ ⊢ α ≤ α` -/
  | refl : ∀ {Γ : LftCtx} {α β : Lifetime},
      α = β →
      LftLe Γ α β
  /-- Lft-Assum: `(α ≤ β) ∈ Γ → Γ ⊢ α ≤ β` -/
  | assum : ∀ {Γ : LftCtx} {α β : Lifetime},
      ⟨α, β⟩ ∈ Γ.constraints →
      LftLe Γ α β
  /-- Lft-Trans: `Γ ⊢ α ≤ β → Γ ⊢ β ≤ γ → Γ ⊢ α ≤ γ` -/
  | trans : ∀ {Γ : LftCtx} {α β γ : Lifetime},
      LftLe Γ α β →
      LftLe Γ β γ →
      LftLe Γ α γ
  /-- Lft-Dead-Le: `α† ∈ Γ → Γ ⊢ α† ≤ β` -/
  | deadLe : ∀ {Γ : LftCtx} {α β : Lifetime},
      ¬ LftLive Γ α →
      LftLe Γ α β

/-- `Γ ⊢ α = β` — lifetime equality (α ≤ β ∧ β ≤ α). -/
def LftEq (Γ : LftCtx) (α β : Lifetime) : Prop :=
  LftLe Γ α β ∧ LftLe Γ β α

/-- `Γ ⊢ α ≥ β` is syntactic sugar for `Γ ⊢ β ≤ α`. -/
abbrev LftGe (Γ : LftCtx) (α β : Lifetime) : Prop := LftLe Γ β α

-- ═══════════════════════════════════════════════════════════════════════════
-- Dead lifetime judgement: Γ ⊢ α†
-- ═══════════════════════════════════════════════════════════════════════════

/-- `Γ ⊢ α†` — the lifetime α is dead. -/
@[rules "Dead lifetime rules", "Lft"]
inductive LftDead : LftCtx → Lifetime → Prop where
  /-- Lft-Dead: `α† ∈ Γ → Γ ⊢ α†` -/
  | mem : ∀ {Γ : LftCtx} {α : Lifetime},
      ¬ LftLive Γ α →
      LftDead Γ α
  /-- Lft-Le-Dead: `Γ ⊢ α† → Γ ⊢ β ≤ α → Γ ⊢ β†` -/
  | leDead : ∀ {Γ : LftCtx} {α β : Lifetime},
      LftDead Γ α →
      LftLe Γ β α →
      LftDead Γ β

def Lifetime.isFrozen (Γ : LftCtx) (α : Lifetime) : Prop := α ∈ Γ.frozen

end BorrowCheck.BC
