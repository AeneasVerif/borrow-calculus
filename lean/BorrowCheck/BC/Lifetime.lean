/-
  BorrowCheck.BC.Lifetime — Lifetimes, lifetime contexts, and lifetime judgements
-/
import Mathlib.Data.Set.Basic

namespace BorrowCheck.BC

/-- A lifetime variable, represented by a name. -/
structure Lifetime where
  name : String
  deriving DecidableEq, Inhabited, Hashable

/-- The static lifetime -/
def Lifetime.static : Lifetime := ⟨ "static" ⟩

def Lifetime.isStatic (l : Lifetime) : Bool := l.name = "static"

/-- A lifetime constraint: `α ≤ β` means α is shorter than β (β outlives α). -/
structure LftConstraint where
  shorter : Lifetime
  longer : Lifetime
  deriving DecidableEq, Inhabited

/-- Build a constraint `α ≤ β` (α shorter, β longer). -/
def Lifetime.le (a b : Lifetime) : LftConstraint := { shorter := a, longer := b }

/-- Build a constraint `α ≥ β`, i.e., `β ≤ α` (β shorter, α longer). -/
def Lifetime.ge (a b : Lifetime) : LftConstraint := { shorter := b, longer := a }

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
inductive LftLe : LftCtx → Lifetime → Lifetime → Prop where
  /-- Lft-Refl: `Γ ⊢ α ≤ α` -/
  | refl : ∀ {ctx : LftCtx} {α β : Lifetime},
      α = β →
      LftLe ctx α β
  /-- Lft-Assum: `(α ≤ β) ∈ Γ → Γ ⊢ α ≤ β` -/
  | assum : ∀ {ctx : LftCtx} {α β : Lifetime},
      ⟨α, β⟩ ∈ ctx.constraints →
      LftLe ctx α β
  /-- Lft-Trans: `Γ ⊢ α ≤ β → Γ ⊢ β ≤ γ → Γ ⊢ α ≤ γ` -/
  | trans : ∀ {ctx : LftCtx} {α β γ : Lifetime},
      LftLe ctx α γ →
      LftLe ctx γ β →
      LftLe ctx α β
  /-- Lft-Dead-Le: `α† ∈ Γ → Γ ⊢ α† ≤ β` -/
  | deadLe : ∀ {ctx : LftCtx} {α β : Lifetime},
      ¬ LftLive ctx α →
      LftLe ctx α β

/-- `Γ ⊢ α = β` — lifetime equality (α ≤ β ∧ β ≤ α). -/
def LftEq (ctx : LftCtx) (α β : Lifetime) : Prop :=
  LftLe ctx α β ∧ LftLe ctx β α

/-- `Γ ⊢ α ≥ β` is syntactic sugar for `Γ ⊢ β ≤ α`. -/
abbrev LftGe (ctx : LftCtx) (α β : Lifetime) : Prop := LftLe ctx β α

-- ═══════════════════════════════════════════════════════════════════════════
-- Dead lifetime judgement: Γ ⊢ α†
-- ═══════════════════════════════════════════════════════════════════════════

/-- `Γ ⊢ α†` — the lifetime α is dead. -/
inductive LftDead : LftCtx → Lifetime → Prop where
  /-- Lft-Dead: `α† ∈ Γ → Γ ⊢ α†` -/
  | mem : ∀ {ctx : LftCtx} {α : Lifetime},
      ¬ LftLive ctx α →
      LftDead ctx α
  /-- Lft-Le-Dead: `Γ ⊢ α† → Γ ⊢ β ≤ α → Γ ⊢ β†` -/
  | leDead : ∀ {ctx : LftCtx} {α β : Lifetime},
      LftDead ctx β →
      LftLe ctx α β →
      LftDead ctx α

def Lifetime.isFrozen (ctx : LftCtx) (l : Lifetime) : Prop := l ∈ ctx.frozen

end BorrowCheck.BC
