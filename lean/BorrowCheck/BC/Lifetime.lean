/-
  BorrowCheck.BC.Lifetime — Lifetimes, lifetime contexts, and lifetime judgements
-/
namespace BorrowCheck.BC

/-- A lifetime variable, represented by a name. -/
structure Lifetime where
  name : String
  deriving DecidableEq, Inhabited, Hashable

/-- A lifetime constraint: `α ≤ β` means α outlives β (α lives at least as long as β). -/
structure LftConstraint where
  longer : Lifetime
  shorter : Lifetime
  deriving DecidableEq, Inhabited

/-- Build a constraint `α ≤ β`. -/
def Lifetime.le (a b : Lifetime) : LftConstraint := ⟨a, b⟩

/-- Build a constraint `α ≥ β`, i.e., `β ≤ α`. -/
def Lifetime.ge (a b : Lifetime) : LftConstraint := ⟨b, a⟩

/-- A lifetime context Γ: live lifetimes, dead lifetimes, and constraints. -/
structure LftCtx where
  live : List Lifetime
  dead : List Lifetime
  constraints : List LftConstraint
  deriving Inhabited

/-- The empty lifetime context. -/
def LftCtx.empty : LftCtx := ⟨[], [], []⟩

-- ═══════════════════════════════════════════════════════════════════════════
-- Lifetime constraint judgement: Γ ⊢ α ≤ β
-- ═══════════════════════════════════════════════════════════════════════════

/-- `Γ ⊢ α ≤ β` — lifetime constraint judgement (α outlives β). -/
inductive LftLe : LftCtx → Lifetime → Lifetime → Prop where
  /-- Lft-Refl: `Γ ⊢ α ≤ α` -/
  | refl (α : Lifetime) :
      LftLe ctx α α
  /-- Lft-Assum: `(α ≤ β) ∈ Γ → Γ ⊢ α ≤ β` -/
  | assum (α β : Lifetime) (h : ⟨α, β⟩ ∈ ctx.constraints) :
      LftLe ctx α β
  /-- Lft-Trans: `Γ ⊢ α ≤ β → Γ ⊢ β ≤ γ → Γ ⊢ α ≤ γ` -/
  | trans (α β γ : Lifetime) :
      LftLe ctx α β → LftLe ctx β γ → LftLe ctx α γ
  /-- Lft-Dead-Le: `α† ∈ Γ → Γ ⊢ α† ≤ β` -/
  | deadLe (α β : Lifetime) (h : α ∈ ctx.dead) :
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
  | mem (α : Lifetime) (h : α ∈ ctx.dead) :
      LftDead ctx α
  /-- Lft-Le-Dead: `Γ ⊢ α† → Γ ⊢ β ≤ α → Γ ⊢ β†` -/
  | leDead (α β : Lifetime) :
      LftDead ctx α → LftLe ctx β α → LftDead ctx β

end BorrowCheck.BC
