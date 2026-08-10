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

/-- A stored lifetime constraint `α ≤ β` between non-empty lifetimes. -/
structure LftConstraint where
  shorter : Lifetime
  longer : Lifetime
  deriving DecidableEq, Inhabited

/-- Build a constraint `α ≤ β` (α shorter, β longer). -/
def Lifetime.le (α β : Lifetime) : LftConstraint :=
  { shorter := α, longer := β }

/-- Build a constraint `α ≥ β`, i.e., `β ≤ α`. -/
def Lifetime.ge (α β : Lifetime) : LftConstraint :=
  { shorter := β, longer := α }

/-- A lifetime context Γ: live lifetimes, frozen lifetimes, and optional-lifetime constraints. -/
structure LftCtx where
  live : Set Lifetime
  /-- The frozen lifetimes are a subset of the live lifetimes -/
  frozen : Set Lifetime
  constraints : Set LftConstraint

/-- The empty lifetime context. -/
def LftCtx.empty : LftCtx := ⟨∅, ∅, ∅⟩

/-- `Γ ⊢ α` — live lifetime. -/
@[typst "jlftlive"]
def LftLive (Γ : LftCtx) (α : Lifetime) : Prop := α ∈ Γ.live

/-- An optional lifetime is live when it is empty or contains a live lifetime. -/
@[typst "jlftlive"]
def LftLiveOpt (Γ : LftCtx) : Option Lifetime → Prop
  | none => True
  | some α => LftLive Γ α

-- ═══════════════════════════════════════════════════════════════════════════
-- Lifetime constraint judgement: Γ ⊢ α ≤ β
-- ═══════════════════════════════════════════════════════════════════════════

mutual

  /-- `Γ ⊢ α? ≤ β?` — optional-lifetime constraint judgement. -/
  @[rules "Lifetime constraint rules", "Lft", typst "jlftle"]
  inductive LftLe : LftCtx → Option Lifetime → Option Lifetime → Prop where
    /-- Lft-Refl -/
    | refl : ∀ {Γ : LftCtx} {α β : Option Lifetime},
        α = β →
        LftLe Γ α β
    /-- Lft-Assum -/
    | assum : ∀ {Γ : LftCtx} {α β : Lifetime},
        ⟨α, β⟩ ∈ Γ.constraints →
        LftLe Γ (some α) (some β)
    /-- Lft-Trans -/
    | trans : ∀ {Γ : LftCtx} {α β γ : Option Lifetime},
        LftLe Γ α β →
        LftLe Γ β γ →
        LftLe Γ α γ
    /-- Lft-Dead-Le -/
    | deadLe : ∀ {Γ : LftCtx} {α β : Option Lifetime},
        LftDead Γ α →
        LftLe Γ α β

  /-- `Γ ⊢ dead(α?)` — the optional lifetime α? is dead. -/
  @[rules "Dead lifetime rules", "Lft", typst "jlftdead"]
  inductive LftDead : LftCtx → Option Lifetime → Prop where
    /-- Lft-Dead -/
    | mem : ∀ {Γ : LftCtx} {α : Lifetime},
        ¬ LftLive Γ α →
        LftDead Γ (some α)
    /-- Lft-Empty-Dead -/
    | empty : ∀ {Γ : LftCtx},
        LftDead Γ none
    /-- Lft-Le-Dead -/
    | leDead : ∀ {Γ : LftCtx} {α β : Option Lifetime},
        LftDead Γ α →
        LftLe Γ β α →
        LftDead Γ β

end

/-- `Γ ⊢ α? = β?` — lifetime equality. -/
@[typst "jlftEq" [true, true, true]]
def LftEq (Γ : LftCtx) (α β : Option Lifetime) : Prop :=
  LftLe Γ α β ∧ LftLe Γ β α

/-- `Γ ⊢ α? ≥ β?` is syntactic sugar for `Γ ⊢ β? ≤ α?`. -/
@[typst "jlftge"]
abbrev LftGe (Γ : LftCtx) (α β : Option Lifetime) : Prop := LftLe Γ β α

def Lifetime.isFrozen (Γ : LftCtx) (α : Lifetime) : Prop := α ∈ Γ.frozen

def LftCtx.frozenOnly (Γ : LftCtx) : LftCtx :=
  { live := Γ.frozen
    frozen := Γ.frozen
    constraints := { c |
      c.shorter ∈ Γ.frozen ∧
      c.longer ∈ Γ.frozen ∧
      LftLe Γ (some c.shorter) (some c.longer) } }

/-! ### DocGen annotations -/
attribute [typst "lconstr"] LftConstraint.mk
attribute [docRule "Refl"] LftLe.refl
attribute [docRule "Assum"] LftLe.assum
attribute [docRule "Trans"] LftLe.trans
attribute [docRule "Dead-Le"] LftLe.deadLe
attribute [docRule "Dead"] LftDead.mem
attribute [docRule "Empty-Dead"] LftDead.empty
attribute [docRule "Le-Dead"] LftDead.leDead

end BorrowCheck.BC
