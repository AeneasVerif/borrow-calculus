/-
  BorrowCheck.BC.Lifetime — Lifetimes, lifetime contexts, and lifetime judgements
-/
module

public import Mathlib.Data.Set.Basic
public import BorrowCheck.DocGen.Attr

@[expose] public section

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

/-- `freeze(Γ)`: `Γ` with all its lifetimes frozen.

    The context a function body is evaluated in by `Eval-Call-Body-Return` and
    `Eval-Call-Body-Stop` (`doc/Proofs/llbca.typ`, § Statement evaluation): the
    caller's lifetimes must outlive the call, so the callee may not end any of
    them. The already-frozen lifetimes are kept frozen, which is what makes
    `Γ ≤ freeze(Γ)` hold without assuming `Γ.frozen ⊆ Γ.live`. -/
@[typst "lfreezeall" [true] false]
def LftCtx.freeze (Γ : LftCtx) : LftCtx :=
  { live := Γ.live
    frozen := Γ.live ∪ Γ.frozen
    constraints := Γ.constraints }

/-- `Γ ⊢ α` — live lifetime. -/
@[typst "jlftlive"]
def LftLive (Γ : LftCtx) (α : Lifetime) : Prop := α ∈ Γ.live

/-- An optional lifetime is *valid* when it is empty or contains a live
    lifetime. Rendered `lft_valid(Γ, α?)`, **not** `Γ ⊢ α?`: the turnstile is
    liveness, which is false at `∅`, whereas `lft_valid(Γ, ∅)` holds. The two
    coincide on concrete lifetimes and differ exactly at `∅`. -/
@[typst "plftvalid"]
def LftLiveOpt (Γ : LftCtx) : Option Lifetime → Prop
  | none => True
  | some α => LftLive Γ α

/-- `K_Γ(α?)`: the lifetime is nonempty and frozen.
    See `doc/Proofs/llbca.typ`, § Local consistency of a binding. -/
def LftFrozenOpt (Γ : LftCtx) : Option Lifetime → Prop
  | none => False
  | some α => α ∈ Γ.frozen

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

/-- Full lifetime-context validity: frozen lifetimes are live, and liveness
    is upward-closed under the derivable lifetime order.
    See `doc/BC/04-lifetimes.typ`, § Valid lifetime contexts. -/
@[typst "plftctxvalid" [true] false]
def LftCtx.Valid (Γ : LftCtx) : Prop :=
  Γ.frozen ⊆ Γ.live ∧
    ∀ α β : Lifetime, LftLive Γ α →
      LftLe Γ (some α) (some β) → LftLive Γ β

/-- `Γ ≤ Γ'`: `Γ'` contains everything `Γ` does — every live lifetime, every
    frozen lifetime and every derivable constraint.

    See `doc/BC/04-lifetimes.typ` (§ Lifetime context inclusion). It is used by
    `Eval-Loop`, which requires the entry context to be included in the loop's
    fixed-point context, and by the borrow-checking condition of
    `doc/BC/15-functions.typ`, which requires the context reached at the return of
    a function to be included back in the context of its signature. -/
@[typst "jlftctxle" [true, true]]
def LftCtx.Le (Γ Γ' : LftCtx) : Prop :=
  (∀ α, LftLive Γ α → LftLive Γ' α) ∧
  (∀ α, α ∈ Γ.frozen → α ∈ Γ'.frozen) ∧
  (∀ α β, LftLe Γ α β → LftLe Γ' α β)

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

end
