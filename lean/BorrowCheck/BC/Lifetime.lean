/-
  BorrowCheck.BC.Lifetime — Lifetimes, lifetime contexts, and lifetime judgements
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Prod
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

@[simp, grind =]
theorem LftConstraint.mem_endpointPairs (shorter longer : Finset Lifetime)
    (c : LftConstraint) :
    c ∈ (shorter.product longer).image (fun (α, β) => (⟨α, β⟩ : LftConstraint)) ↔
      c.shorter ∈ shorter ∧ c.longer ∈ longer := by
  cases c
  simp

/-- Constraints with endpoints in a finite support form a finite set. -/
theorem LftConstraint.finite_of_endpoints (lifetimes : Finset Lifetime)
    (constraints : Set LftConstraint)
    (hvalid : ∀ c ∈ constraints,
      c.shorter ∈ lifetimes ∧ c.longer ∈ lifetimes) : constraints.Finite := by
  apply ((lifetimes.product lifetimes).image
    (fun (α, β) => (⟨α, β⟩ : LftConstraint))).finite_toSet.subset
  intro c hc
  exact (LftConstraint.mem_endpointPairs lifetimes lifetimes c).mpr (hvalid c hc)

/-- Convert supported declaration constraints exactly, without filtering away
    any stored constraint. The endpoint certificate supplies finiteness. -/
noncomputable def LftConstraint.toFinset (lifetimes : Finset Lifetime)
    (constraints : Set LftConstraint)
    (hvalid : ∀ c ∈ constraints,
      c.shorter ∈ lifetimes ∧ c.longer ∈ lifetimes := by grind) :
    Finset LftConstraint :=
  (LftConstraint.finite_of_endpoints lifetimes constraints hvalid).toFinset

@[grind =]
theorem LftConstraint.mem_toFinset (lifetimes : Finset Lifetime)
    (constraints : Set LftConstraint)
    (hvalid : ∀ c ∈ constraints,
      c.shorter ∈ lifetimes ∧ c.longer ∈ lifetimes) (c : LftConstraint) :
    c ∈ LftConstraint.toFinset lifetimes constraints hvalid ↔ c ∈ constraints :=
  Set.Finite.mem_toFinset _

/-- A lifetime context Γ: frozen lifetimes and both endpoints of every stored
    constraint are live. -/
structure LftCtx where
  live : Finset Lifetime
  frozen : Finset Lifetime
  constraints : Finset LftConstraint
  frozenLive : frozen ⊆ live
  liveValid : ∀ c ∈ constraints, c.shorter ∈ live ∧ c.longer ∈ live

attribute [grind =] Set.subset_def
attribute [grind →] LftCtx.liveValid

@[grind →]
theorem LftCtx.frozen_mem_live (Γ : LftCtx) {α : Lifetime}
    (hα : α ∈ Γ.frozen) : α ∈ Γ.live :=
  Γ.frozenLive hα

/-- The empty lifetime context. -/
def LftCtx.empty : LftCtx :=
  { live := ∅
    frozen := ∅
    constraints := ∅
    frozenLive := by grind
    liveValid := by grind }

/-- `freeze(Γ)`: `Γ` with all its lifetimes frozen.

    The context a function body is evaluated in by `Eval-Call-Body-Return` and
    `Eval-Call-Body-Stop` (`doc/Proofs/llbca.typ`, § Statement evaluation): the
    caller's lifetimes must outlive the call, so the callee may not end any of
    them. The already-frozen lifetimes are kept frozen, as in the reference. -/
@[typst "lfreezeall" [true] false]
def LftCtx.freeze (Γ : LftCtx) : LftCtx :=
  { live := Γ.live
    frozen := Γ.live ∪ Γ.frozen
    constraints := Γ.constraints
    frozenLive := by grind
    liveValid := Γ.liveValid }

/-- `Γ ⊢ α` — live lifetime. -/
@[typst "jlftlive", grind =]
def LftLive (Γ : LftCtx) (α : Lifetime) : Prop := α ∈ Γ.live

/-- Genuine optional liveness: unlike `LftLiveOpt`, the empty lifetime is not
    live. This is the positive premise of the surviving ending branches. -/
@[typst "jlftlive", grind =]
def LftLiveNonempty (Γ : LftCtx) : Option Lifetime → Prop
  | none => False
  | some α => LftLive Γ α

/-- An optional lifetime is *valid* when it is empty or contains a live
    lifetime. Rendered `lft_valid(Γ, α?)`, **not** `Γ ⊢ α?`: the turnstile is
    liveness, which is false at `∅`, whereas `lft_valid(Γ, ∅)` holds. The two
    coincide on concrete lifetimes and differ exactly at `∅`. -/
@[typst "plftvalid", grind =]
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

/-- `Γ ⊢ dead(α?)`: a concrete lifetime is absent from `live`, or it is empty.
    These two cases are independent of the lifetime order. -/
@[rules "Dead lifetime rules", "Lft", typst "jlftdead"]
inductive LftDead : LftCtx → Option Lifetime → Prop where
  /-- Lft-Dead -/
  | mem : ∀ {Γ : LftCtx} {α : Lifetime},
      α ∉ Γ.live →
      LftDead Γ (some α)
  /-- Lft-Empty-Dead -/
  | empty : ∀ {Γ : LftCtx},
      LftDead Γ none

noncomputable instance (Γ : LftCtx) (α : Option Lifetime) :
    Decidable (LftDead Γ α) := Classical.propDecidable _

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

/-- Derived Lft-Le-Dead, not a primitive deadness rule. -/
@[grind →]
theorem LftDead.leDead {Γ : LftCtx} {α β : Option Lifetime}
    (hdead : LftDead Γ α) (hle : LftLe Γ β α) : LftDead Γ β := by
  induction hle with
  | refl heq => exact heq ▸ hdead
  | assum hc =>
      cases hdead with
      | mem hn => exact False.elim (hn (Γ.liveValid _ hc).2)
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁ (ih₂ hdead)
  | deadLe hd => exact hd

open Classical in
/-- The frozen context `Γ_fr`: retain every derivable ordering between frozen
    lifetimes. See `doc/Proofs/llbca.typ`, § Local consistency of a binding. -/
noncomputable def LftCtx.frozenOnly (Γ : LftCtx) : LftCtx :=
  { live := Γ.frozen
    frozen := Γ.frozen
    constraints :=
      ((Γ.frozen.product Γ.frozen).image (fun (α, β) => (⟨α, β⟩ : LftConstraint))).filter
        (fun c => LftLe Γ (some c.shorter) (some c.longer))
    frozenLive := by grind
    liveValid := by grind only [Finset.mem_filter, LftConstraint.mem_endpointPairs] }

/-- `Γ ⊢ α? = β?` — lifetime equality. -/
@[typst "jlftEq" [true, true, true]]
def LftEq (Γ : LftCtx) (α β : Option Lifetime) : Prop :=
  LftLe Γ α β ∧ LftLe Γ β α

@[rules_ext LftLe "Lft" 3, docRule "Eq"]
theorem lftEqRule
    {Γ : LftCtx} {α β : Option Lifetime}
    (hleft : LftLe Γ α β)
    (hright : LftLe Γ β α) :
    LftEq Γ α β :=
  ⟨hleft, hright⟩

/-- `Γ ⊢ α? ≥ β?` is syntactic sugar for `Γ ⊢ β? ≤ α?`. -/
@[typst "jlftge"]
abbrev LftGe (Γ : LftCtx) (α β : Option Lifetime) : Prop := LftLe Γ β α

def Lifetime.isFrozen (Γ : LftCtx) (α : Lifetime) : Prop := α ∈ Γ.frozen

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

end BorrowCheck.BC

end
