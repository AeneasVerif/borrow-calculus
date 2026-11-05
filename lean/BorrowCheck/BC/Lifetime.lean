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

/-- A bound lifetime `⟨d, i⟩`: the `i`-th lifetime bound by the `d`-th enclosing
    function-pointer binder, counting from the innermost one and starting at 0
    (de Bruijn indices). See `doc/BC/04-lifetimes.typ`, § Bound lifetimes. -/
structure BoundLft where
  /-- The de Bruijn index of the binder (0 = innermost enclosing binder). -/
  dbId : Nat
  /-- The index of the lifetime among those bound by that binder. -/
  varId : Nat
  deriving DecidableEq, Inhabited, Hashable

attribute [typst "lbound" [true, true] false] BoundLft.mk

/-- A lifetime occurring in a type: either a free lifetime `α` (a lifetime of
    the lifetime context) or a bound lifetime `⟨d, i⟩` (`ℓ` in the grammar of
    `doc/BC/01-grammar.typ`). -/
inductive LftVar where
  | free (α : Lifetime)
  | bound (b : BoundLft)
  deriving DecidableEq, Inhabited, Hashable

instance : Coe Lifetime LftVar := ⟨LftVar.free⟩

/-- An optional free lifetime seen as an optional lifetime of a type: the
    coercion `Option Lifetime → Option LftVar`. -/
@[coe] def LftVar.ofOpt (α : Option Lifetime) : Option LftVar := α.map LftVar.free

instance : Coe (Option Lifetime) (Option LftVar) := ⟨LftVar.ofOpt⟩

/-- The optional free lifetime denoted by an optional lifetime of a type.

    In the reference, outside the grammar and the syntax of function-pointer
    creation, the notation `α?` designates an optional *free* lifetime, bound
    lifetimes being written explicitly `⟨d, i⟩` (or `ℓ?`)
    (`doc/BC/01-grammar.typ`, ⚠ Convention): the judgements and definitions
    written with `α?` only cover free lifetimes. This conversion is how a
    definition traversing a type applies them to the lifetimes stored in the
    type: it is only exact on a lifetime which is not
    bound (`LftVar.Closed`), and the definitions using it either require that
    (`LftVar.Closed α ∧ …`) or document why the value it gives a bound lifetime
    (`∅`) is harmless. -/
@[typst "lftfree" [true] false]
def LftVar.toFree? : Option LftVar → Option Lifetime
  | some (.free α) => some α
  | _ => none

/-- Shift a lifetime of a type when going under a function-pointer binder: the
    bound lifetimes `⟨d, i⟩` with `d ≥ c` become `⟨d + 1, i⟩`. Used by the
    capture-avoiding substitutions (`Value.subst`, `Value.substDecl`), which only
    replace free lifetimes and type variables. -/
def LftVar.shift (c : Nat) : LftVar → LftVar
  | .free α => .free α
  | .bound ⟨d, i⟩ => if c ≤ d then .bound ⟨d + 1, i⟩ else .bound ⟨d, i⟩

/-- Open a lifetime of a type: replace the lifetimes `⟨k, i⟩` bound by the binder
    `k` by the optional free lifetimes `βs[i]`. An out-of-range `⟨k, i⟩` is left
    unchanged (it does not occur in a locally closed type). -/
def LftVar.openLft (k : Nat) (βs : List (Option Lifetime)) : LftVar → Option LftVar
  | .free α => some (.free α)
  | .bound ⟨d, i⟩ =>
      if d = k then
        match βs[i]? with
        | some β => LftVar.ofOpt β
        | none => some (.bound ⟨d, i⟩)
      else some (.bound ⟨d, i⟩)

/-- Close a lifetime of a type at the binder `k` (the dual of `LftVar.openLft`):
    the free lifetime `βs[i]` becomes the bound lifetime `⟨k, i⟩`; the other
    lifetimes are left unchanged. -/
def LftVar.closeLft (k : Nat) (βs : List Lifetime) : LftVar → LftVar
  | .free α =>
      match βs.idxOf? α with
      | some i => .bound ⟨k, i⟩
      | none => .free α
  | .bound b => .bound b

/-- `open(β?⃗, α)`: open a lifetime variable occurring directly under the binder
    (see `LftVar.openLft`). -/
@[typst "topen" [true, true] false]
def LftVar.openBody (βs : List (Option Lifetime)) (α : LftVar) : Option LftVar :=
  LftVar.openLft 0 βs α

/-- `open(β?⃗, α)` seen as an optional free lifetime (`LftVar.toFree?`): the
    lifetime arguments of a function-pointer creation, opened. The rules using it
    require the opened lifetime to be live, which rules out a lifetime which
    remains bound after opening (it is mapped to `∅`, which is not live). -/
@[typst "topen" [true, true] false]
def LftVar.openFree (βs : List (Option Lifetime)) (α : LftVar) : Option Lifetime :=
  LftVar.toFree? (LftVar.openBody βs α)

/-- `open(β?⃗, α⃗)` seen as optional free lifetimes (see `LftVar.openFree`). -/
@[typst "topen" [true, true] false]
def LftVar.openFreeList (βs : List (Option Lifetime)) (αs : List LftVar) :
    List (Option Lifetime) :=
  αs.map (LftVar.openFree βs)

/-- `lifetimes(α⃗)`: the free lifetimes of a list of lifetime variables. -/
@[typst "plfts" [true] false]
def LftVar.lifetimesOf (αs : List LftVar) : Finset Lifetime :=
  (αs.filterMap (fun α => LftVar.toFree? (some α))).toFinset

/-- Map the free part of an optional lifetime of a type (including `∅`),
    leaving a bound lifetime unchanged. -/
def LftVar.mapFree (g : Option Lifetime → Option Lifetime) : Option LftVar → Option LftVar
  | some (.bound b) => some (.bound b)
  | some (.free α) => LftVar.ofOpt (g (some α))
  | none => LftVar.ofOpt (g none)

/-- Rename the free lifetime of a lifetime of a type, leaving a bound lifetime
    unchanged. -/
def LftVar.rename (f : Lifetime → Lifetime) : LftVar → LftVar
  | .free α => .free (f α)
  | .bound b => .bound b

/-- The free lifetimes of an optional lifetime of a type. -/
def LftVar.freeLifetimes (α : Option LftVar) : Finset Lifetime :=
  (LftVar.toFree? α).toList.toFinset

/-- `closed_in(A, ℓ^?)`: a bound lifetime `⟨d, i⟩` refers to an existing binder
    `d`, of arity greater than `i`, given the arities `A` of the enclosing
    binders (innermost first) (`doc/BC/04-lifetimes.typ`, § Bound lifetimes). -/
@[typst "pclosedin" [true, true] false]
def LftVar.ClosedIn (A : List Nat) : Option LftVar → Prop
  | some (.bound ⟨d, i⟩) =>
      match A[d]? with
      | some m => i < m
      | none => False
  | _ => True

/-- `closed(α?) ::= closed_in([], α?)`: the optional lifetime is not bound. -/
@[typst "pclosed" [true] false]
def LftVar.Closed (α : Option LftVar) : Prop := LftVar.ClosedIn [] α

/-- A constraint `ℓ^? ≤ ℓ'^?` between optional (free or bound) lifetimes, as
    recorded in a function-pointer type (`C` in `doc/BC/01-grammar.typ`). -/
structure LftVarConstraint where
  shorter : Option LftVar
  longer : Option LftVar
  deriving DecidableEq, Inhabited

/-- `lifetimes(C)`: the free lifetimes occurring in the constraints `C`. -/
@[typst "plfts" [true] false]
def LftVarConstraint.lifetimes (C : List LftVarConstraint) : Finset Lifetime :=
  C.foldl (fun acc c =>
    acc ∪ LftVar.freeLifetimes c.shorter ∪ LftVar.freeLifetimes c.longer) ∅

/-- Shift the bound lifetimes of the constraints `C` (see `LftVar.shift`). -/
def LftVarConstraint.shift (c : Nat) (C : List LftVarConstraint) :
    List LftVarConstraint :=
  C.map (fun γ => ⟨γ.shorter.map (LftVar.shift c), γ.longer.map (LftVar.shift c)⟩)

/-- Close the constraints `C` at the binder `k` (see `LftVar.closeLft`). -/
def LftVarConstraint.closeLft (k : Nat) (βs : List Lifetime)
    (C : List LftVarConstraint) : List LftVarConstraint :=
  C.map (fun γ =>
    ⟨γ.shorter.map (LftVar.closeLft k βs), γ.longer.map (LftVar.closeLft k βs)⟩)

/-- Open the constraints `C` at the binder `k` (see `LftVar.openLft`). -/
def LftVarConstraint.openLft (k : Nat) (βs : List (Option Lifetime))
    (C : List LftVarConstraint) : List LftVarConstraint :=
  C.map (fun γ =>
    ⟨γ.shorter.bind (LftVar.openLft k βs), γ.longer.bind (LftVar.openLft k βs)⟩)

/-- Map the free lifetimes of the constraints `C`, leaving the bound lifetimes
    unchanged. -/
def LftVarConstraint.mapFree (g : Option Lifetime → Option Lifetime)
    (C : List LftVarConstraint) : List LftVarConstraint :=
  C.map (fun γ => ⟨LftVar.mapFree g γ.shorter, LftVar.mapFree g γ.longer⟩)

/-- A lifetime constraint `α? ≤ β?` between optional *free* lifetimes: the
    constraints `C` of `Γ ∪ {β⃗, C}`, `Γ ⊢ C` and `end_Γ(C)`, which the reference
    only defines on optional free lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention). The constraints of a function-pointer type are
    `LftVarConstraint`s: the rules convert them after opening the binder
    (`LftVarConstraint.openFree`), and back before closing it
    (`LftOptConstraint.closeBody`). -/
structure LftOptConstraint where
  shorter : Option Lifetime
  longer : Option Lifetime
  deriving DecidableEq, Inhabited

/-- A constraint between optional free lifetimes, seen as a constraint of a
    function-pointer type. -/
@[coe] def LftOptConstraint.toVar (c : LftOptConstraint) : LftVarConstraint :=
  ⟨LftVar.ofOpt c.shorter, LftVar.ofOpt c.longer⟩

instance : Coe LftOptConstraint LftVarConstraint := ⟨LftOptConstraint.toVar⟩

/-- A constraint of a function-pointer type, seen as a constraint between
    optional free lifetimes (`LftVar.toFree?` on both endpoints): only exact
    when the endpoints are not bound (`LftVarConstraint.Closed`). -/
def LftVarConstraint.toFree (c : LftVarConstraint) : LftOptConstraint :=
  ⟨LftVar.toFree? c.shorter, LftVar.toFree? c.longer⟩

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
@[typst "sym.emptyset"]
def LftCtx.empty : LftCtx :=
  { live := ∅
    frozen := ∅
    constraints := ∅
    frozenLive := by grind
    liveValid := by grind }

/-- `lifetimes(C)`: the lifetimes occurring in stored constraints. -/
@[typst "plfts" [true] false]
def LftConstraint.lifetimes (C : Finset LftConstraint) : Finset Lifetime :=
  C.image LftConstraint.shorter ∪ C.image LftConstraint.longer

/-- `lifetimes(Γ) ::= Γ.live ∪ Γ.frozen ∪ lifetimes(Γ.constraints)`
    (`doc/BC/04-lifetimes.typ`, § Bound lifetimes, *Lifetimes of a type*). -/
@[typst "plfts" [true] false]
def LftCtx.lifetimes (Γ : LftCtx) : Finset Lifetime :=
  Γ.live ∪ Γ.frozen ∪ LftConstraint.lifetimes Γ.constraints

/-- `fresh(n, β⃗, X) ::= |β⃗| = n ∧ nodup(β⃗) ∧ {β⃗} ∩ X = ∅`: `β⃗` are `n` pairwise
    distinct lifetimes which do not occur in `X`
    (`doc/BC/04-lifetimes.typ`, § Bound lifetimes, *Freshness*). -/
@[typst "pfreshv" [true, true, true] false]
def Fresh (n : Nat) (βs : List Lifetime) (X : Finset Lifetime) : Prop :=
  βs.length = n ∧ βs.Nodup ∧ βs.toFinset ∩ X = ∅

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

/-- `Γ` extended with the lifetimes `βs`, both live and frozen. Used to open the
    binder of a function pointer when checking that the lifetimes of a type are
    frozen (`LLBCA.BCValueAllFrozenDeep`): the bound lifetimes are instantiated
    with frozen lifetimes when the pointer is called. -/
def LftCtx.addFrozen (Γ : LftCtx) (βs : List Lifetime) : LftCtx :=
  { live := Γ.live ∪ βs.toFinset
    frozen := Γ.frozen ∪ βs.toFinset
    constraints := Γ.constraints
    frozenLive := by
      intro α hα
      rcases Finset.mem_union.mp hα with h | h
      · exact Finset.mem_union_left _ (Γ.frozenLive h)
      · exact Finset.mem_union_right _ h
    liveValid := by
      intro c hc
      exact ⟨Finset.mem_union_left _ (Γ.liveValid c hc).1,
        Finset.mem_union_left _ (Γ.liveValid c hc).2⟩ }

/-- `Γ ⊢ α` — live lifetime. -/
@[typst "jlftlive", grind =]
def LftLive (Γ : LftCtx) (α : Lifetime) : Prop := α ∈ Γ.live

/-- Genuine optional liveness: unlike `LftLiveOpt`, the empty lifetime is not
    live (`doc/BC/04-lifetimes.typ`). -/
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

/-- `Γ ⊢ C`: every constraint `α? ≤ β?` of the list `C` holds in `Γ`. -/
@[typst "lftsatisfies" [true, true] false]
def LftCtx.SatisfiesList (Γ : LftCtx) (C : List LftOptConstraint) : Prop :=
  ∀ c ∈ C, LftLe Γ c.shorter c.longer

open Classical in
/-- `end_Γ(α?) ::= if Γ ⊢ dead(α?) then ∅ else α?`
    (`doc/BC/12-reorganization.typ`, *Definition (end on lifetimes and
    constraints)*). -/
@[typst "pendc" [true, true] false]
noncomputable def LftCtx.endLft (Γ : LftCtx) (α : Option Lifetime) : Option Lifetime :=
  if LftDead Γ α then none else α

/-- `end_Γ(C) ::= {end_Γ(α?) ≤ end_Γ(β?) | (α? ≤ β?) ∈ C}`: replace the dead
    lifetimes of the constraints `C` by `∅`. The resulting trivial constraints
    `∅ ≤ β?` are kept, so that ending lifetimes does not otherwise modify the
    types (`doc/BC/12-reorganization.typ`, *Definition (end on lifetimes and
    constraints)*). -/
@[typst "pendc" [true, true] false]
noncomputable def endConstraints (Γ : LftCtx) (C : List LftOptConstraint) :
    List LftOptConstraint :=
  C.map (fun c => (⟨Γ.endLft c.shorter, Γ.endLft c.longer⟩ : LftOptConstraint))

def Lifetime.isFrozen (Γ : LftCtx) (α : Lifetime) : Prop := α ∈ Γ.frozen

/-- `Γ ≤ Γ'`: `Γ'` contains everything `Γ` does — every live lifetime, every
    frozen lifetime and every derivable constraint.

    See `doc/BC/04-lifetimes.typ` (§ Lifetime context inclusion). It is used by
    `Eval-Loop`, which requires the entry context to be included in the loop's
    fixed-point context, and by the borrow-checking condition of
    `doc/BC/16-functions.typ`, which requires the context reached at the return of
    a function to be included back in the context of its signature. -/
@[typst "jlftctxle" [true, true]]
def LftCtx.Le (Γ Γ' : LftCtx) : Prop :=
  (∀ α, LftLive Γ α → LftLive Γ' α) ∧
  (∀ α, α ∈ Γ.frozen → α ∈ Γ'.frozen) ∧
  (∀ α β, LftLe Γ α β → LftLe Γ' α β)

open Classical in
/-- Kill all derivable predecessors of `Alpha` in the live and frozen sets,
    removing every constraint with a killed endpoint. All tests use `Γ`. -/
@[typst "lkillset" [true, true] false]
noncomputable def LftCtx.killSet (Γ : LftCtx) (Alpha : Finset Lifetime) : LftCtx :=
  { live := Γ.live.filter (fun β => ¬ ∃ α ∈ Alpha, LftLe Γ (some β) (some α))
    frozen := Γ.frozen.filter (fun β => ¬ ∃ α ∈ Alpha,
      LftLe Γ (some β) (some α))
    constraints := Γ.constraints.filter (fun c => ¬ ∃ γ ∈ Alpha,
      LftLe Γ (some c.shorter) (some γ) ∨
      LftLe Γ (some c.longer) (some γ))
    frozenLive := by grind
    liveValid := by grind }

/-- `kill(Γ, α?)`: `kill(Γ, {α})` for a non-empty `α`, and `Γ` for `∅`. -/
@[typst "lkill" [true, true] false]
noncomputable def LftCtx.kill (Γ : LftCtx) : Option Lifetime → LftCtx
  | some α => Γ.killSet {α}
  | none => Γ

open Classical in
/-- `Γ ∪ {β⃗, C}`: extend `Γ` with the fresh lifetimes `β⃗` opening a
    function-pointer binder, together with the (opened) constraints `C`
    (`doc/BC/04-lifetimes.typ`, § Bound lifetimes, *Extending a lifetime
    context*). The constraints `γ ≤ γ'` of `C` between live lifetimes are added,
    and every live `γ` constrained by `γ ≤ γ'^?` with `γ'^?` dead is killed. The
    constraints are between optional free lifetimes (`γ ≤ γ'^?` in the
    reference, `doc/BC/01-grammar.typ`, ⚠ Convention). -/
@[typst "lextend" [true, true, true] false]
noncomputable def LftCtx.extend (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftOptConstraint) : LftCtx :=
  let live₁ := Γ.live ∪ βs.toFinset
  let added : Finset LftConstraint :=
    (C.filterMap (fun c =>
      match c.shorter, c.longer with
      | some γ, some γ' => some (⟨γ, γ'⟩ : LftConstraint)
      | _, _ => none)).toFinset.filter (fun c => c.shorter ∈ live₁ ∧ c.longer ∈ live₁)
  let Γ₁ : LftCtx :=
    { live := live₁
      frozen := Γ.frozen
      constraints := Γ.constraints ∪ added
      frozenLive := by
        intro α hα
        exact Finset.mem_union_left _ (Γ.frozenLive hα)
      liveValid := by
        intro c hc
        rcases Finset.mem_union.mp hc with hc | hc
        · exact ⟨Finset.mem_union_left _ (Γ.liveValid c hc).1,
            Finset.mem_union_left _ (Γ.liveValid c hc).2⟩
        · exact (Finset.mem_filter.mp hc).2 }
  Γ₁.killSet (Γ₁.live.filter (fun γ =>
    ∃ c ∈ C, c.shorter = some γ ∧ LftDead Γ₁ c.longer))

/-- `Γ ∪ C`: extend `Γ` with the constraints `C` only, i.e. `Γ ∪ {[], C}`
    (`LftCtx.extend` with no lifetime). Used by `Reorg-Forget-MutableBorrow`
    (`doc/BC/12-reorganization.typ`). -/
@[typst "lextendc" [true, true] false]
noncomputable def LftCtx.extendConstraints (Γ : LftCtx) (C : Finset LftConstraint) : LftCtx :=
  Γ.extend [] (C.toList.map (fun c => (⟨some c.shorter, some c.longer⟩ : LftOptConstraint)))

/-- `Γ ∪ {γ} ∪ {γ ≤ α | α ∈ Γ.live}`: `Γ` extended with a fresh live lifetime `γ`
    placed below every live lifetime of `Γ` (the context `Γ'` of Subtype-FnPtr,
    `doc/BC/06-subtyping.typ`). -/
@[typst "lfreshbelow" [true, true] false]
def LftCtx.freshBelow (Γ : LftCtx) (γ : Lifetime) : LftCtx where
  live := insert γ Γ.live
  frozen := Γ.frozen
  constraints := Γ.constraints ∪ Γ.live.image (fun l => (⟨γ, l⟩ : LftConstraint))
  frozenLive := fun _ hα => Finset.mem_insert_of_mem (Γ.frozenLive hα)
  liveValid := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ⟨Finset.mem_insert_of_mem (Γ.liveValid c hc).1,
        Finset.mem_insert_of_mem (Γ.liveValid c hc).2⟩
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hl⟩

/-- `Γ ∪ {β⃗} ::= Γ ∪ {β⃗, {}}`: extend `Γ` with the live lifetimes `β⃗`
    (`doc/BC/04-lifetimes.typ`, § Bound lifetimes). -/
@[typst "laddlivev" [true, true] false]
noncomputable def LftCtx.addLives (Γ : LftCtx) (βs : List Lifetime) : LftCtx :=
  Γ.extend βs []

/-! ### DocGen annotations -/
attribute [typst "lconstr"] LftConstraint.mk
attribute [typst "lconstr"] LftVarConstraint.mk
attribute [typst "lconstr"] LftOptConstraint.mk
attribute [typst "lbound"] BoundLft.mk
attribute [docRule "Refl"] LftLe.refl
attribute [docRule "Assum"] LftLe.assum
attribute [docRule "Trans"] LftLe.trans
attribute [docRule "Dead-Le"] LftLe.deadLe
attribute [docRule "Dead"] LftDead.mem
attribute [docRule "Empty-Dead"] LftDead.empty

end BorrowCheck.BC

end
