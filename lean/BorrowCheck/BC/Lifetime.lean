/-
  BorrowCheck.BC.Lifetime — Lifetimes, lifetime contexts and lifetime judgements

  See `doc/BC/01-grammar.typ` and `doc/BC/04-lifetimes.typ`.
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Prod
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-- A lifetime -/
structure Lifetime where
  name : String
  deriving DecidableEq, Inhabited, Hashable

/-- A bound lifetime `⟨d, i⟩`: the `i`-th lifetime bound by the `d`-th enclosing
    function-pointer binder, counting from the innermost one and starting at 0
    (de Bruijn indices). See `doc/BC/04-lifetimes.typ`, § Bound lifetimes. -/
structure BoundLft where
  /-- The de Bruijn index of the binder (0 = innermost enclosing binder). -/
  dbId : Nat
  /-- The index of the lifetime among those bound by that binder. -/
  varId : Nat
  deriving DecidableEq, Inhabited, Hashable

/-- A lifetime variable: either a free lifetime `α` (a lifetime of the lifetime
    context) or a bound lifetime `⟨d, i⟩` (`ℓ` in the grammar of
    `doc/BC/01-grammar.typ`). -/
inductive LftVar where
  | free (α : Lifetime)
  | bound (b : BoundLft)
  deriving DecidableEq, Inhabited, Hashable

instance : Coe Lifetime LftVar := ⟨LftVar.free⟩

/-- An optional free lifetime seen as an optional lifetime variable: the
    coercion `Option Lifetime → Option LftVar`. -/
@[coe] def LftVar.ofOpt (α : Option Lifetime) : Option LftVar := α.map LftVar.free

instance : Coe (Option Lifetime) (Option LftVar) := ⟨LftVar.ofOpt⟩

/-- The optional free lifetime denoted by an optional lifetime variable.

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

/-- A constraint `ℓ^? ≤ ℓ'^?` between optional (free or bound) lifetimes, as
    recorded in a function-pointer type (`C` in `doc/BC/01-grammar.typ`). -/
structure LftVarConstraint where
  shorter : Option LftVar
  longer : Option LftVar
  deriving DecidableEq, Inhabited

/-- A lifetime constraint `α? ≤ β?` between optional *free* lifetimes: the
    constraints `C` of `Γ ∪ {βs, C}`, `Γ ⊢ C` and `end_Γ(C)`, which the reference
    only defines on optional free lifetimes (`doc/BC/01-grammar.typ`,
    ⚠ Convention). The constraints of a function-pointer type are
    `LftVarConstraint`s: the rules state that the opened constraints are the
    coercion (`LftOptConstraint.toVar`) of constraints `C_o` between optional
    free lifetimes (`open(βs, C) = ↑C_o`) and use `C_o`, and convert them back
    before closing the binder (`LftOptConstraint.close`). -/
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
    optional free lifetimes (`LftVar.toFree?` on both of its lifetimes): only
    exact when its lifetimes are not bound (`LftVarConstraint.Closed`). -/
def LftVarConstraint.toFree (c : LftVarConstraint) : LftOptConstraint :=
  ⟨LftVar.toFree? c.shorter, LftVar.toFree? c.longer⟩

/-- A stored lifetime constraint `α ≤ β` between non-empty lifetimes. -/
structure LftConstraint where
  shorter : Lifetime
  longer : Lifetime
  deriving DecidableEq, Inhabited

@[simp, grind =]
theorem LftConstraint.mem_endpointPairs (shorter longer : Finset Lifetime)
    (c : LftConstraint) :
    c ∈ (shorter.product longer).image (fun (α, β) => (⟨α, β⟩ : LftConstraint)) ↔
      c.shorter ∈ shorter ∧ c.longer ∈ longer := by
  cases c
  simp

/-- A lifetime context Γ: frozen lifetimes and the lifetimes of every stored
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

/-- `α ∈ Γ`: the free lifetime `α` is a live lifetime of `Γ` (`Γ ∪ {α}` adds
    `α` to the live lifetimes, and `α ∈ Γ` implies `Γ ∪ {α} = Γ`,
    `doc/BC/04-lifetimes.typ`). As the frozen lifetimes and the lifetimes of
    the constraints of `Γ` are live, `α ∉ Γ` means that `α` does not occur in
    `Γ` at all. -/
instance : Membership Lifetime LftCtx where
  mem Γ α := α ∈ Γ.live

/-- The empty lifetime context. -/
@[typst "sym.emptyset"]
def LftCtx.empty : LftCtx :=
  { live := ∅
    frozen := ∅
    constraints := ∅
    frozenLive := by grind
    liveValid := by grind }

/-! ### Lifetime judgements (`doc/BC/04-lifetimes.typ`)

The reference introduces the lifetime constraint judgement `Γ ⊢ α? ≤ β?` before
the deadness judgement `Γ ⊢ dead(α?)`; `LftDead` is declared first here because
the rule Lft-Dead-Le of `LftLe` uses it. -/

/-- `Γ ⊢ dead(α?)`: a free lifetime is absent from `Γ.live`, or the lifetime is
    empty. -/
@[rules "Dead lifetime rules", "Lft", typst "jlftdead"]
inductive LftDead (Γ : LftCtx) (α₀ : Option Lifetime) : Prop where
  /-- Lft-Dead -/
  | dead : ∀ {α : Lifetime},
      α₀ = some α →
      α ∉ Γ.live →
      LftDead Γ α₀
  /-- Lft-Empty-Dead -/
  | emptyDead :
      α₀ = none →
      LftDead Γ α₀

noncomputable instance (Γ : LftCtx) (α : Option Lifetime) :
    Decidable (LftDead Γ α) := Classical.propDecidable _

/-- `Γ ⊢ α? ≤ β?` — optional-lifetime constraint judgement. -/
@[rules "Lifetime constraint rules", "Lft", typst "jlftle"]
inductive LftLe (Γ : LftCtx) : Option Lifetime → Option Lifetime → Prop where
  /-- Lft-Refl -/
  | refl : ∀ {α : Option Lifetime},
      LftLe Γ α α
  /-- Lft-Assum -/
  | assum : ∀ {α β : Lifetime},
      ⟨α, β⟩ ∈ Γ.constraints →
      LftLe Γ (some α) (some β)
  /-- Lft-Trans -/
  | trans : ∀ {α β γ : Option Lifetime},
      LftLe Γ α β →
      LftLe Γ β γ →
      LftLe Γ α γ
  /-- Lft-Dead-Le -/
  | deadLe : ∀ {α β : Option Lifetime},
      LftDead Γ α →
      LftLe Γ α β

/-- `Γ ⊢ α? = β?` — lifetime equality. -/
@[typst "jlftEq" [true, true, true]]
def LftEq (Γ : LftCtx) (α β : Option Lifetime) : Prop :=
  LftLe Γ α β ∧ LftLe Γ β α

/-- `Γ ⊢ α? ≥ β?` is syntactic sugar for `Γ ⊢ β? ≤ α?`. -/
@[typst "jlftge"]
abbrev LftGe (Γ : LftCtx) (α β : Option Lifetime) : Prop := LftLe Γ β α

/-- `Γ ⊢ α` — live lifetime. -/
@[typst "jlftlive", grind =]
def LftLive (Γ : LftCtx) (α : Lifetime) : Prop := α ∈ Γ.live

/-- `Γ ⊢ α?`: liveness of an optional lifetime; unlike `LftValid`, the empty
    lifetime is not live (`doc/BC/04-lifetimes.typ`, *Definition (liveness)*). -/
@[typst "jlftlive", grind =]
def LftLiveOpt (Γ : LftCtx) : Option Lifetime → Prop
  | none => False
  | some α => α ∈ Γ.live

/-- `lft_valid(Γ, α?) ::= (α? = ∅) ∨ Γ ⊢ α?`: an optional lifetime is *valid*
    when it is empty or live (`doc/BC/04-lifetimes.typ`, *Definition (valid
    lifetimes)*). Rendered `lft_valid(Γ, α?)`, **not** `Γ ⊢ α?`: the turnstile is
    liveness, which is false at `∅`, whereas `lft_valid(Γ, ∅)` holds. -/
@[typst "plftvalid", grind =]
def LftValid (Γ : LftCtx) (α : Option Lifetime) : Prop :=
  α = none ∨ LftLiveOpt Γ α

/-- `Γ ⊢ frozen(α)`: the free lifetime `α` is frozen in `Γ`
    (`doc/BC/12-reorganization.typ`, *Definition (no_outlive_frozen)*). -/
@[typst "jlftfrozen", grind =]
def LftFrozen (Γ : LftCtx) (α : Lifetime) : Prop := α ∈ Γ.frozen

/-- `Γ ⊢ C`: every constraint `α? ≤ β?` of the list `C` holds in `Γ`. -/
@[typst "lftsatisfies" [true, true] false]
def LftCtx.SatisfiesList (Γ : LftCtx) (C : List LftOptConstraint) : Prop :=
  ∀ c ∈ C, LftLe Γ c.shorter c.longer

open Classical in
/-- Kill all derivable predecessors of `Α` in the live and frozen sets,
    removing every constraint one of whose lifetimes is killed. All tests use `Γ`. -/
@[typst "lkillset" [true, true] false]
noncomputable def LftCtx.kill (Γ : LftCtx) (Α : Finset Lifetime) : LftCtx :=
  { live := Γ.live.filter (fun β => ¬ ∃ α ∈ Α, LftLe Γ (some β) (some α))
    frozen := Γ.frozen.filter (fun β => ¬ ∃ α ∈ Α,
      LftLe Γ (some β) (some α))
    constraints := Γ.constraints.filter (fun c => ¬ ∃ γ ∈ Α,
      LftLe Γ (some c.shorter) (some γ) ∨
      LftLe Γ (some c.longer) (some γ))
    frozenLive := by grind
    liveValid := by grind }

/-- `kill(Γ, α?)`: `Γ` for `∅`, and `kill(Γ, {α})` for a non-empty `α`. -/
@[typst "lkill" [true, true] false]
noncomputable def LftCtx.killOpt (Γ : LftCtx) : Option Lifetime → LftCtx
  | none => Γ
  | some α => Γ.kill {α}

/-- Remove a lifetime and every constraint mentioning it from `Γ` (unlike
    `LftCtx.kill`, this does not remove lifetimes shorter than `α`,
    `doc/BC/04-lifetimes.typ`, § Removing a lifetime). -/
@[typst "lremove" [true, true] false]
def LftCtx.remove (Γ : LftCtx) (α : Lifetime) : LftCtx :=
  { live := Γ.live.erase α
    frozen := Γ.frozen.erase α
    constraints := Γ.constraints.filter (fun c => c.shorter ≠ α ∧ c.longer ≠ α)
    frozenLive := by grind
    liveValid := by grind }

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
  (∀ α β : Lifetime, LftLe Γ (some α) (some β) → LftLe Γ' (some α) (some β))

/-! ### Bound lifetimes and function-pointer binders (`doc/BC/04-lifetimes.typ`) -/

/-- Shift a lifetime variable when going under a function-pointer binder: the
    bound lifetimes `⟨d, i⟩` with `d ≥ c` become `⟨d + 1, i⟩`. Used by the
    capture-avoiding substitution `Ty.subst` (`Subst.shift`), which only
    replaces free lifetimes and type variables. -/
def LftVar.shift (c : Nat) : LftVar → LftVar
  | .free α => .free α
  | .bound ⟨d, i⟩ => if c ≤ d then .bound ⟨d + 1, i⟩ else .bound ⟨d, i⟩

/-- `open(βs, α)`: open a lifetime variable: replace the lifetimes `⟨k, i⟩` bound
    by the binder `k` (by default `0`, for a lifetime variable occurring directly
    under the binder) by the optional free lifetimes `βs[i]`. An out-of-range
    `⟨k, i⟩` is left unchanged (it does not occur in a locally closed type). -/
@[typst "topen" [true, true, true] false]
def LftVar.open (βs : List (Option Lifetime)) (k : Nat := 0) : LftVar → Option LftVar
  | .free α => some (.free α)
  | .bound ⟨d, i⟩ =>
      if d = k then
        match βs[i]? with
        | some β => LftVar.ofOpt β
        | none => some (.bound ⟨d, i⟩)
      else some (.bound ⟨d, i⟩)

/-- Close a lifetime variable at the binder `k` (the dual of `LftVar.open`):
    the free lifetime `βs[i]` becomes the bound lifetime `⟨k, i⟩`; the other
    lifetimes are left unchanged. -/
def LftVar.close (βs : List Lifetime) (k : Nat := 0) : LftVar → LftVar
  | .free α =>
      match βs.idxOf? α with
      | some i => .bound ⟨k, i⟩
      | none => .free α
  | .bound b => .bound b

/-- `open(βs, α)` seen as an optional free lifetime (`LftVar.toFree?`): the
    lifetime arguments of a function-pointer creation, opened. The rules using it
    require the opened lifetime to be live, which rules out a lifetime which
    remains bound after opening (it is mapped to `∅`, which is not live). -/
@[typst "topen" [true, true] false]
def LftVar.openFree (βs : List (Option Lifetime)) (α : LftVar) : Option Lifetime :=
  LftVar.toFree? (LftVar.open βs 0 α)

/-- `open(βs, αs)` seen as optional free lifetimes (see `LftVar.openFree`). -/
@[typst "topen" [true, true] false]
def LftVar.openFreeList (βs : List (Option Lifetime)) (αs : List LftVar) :
    List (Option Lifetime) :=
  αs.map (LftVar.openFree βs)

/-- `lifetimes(αs)`: the free lifetimes of a list of lifetime variables. -/
@[typst "plfts" [true] false]
def LftVar.lifetimesOf (αs : List LftVar) : Finset Lifetime :=
  (αs.filterMap (fun α => LftVar.toFree? (some α))).toFinset

/-- Map the free part of an optional lifetime variable (including `∅`),
    leaving a bound lifetime unchanged. -/
def LftVar.mapFree (g : Option Lifetime → Option Lifetime) : Option LftVar → Option LftVar
  | some (.bound b) => some (.bound b)
  | some (.free α) => LftVar.ofOpt (g (some α))
  | none => LftVar.ofOpt (g none)

/-- Rename the free lifetime of a lifetime variable, leaving a bound lifetime
    unchanged. -/
def LftVar.rename (f : Lifetime → Lifetime) : LftVar → LftVar
  | .free α => .free (f α)
  | .bound b => .bound b

/-- The free lifetimes of an optional lifetime variable. -/
def LftVar.freeLifetimes (α : Option LftVar) : Finset Lifetime :=
  (LftVar.toFree? α).toList.toFinset

/-- `closed_in(A, ℓ^?)`: a bound lifetime `⟨d, i⟩` refers to an existing binder
    `d`, of arity greater than `i`, given the arities `A` of the enclosing
    binders (innermost first) (`doc/BC/04-lifetimes.typ`, § Bound lifetimes). -/
@[typst "pclosedin" [true, true] false]
def LftVar.ClosedIn (A : List Nat) : Option LftVar → Prop
  | some (.free _) => True
  | none => True
  | some (.bound ⟨d, i⟩) => ∃ _ : d < A.length, i < A[d]

/-- `closed(α?) ::= closed_in([], α?)`: the optional lifetime is not bound. -/
@[typst "pclosed" [true] false]
def LftVar.Closed (α : Option LftVar) : Prop := LftVar.ClosedIn [] α

/-- `lifetimes(C)`: the free lifetimes occurring in the constraints `C`. -/
@[typst "plfts" [true] false]
def LftVarConstraint.lifetimes (C : List LftVarConstraint) : Finset Lifetime :=
  C.foldl (fun acc c =>
    acc ∪ LftVar.freeLifetimes c.shorter ∪ LftVar.freeLifetimes c.longer) ∅

/-- Shift the bound lifetimes of the constraints `C` (see `LftVar.shift`). -/
def LftVarConstraint.shift (c : Nat) (C : List LftVarConstraint) :
    List LftVarConstraint :=
  C.map (fun γ => ⟨γ.shorter.map (LftVar.shift c), γ.longer.map (LftVar.shift c)⟩)

/-- `close(βs, C)`: close the free lifetimes `βs` of the constraints `C` at the
    binder `k` (by default `0`) (see `LftVar.close`). -/
@[typst "tclose" [true, true, true] false]
def LftVarConstraint.close (βs : List Lifetime) (k : Nat := 0)
    (C : List LftVarConstraint) : List LftVarConstraint :=
  C.map (fun γ =>
    ⟨γ.shorter.map (LftVar.close βs k), γ.longer.map (LftVar.close βs k)⟩)

/-- `open(βs, C)`: open the constraints `C` at the binder `k` (by default `0`,
    the constraints of a function pointer) (see `LftVar.open`). -/
@[typst "topen" [true, true, true] false]
def LftVarConstraint.open (βs : List (Option Lifetime)) (k : Nat := 0)
    (C : List LftVarConstraint) : List LftVarConstraint :=
  C.map (fun γ =>
    ⟨γ.shorter.bind (LftVar.open βs k), γ.longer.bind (LftVar.open βs k)⟩)

/-- Map the free lifetimes of the constraints `C`, leaving the bound lifetimes
    unchanged. -/
def LftVarConstraint.mapFree (g : Option Lifetime → Option Lifetime)
    (C : List LftVarConstraint) : List LftVarConstraint :=
  C.map (fun γ => ⟨LftVar.mapFree g γ.shorter, LftVar.mapFree g γ.longer⟩)

/-- `lifetimes(Γ) ::= Γ.live ∪ Γ.frozen` (`doc/BC/04-lifetimes.typ`,
    § Bound lifetimes). -/
@[typst "plfts" [true] false]
def LftCtx.lifetimes (Γ : LftCtx) : Finset Lifetime :=
  Γ.live ∪ Γ.frozen

/-- `fresh(n, βs, X) ::= βs.length = n ∧ nodup(βs) ∧ {βs} ∩ X = ∅`: `βs` are `n`
    pairwise distinct lifetimes which do not occur in `X`
    (`doc/BC/04-lifetimes.typ`, § Bound lifetimes, *Freshness*). -/
@[typst "pfreshv" [true, true, true] false]
def Fresh (n : Nat) (βs : List Lifetime) (X : Finset Lifetime) : Prop :=
  βs.length = n ∧ βs.Nodup ∧ βs.toFinset ∩ X = ∅

open Classical in
/-- `Γ ∪ {βs, C}`: extend `Γ` with the fresh lifetimes `βs` opening a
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
  Γ₁.kill (Γ₁.live.filter (fun γ =>
    ∃ c ∈ C, c.shorter = some γ ∧ LftDead Γ₁ c.longer))

/-- `Γ ∪ C`: extend `Γ` with the constraints `C` only, i.e. `Γ ∪ {[], C}`
    (`LftCtx.extend` with no lifetime). Used by `Reorg-Forget-MutableBorrow`
    (`doc/BC/12-reorganization.typ`). -/
@[typst "lextendc" [true, true] false]
noncomputable def LftCtx.extendConstraints (Γ : LftCtx) (C : Finset LftConstraint) : LftCtx :=
  Γ.extend [] (C.toList.map (fun c => (⟨some c.shorter, some c.longer⟩ : LftOptConstraint)))

/-- `Γ ∪ {βs} ::= Γ ∪ {βs, {}}`: extend `Γ` with the live lifetimes `βs`
    (`doc/BC/04-lifetimes.typ`, § Bound lifetimes). -/
@[typst "laddlivev" [true, true] false]
noncomputable def LftCtx.addLives (Γ : LftCtx) (βs : List Lifetime) : LftCtx :=
  Γ.extend βs []

/-! ### DocGen annotations -/
attribute [typst "lbound" [true, true] false] BoundLft.mk
attribute [typst "lconstr"] LftConstraint.mk
attribute [typst "lconstr"] LftVarConstraint.mk
attribute [typst "lconstr"] LftOptConstraint.mk
attribute [docRule "Refl"] LftLe.refl
attribute [docRule "Assum"] LftLe.assum
attribute [docRule "Trans"] LftLe.trans
attribute [docRule "Dead-Le"] LftLe.deadLe
attribute [docRule "Dead"] LftDead.dead
attribute [docRule "Empty-Dead"] LftDead.emptyDead

end BorrowCheck.BC

end
