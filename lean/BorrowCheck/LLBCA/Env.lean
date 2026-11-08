/-
  LLBC^α grammar definitions
-/
module

public import BorrowCheck.LLBC.Env
public import BorrowCheck.BC.Rvalue
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.LLBCA.TypeVariable
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.LLBCA

abbrev Lifetime := BC.Lifetime
abbrev LoanId := LLBC.LoanId
abbrev Binder := BC.Binder

abbrev SymbolId := BC.SymbolId

/-- A concrete literal with its BC transparency annotation. -/
structure Literal where
  transparent : Bool
  lit : BC.Literal.Val
  deriving DecidableEq, Inhabited

/-- Place projections (reused from BC): `deref`, `.1`, `.2`. LLBC^α operands, rvalues, and
    statements share BC's surface syntax; only the *values* differ. -/
abbrev Projs := BC.Projs

/-- The header `(α?⃗, θ₀)` of a folded ADT value: its lifetime arguments and its pinned
    initial header `θ₀`, the BC type `T<α⃗₀, τ⃗₀>` at which the value was folded. -/
abbrev AdtHeader : Type := List (Option Lifetime) × BC.Value

/-- LLBC^α values, including concrete symbolic literals and conditional views. -/
inductive Value where
  | lit : Option (SymbolId × Bool) → Literal → Value
  | var : String → Value → Value
  | tuple : List Value → Value
  /-- Mutable loan `ML vis ℓ α₀ α τ_f τs`: a base future type and its successive
      subtype views. `vis` records whether the loan is *visible*, i.e. whether BC
      sees it as a mutable loan at all; a hidden loan must have a dead current
      lifetime, which confines hidden loans to reorganization. -/
  | mutLoan : Bool → LoanId → Lifetime → Lifetime → BC.Value → List BC.Value → Value
  /-- Mutable borrow `MB ℓ α₀ α? τ_(p,0) (τ_p | v_cur)`: `τ_(p,0)` is the immutable
      initial promised view agreed with the loan at creation, `τ_p` the current
      promise. -/
  | mutBorrow : LoanId → Lifetime → Option Lifetime → BC.Value → BC.Value → Value → Value
  /-- Dead mutable borrow `DMB α? τ_(p,0) τ_(c,0) (τ_p | τ_c)`: `τ_(p,0)` and
      `τ_(c,0)` are the pinned initial promise/current views, unchanged by
      subtyping. -/
  | deadMutBorrow :
      Option Lifetime → BC.Value → BC.Value → BC.Value → BC.Value → Value
  /-- Cyclic mutable loan `CML vis ℓ Α_c α? τ_f τs`: the loan half of a *cyclic*
      pair, produced by `ReorgEnd-MutableBorrow-Cyclic` when a mutable loan sits
      inside its own mutable borrow. It stores no value: the value that belongs
      here is the content of the matching cyclic mutable borrow, which place
      evaluation reaches through `PlaceProj-CyclicMutableLoan`. Unlike `ML` it
      carries no initial lifetime (the borrow has ended) and its current
      lifetime is optional. The set `Α_c`, shared with the matching cyclic
      mutable borrow, records lifetimes of shared loans enclosing the cycle:
      the content of the cycle is checked under `Α_c` rather than under `∅`. -/
  | cyclicMutLoan :
      Bool → LoanId → BC.LftSet → Option Lifetime → BC.Value → List BC.Value → Value
  /-- Cyclic mutable borrow `CMB ℓ Α_c α? τ_(p,0) τ_(c,0) (τ_p | τ_c) v_cur`: the
      borrow half of a cyclic pair. It is exactly a dead mutable borrow that
      still holds its value: it stores an optional (always dead) lifetime, its
      pinned initial promise/current views `τ_(p,0)` and `τ_(c,0)`, and its exact BC
      promise/current types, and **BC sees only the latter** — the retained LLBCα
      value `v_cur` is hidden from BC. The path judgements enter `v_cur` through
      the dedicated `PathElem.cycle` projection. Place evaluation never
      dereferences the cyclic borrow itself (the borrow has ended), but it can
      reach `v_cur` by jumping from the matching cyclic mutable loan
      (`PlaceProj-CyclicMutableLoan`). `Α_c` is the set of lifetimes stored in the pair
      (see `cyclicMutLoan`). -/
  | cyclicMutBorrow :
      LoanId → BC.LftSet → Option Lifetime → BC.Value → BC.Value → BC.Value → BC.Value →
        Value → Value
  /-- Pinned mutable borrow `PMB ℓ α₀ β? τ_(p,0) (τ_p | τ_c) v_cur`: a borrow that BC sees as
      dead (`&β? mut (τ_p | τ_c)`, `β?` dead and nonempty only during lifetime-ending
      reorganization) and whose content `v_cur` is no longer subtyped: BC's current view `τ_c`
      is stored apart, so that `v_cur` keeps its kill-step. -/
  | pinnedMutBorrow :
      LoanId → Lifetime → Option Lifetime → BC.Value → BC.Value → BC.Value → Value → Value
  /-- Virtual mutable loan `VML α₀ α v τ_f τs`. -/
  | virtualMutLoan :
      Lifetime → Lifetime → Value → BC.Value → List BC.Value → Value
  /-- Fake mutable loan `FML α? v`, representing `Subtype-MutableLoan-Right`. -/
  | fakeMutLoan : Option Lifetime → Value → Value
  /-- Shared loan `SL vis ℓ α? v`: as for mutable loans, `vis` records whether
      the loan is *visible*, i.e. whether BC sees it as a shared loan at all
      (`ToBc-SharedLoan-Visible`/`-Hidden`). Unlike a hidden mutable loan, a
      hidden shared loan is not tied to a dead lifetime: it is justified by an
      enclosing *visible* shared loan of a longer lifetime that subsumes it,
      exactly as BC's `Subtype-SharedLoan-Subsumed` requires. -/
  | shrLoan : Bool → LoanId → Option Lifetime → Value → Value
  /-- Shared borrow `SB ℓ α₀ τ₀ α? τ`. -/
  | shrBorrow :
      LoanId → Lifetime → BC.Value → Option Lifetime → BC.Value → Value
  /-- Dead shared borrow `DSB α? τ₀ τ`: `τ₀` is the pinned initial view,
      unchanged by subtyping. -/
  | deadShrBorrow : Option Lifetime → BC.Value → BC.Value → Value
  /-- `res` selects the reserved BC view; otherwise BC sees a mutable borrow.
      The mutable view requires a dead current reservation lifetime. The last
      two fields are the immutable initial future type `τ_(f,0)` and the
      current future type `τ_f`. -/
  | resBorrow : Bool → LoanId → Lifetime → Lifetime → BC.Value → List BC.Value →
      Lifetime → Option Lifetime → BC.Value → BC.Value → Value
  | activatedResBorrow :
      Option Lifetime → BC.Value → Option Lifetime → BC.Value → Value → Value
  /-- Cyclic reserved borrow `CRB ℓ Α_c (β₀, β?) τ_(f,0) τ_f τ_p τs`; `Α_c` is the set
      of lifetimes stored in the cyclic reserved pair, and `τ_(f,0)` is the
      immutable initial future type. -/
  | cyclicResBorrow :
      LoanId → BC.LftSet → Lifetime → Option Lifetime → BC.Value → BC.Value → BC.Value →
        List BC.Value → Value
  /-- `res` selects the reserved BC view; otherwise `vis` selects a mutable
      loan or its bare latest future. Both flags leave the payload in place.
      The initial future lifetime is concrete; the current future is optional. -/
  | resLoan : Bool → LoanId → Lifetime → Option Lifetime → BC.Value → Value →
      Bool → Lifetime → Option Lifetime → BC.Value → List BC.Value → Value
  | activatedResLoan :
      Option Lifetime → BC.Value → BC.Value → Option Lifetime → BC.Value → Value → Value
  /-- Cyclic reserved loan `CRL vis ℓ Α_c (β₀, β) τ_f τs v_c`. A CRL/CRB pair uses one
      identifier and one set `Α_c` (the set under which the content `v_c` is
      checked); CRL retains the whole borrow's current value. -/
  | cyclicResLoan :
      Bool → LoanId → BC.LftSet → Lifetime → Lifetime → BC.Value → List BC.Value →
        Value → Value
  | box : Value → Value
  /-- ADT `Adt T n cons (α?⃗, θ₀)? τ⃗ υ⃗ η⃗ ζ? φ`: the constructor index `n`, retained even
      when folded, the `cons` boolean recording whether BC should
      see this as a constructor application rather than a folded ADT, the
      optional header (lifetime list and pinned initial header `θ₀`, unchanged by
      subtyping), type arguments, field values, the *hidden list* `η⃗`
      (the lifetimes instantiating the existential lifetimes of the constructor of a
      folded value, not in `Γ`), the *fold anchor* `ζ?` (the lifetime of the borrow
      whose kill-step folded the value, or `∅`: the fields are typed in `kill(Γ, ζ?)`)
      and the flag `φ` (whether the value was folded by `Reorg-Forget-MutableBorrow`).
      Well-formedness requires `cons = true ↔ αs? = none`; unfolded type
      arguments record layout only. -/
  | adt : String → Nat → Bool →
      Option AdtHeader → List BC.Value →
      List Value → List Lifetime → Option Lifetime → Bool → Value
  /-- Bottom `⊥(v?, τ)`: `none` is a real bottom; `some v` is a value viewed at bottom type. -/
  | bot : Option Value → BC.Value → Value
  /-- Function pointer `FnPtr f ⟨τ⃗⟩ (τ_fn,0, τ_fn)`: the function `f`, the
      instantiation of its type parameters, its visible type `τ_fn` (the
      type BC sees) and its pinned initial visible type `τ_fn,0`, unchanged by
      subtyping, on which the shared views of the pointer are anchored. The
      lifetime arguments are not stored: the visible type is related to the
      generic signature of `f`, which binds all its lifetimes. -/
  | fnPtr : String → List BC.Value → BC.Value → BC.Value → Value
  /-- Conditional value `if s : b (v, τ_(i,0), τ)`: `b` records which branch
      contains `v`; `τ` is the other branch's BC type and `τ_(i,0)` its pinned
      initial view, unchanged by subtyping. -/
  | ifThenElse : SymbolId → Bool → Value → BC.Value → BC.Value → Value
  deriving Inhabited

mutual
/-- Loan identifiers occurring in a value, including values hidden by virtual wrappers. -/
def Value.loans : Value → List LoanId
  | .lit _ _ => []
  | .var _ v => v.loans
  | .tuple vs => Values.loans vs
  | .mutLoan _ ℓ _ _ _ _ => [ℓ]
  | .mutBorrow ℓ _ _ _ _ v_cur => ℓ :: v_cur.loans
  | .deadMutBorrow _ _ _ _ _ => []
  | .cyclicMutLoan _ ℓ _ _ _ _ => [ℓ]
  | .cyclicMutBorrow ℓ _ _ _ _ _ _ v_cur => ℓ :: v_cur.loans
  | .pinnedMutBorrow ℓ _ _ _ _ _ v_cur => ℓ :: v_cur.loans
  | .virtualMutLoan _ _ v _ _ => v.loans
  | .fakeMutLoan _ v => v.loans
  | .shrLoan _ ℓ _ v => ℓ :: v.loans
  | .shrBorrow ℓ _ _ _ _ => [ℓ]
  | .deadShrBorrow _ _ _ => []
  | .resBorrow _ ℓ _ _ _ _ _ _ _ _ => [ℓ]
  | .activatedResBorrow _ _ _ _ v => v.loans
  | .cyclicResBorrow ℓ _ _ _ _ _ _ _ => [ℓ]
  | .resLoan _ ℓ _ _ _ v _ _ _ _ _ => ℓ :: v.loans
  | .activatedResLoan _ _ _ _ _ v => v.loans
  | .cyclicResLoan _ ℓ _ _ _ _ _ v => ℓ :: v.loans
  | .box v => v.loans
  | .adt _ _ _ _ _ vs _ _ _ => Values.loans vs
  | .bot none _ => []
  | .bot (some v) _ => v.loans
  | .fnPtr .. => []
  | .ifThenElse _ _ v _ _ => v.loans

def Values.loans : List Value → List LoanId
  | [] => []
  | v :: vs => v.loans ++ Values.loans vs
end

mutual
/-- `hidden(v)`: the concatenation of the hidden lists of the ADT values in `v`, including
    those below borrows, loans and bottoms (`doc/Proofs/llbca.typ`, § Self-referential
    values). -/
@[typst "phidden" [true] false]
def Value.hidden : Value → List Lifetime
  | .lit _ _ => []
  | .var _ v => v.hidden
  | .tuple vs => Values.hidden vs
  | .mutLoan .. => []
  | .mutBorrow _ _ _ _ _ v_cur => v_cur.hidden
  | .deadMutBorrow .. => []
  | .cyclicMutLoan .. => []
  | .cyclicMutBorrow _ _ _ _ _ _ _ v_cur => v_cur.hidden
  | .pinnedMutBorrow _ _ _ _ _ _ v_cur => v_cur.hidden
  | .virtualMutLoan _ _ v _ _ => v.hidden
  | .fakeMutLoan _ v => v.hidden
  | .shrLoan _ _ _ v => v.hidden
  | .shrBorrow .. => []
  | .deadShrBorrow .. => []
  | .resBorrow .. => []
  | .activatedResBorrow _ _ _ _ v => v.hidden
  | .cyclicResBorrow .. => []
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => v.hidden
  | .activatedResLoan _ _ _ _ _ v => v.hidden
  | .cyclicResLoan _ _ _ _ _ _ _ v => v.hidden
  | .box v => v.hidden
  | .adt _ _ _ _ _ vs ηs _ _ => ηs ++ Values.hidden vs
  | .bot none _ => []
  | .bot (some v) _ => v.hidden
  | .fnPtr .. => []
  | .ifThenElse _ _ v _ _ => v.hidden

def Values.hidden : List Value → List Lifetime
  | [] => []
  | v :: vs => v.hidden ++ Values.hidden vs
end

@[typst "loansOf" [true] false]
def Value.loanSet (v : Value) : Finset LoanId :=
  v.loans.toFinset

/-- The identifier of the *loan* a value is, if it is one.

    Mutable, shared, reserved, and cyclic loans all live in the same
    namespace: an identifier designates at most one loan, of one kind. -/
def Value.loanId : Value → Option LoanId
  | .mutLoan _ ℓ _ _ _ _ => some ℓ
  | .cyclicMutLoan _ ℓ _ _ _ _ => some ℓ
  | .shrLoan _ ℓ _ _ => some ℓ
  | .resLoan _ ℓ _ _ _ _ _ _ _ _ _ => some ℓ
  | .cyclicResLoan _ ℓ _ _ _ _ _ _ => some ℓ
  | _ => none

/-- The identifier of the *mutable borrow* a value is, if it is one.

    Ordinary, reserved, and cyclic borrows share one namespace. Shared borrows are
    deliberately excluded: several shared borrows may name the same shared loan.
    A shared borrow can still not share its identifier with a mutable borrow,
    because both would have to designate a loan of their own kind and
    `Value.loanId` is unique. -/
def Value.mutBorrowId : Value → Option LoanId
  | .mutBorrow ℓ _ _ _ _ _ => some ℓ
  | .cyclicMutBorrow ℓ _ _ _ _ _ _ _ => some ℓ
  | .pinnedMutBorrow ℓ _ _ _ _ _ _ => some ℓ
  | .resBorrow _ ℓ _ _ _ _ _ _ _ _ => some ℓ
  | .cyclicResBorrow ℓ _ _ _ _ _ _ _ => some ℓ
  | _ => none

/-- The singleton set of an optional lifetime, or the empty set for `none`. -/
def optionalLifetimeSet : Option Lifetime → Finset Lifetime
  | none => ∅
  | some α => {α}

/-- `lfts_nl((α?⃗, θ₀)?)`: the lifetimes of a folded header, `θ₀` included. -/
@[typst "plftsnl" [true] false]
def headerLifetimes : Option AdtHeader → Finset Lifetime
  | none => ∅
  | some (αs, θ₀) => (αs.flatMap Option.toList).toFinset ∪ θ₀.lifetimes

/-- Every lifetime of a folded header, `θ₀` included. -/
@[typst "plfts" [true] false]
def headerAllLifetimes : Option AdtHeader → Finset Lifetime
  | none => ∅
  | some (αs, θ₀) => (αs.flatMap Option.toList).toFinset ∪ θ₀.allLifetimes

/-- The symbols of the pinned initial header of a folded header. -/
@[typst "symbof" [true] false]
def headerSymbols : Option AdtHeader → Finset SymbolId
  | none => ∅
  | some (_, θ₀) => θ₀.symbols

/-- The lifetimes occurring in a lifetime set (its `none` members contribute nothing). -/
def lftSetLifetimes (Α : BC.LftSet) : Finset Lifetime :=
  Α.biUnion optionalLifetimeSet

/-- `lifetimes_nl(v)`: the lifetimes stored in an LLBC^α value (including the hidden lists
    and fold anchors of its ADT values) and the free lifetimes of the BC types it stores,
    ignoring bottom and constructor layout annotations
    (`doc/Proofs/llbca.typ`, § Self-referential values). -/
@[typst "plftsnl" [true] false]
def Value.lifetimes : Value → Finset Lifetime
  | .lit _ _ => ∅
  | .var _ v => v.lifetimes
  | .tuple vs => vs.foldl (fun acc v => acc ∪ v.lifetimes) ∅
  | .mutLoan _ _ α₀ α τ_f τs =>
      {α₀, α} ∪ τ_f.lifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .mutBorrow _ α₀ α τ_p_0 τ_p v =>
      {α₀} ∪ optionalLifetimeSet α ∪ τ_p_0.lifetimes ∪ τ_p.lifetimes ∪ v.lifetimes
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
      optionalLifetimeSet α ∪ τ_p_0.lifetimes ∪ τ_p.lifetimes ∪ τ_c_0.lifetimes ∪
        τ_c.lifetimes
  | .cyclicMutLoan _ _ Α_c α τ_f τs =>
      lftSetLifetimes Α_c ∪ optionalLifetimeSet α ∪ τ_f.lifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .cyclicMutBorrow _ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      lftSetLifetimes Α_c ∪ optionalLifetimeSet β ∪ τ_p_0.lifetimes ∪ τ_p.lifetimes ∪
        τ_c_0.lifetimes ∪ τ_c.lifetimes ∪ v.lifetimes
  | .pinnedMutBorrow _ α₀ β τ_p_0 τ_p τ_c v =>
      {α₀} ∪ optionalLifetimeSet β ∪ τ_p_0.lifetimes ∪ τ_p.lifetimes ∪ τ_c.lifetimes ∪
        v.lifetimes
  | .virtualMutLoan α₀ α v τ_f τs =>
      {α₀, α} ∪
        v.lifetimes ∪ τ_f.lifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .fakeMutLoan α v => optionalLifetimeSet α ∪ v.lifetimes
  | .shrLoan _ _ α v => optionalLifetimeSet α ∪ v.lifetimes
  | .shrBorrow _ α₀ τ₀ α τ =>
      {α₀} ∪ τ₀.lifetimes ∪ optionalLifetimeSet α ∪ τ.lifetimes
  | .adt _ _ cons αs? τs vs ηs ζ _ =>
      (if cons then ∅ else
        headerLifetimes αs? ∪
          τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅) ∪
      ηs.toFinset ∪ optionalLifetimeSet ζ ∪
      vs.foldl (fun acc v => acc ∪ v.lifetimes) ∅
  | .deadShrBorrow α τ₀ τ => optionalLifetimeSet α ∪ τ₀.lifetimes ∪ τ.lifetimes
  | .resBorrow _ _ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      {α₀, α, β₀} ∪ optionalLifetimeSet β ∪ τ_p.lifetimes ∪
        τ_f_0.lifetimes ∪ τ_f.lifetimes ∪ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .activatedResBorrow α τ_p β τ_f v_b =>
      optionalLifetimeSet α ∪ optionalLifetimeSet β ∪
        τ_p.lifetimes ∪ τ_f.lifetimes ∪ v_b.lifetimes
  | .cyclicResBorrow _ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      lftSetLifetimes Α_c ∪ {β₀} ∪ optionalLifetimeSet β ∪ τ_f_0.lifetimes ∪ τ_f.lifetimes ∪ τ_p.lifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .resLoan _ _ α₀ α τ_p v_c _ β₀ β τ_f τs =>
      {α₀, β₀} ∪ optionalLifetimeSet α ∪ optionalLifetimeSet β ∪ τ_p.lifetimes ∪
        v_c.lifetimes ∪ τ_f.lifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      optionalLifetimeSet α ∪ optionalLifetimeSet β ∪
        τ_p.lifetimes ∪ τ_c.lifetimes ∪ τ_f.lifetimes ∪ v_l.lifetimes
  | .cyclicResLoan _ _ Α_c β₀ β τ_f τs v_c =>
      lftSetLifetimes Α_c ∪ {β₀, β} ∪ τ_f.lifetimes ∪ v_c.lifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .box v => v.lifetimes
  | .bot none _ => ∅
  | .bot (some v) _ => v.lifetimes
  | .fnPtr _ τs τ_fn τ_fn_0 =>
      τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ ∪ τ_fn.lifetimes ∪ τ_fn_0.lifetimes
  | .ifThenElse _ _ v τ_i_0 τ => v.lifetimes ∪ τ_i_0.lifetimes ∪ τ.lifetimes

/-- `lifetimes(v)`: every lifetime occurring in an LLBC^α value, *including* the
    ones of a bottom annotation and of every embedded BC type; see
    `BC.Value.allLifetimes`. -/
@[typst "plfts" [true] false]
def Value.allLifetimes : Value → Finset Lifetime
  | .lit _ _ => ∅
  | .var _ v => v.allLifetimes
  | .tuple vs => vs.foldl (fun acc v => acc ∪ v.allLifetimes) ∅
  | .mutLoan _ _ α₀ α τ_f τs =>
      {α₀, α} ∪ τ_f.allLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .mutBorrow _ α₀ α τ_p_0 τ_p v =>
      {α₀} ∪ optionalLifetimeSet α ∪ τ_p_0.allLifetimes ∪ τ_p.allLifetimes ∪ v.allLifetimes
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
      optionalLifetimeSet α ∪ τ_p_0.allLifetimes ∪ τ_p.allLifetimes ∪
        τ_c_0.allLifetimes ∪ τ_c.allLifetimes
  | .cyclicMutLoan _ _ Α_c α τ_f τs =>
      lftSetLifetimes Α_c ∪ optionalLifetimeSet α ∪ τ_f.allLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .cyclicMutBorrow _ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      lftSetLifetimes Α_c ∪ optionalLifetimeSet β ∪ τ_p_0.allLifetimes ∪ τ_p.allLifetimes ∪
        τ_c_0.allLifetimes ∪ τ_c.allLifetimes ∪ v.allLifetimes
  | .pinnedMutBorrow _ α₀ β τ_p_0 τ_p τ_c v =>
      {α₀} ∪ optionalLifetimeSet β ∪ τ_p_0.allLifetimes ∪ τ_p.allLifetimes ∪
        τ_c.allLifetimes ∪ v.allLifetimes
  | .virtualMutLoan α₀ α v τ_f τs =>
      {α₀, α} ∪ v.allLifetimes ∪ τ_f.allLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .fakeMutLoan α v => optionalLifetimeSet α ∪ v.allLifetimes
  | .shrLoan _ _ α v => optionalLifetimeSet α ∪ v.allLifetimes
  | .shrBorrow _ α₀ τ₀ α τ =>
      {α₀} ∪ τ₀.allLifetimes ∪ optionalLifetimeSet α ∪ τ.allLifetimes
  | .adt _ _ _ αs? τs vs ηs ζ _ =>
      headerAllLifetimes αs? ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∪
        ηs.toFinset ∪ optionalLifetimeSet ζ ∪
        vs.foldl (fun acc v => acc ∪ v.allLifetimes) ∅
  | .deadShrBorrow α τ₀ τ => optionalLifetimeSet α ∪ τ₀.allLifetimes ∪ τ.allLifetimes
  | .resBorrow _ _ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      {α₀, α, β₀} ∪ optionalLifetimeSet β ∪ τ_p.allLifetimes ∪
        τ_f_0.allLifetimes ∪ τ_f.allLifetimes ∪ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .activatedResBorrow α τ_p β τ_f v_b =>
      optionalLifetimeSet α ∪ optionalLifetimeSet β ∪
        τ_p.allLifetimes ∪ τ_f.allLifetimes ∪ v_b.allLifetimes
  | .cyclicResBorrow _ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      lftSetLifetimes Α_c ∪ {β₀} ∪ optionalLifetimeSet β ∪ τ_f_0.allLifetimes ∪ τ_f.allLifetimes ∪ τ_p.allLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .resLoan _ _ α₀ α τ_p v_c _ β₀ β τ_f τs =>
      {α₀, β₀} ∪ optionalLifetimeSet α ∪ optionalLifetimeSet β ∪ τ_p.allLifetimes ∪
        v_c.allLifetimes ∪ τ_f.allLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      optionalLifetimeSet α ∪ optionalLifetimeSet β ∪
        τ_p.allLifetimes ∪ τ_c.allLifetimes ∪ τ_f.allLifetimes ∪ v_l.allLifetimes
  | .cyclicResLoan _ _ Α_c β₀ β τ_f τs v_c =>
      lftSetLifetimes Α_c ∪ {β₀, β} ∪ τ_f.allLifetimes ∪ v_c.allLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .box v => v.allLifetimes
  | .bot none τ => τ.allLifetimes
  | .bot (some v) τ => τ.allLifetimes ∪ v.allLifetimes
  | .fnPtr _ τs τ_fn τ_fn_0 =>
      τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∪ τ_fn.allLifetimes ∪
        τ_fn_0.allLifetimes
  | .ifThenElse _ _ v τ_i_0 τ => v.allLifetimes ∪ τ_i_0.allLifetimes ∪ τ.allLifetimes

/-- Symbols in all concrete payloads and non-layout BC annotations. -/
@[typst "symbof" [true] false]
def Value.symbols : Value → Finset SymbolId
  | .lit none _ => ∅
  | .lit (some (s, _)) _ => {s}
  | .var _ v | .fakeMutLoan _ v | .shrLoan _ _ _ v | .box v => v.symbols
  | .tuple vs => vs.foldl (fun acc v => acc ∪ v.symbols) ∅
  | .mutLoan _ _ _ _ τ_f τs | .cyclicMutLoan _ _ _ _ τ_f τs =>
      τ_f.symbols ∪ τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅
  | .mutBorrow _ _ _ τ_p_0 τ_p v => τ_p_0.symbols ∪ τ_p.symbols ∪ v.symbols
  | .deadMutBorrow _ τ_p_0 τ_p τ_c_0 τ_c =>
      τ_p_0.symbols ∪ τ_p.symbols ∪ τ_c_0.symbols ∪ τ_c.symbols
  | .cyclicMutBorrow _ _ _ τ_p_0 τ_p τ_c_0 τ_c v =>
      τ_p_0.symbols ∪ τ_p.symbols ∪ τ_c_0.symbols ∪ τ_c.symbols ∪ v.symbols
  | .pinnedMutBorrow _ _ _ τ_p_0 τ_p τ_c v =>
      τ_p_0.symbols ∪ τ_p.symbols ∪ τ_c.symbols ∪ v.symbols
  | .virtualMutLoan _ _ v τ_f τs =>
      v.symbols ∪ τ_f.symbols ∪ τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅
  | .shrBorrow _ _ τ₀ _ τ => τ₀.symbols ∪ τ.symbols
  | .deadShrBorrow _ τ₀ τ => τ₀.symbols ∪ τ.symbols
  | .resBorrow _ _ _ _ τ_p τs _ _ τ_f_0 τ_f | .cyclicResBorrow _ _ _ _ τ_f_0 τ_f τ_p τs =>
      τ_p.symbols ∪ τ_f_0.symbols ∪ τ_f.symbols ∪ τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅
  | .activatedResBorrow _ τ_p _ τ_f v =>
      τ_p.symbols ∪ τ_f.symbols ∪ v.symbols
  | .resLoan _ _ _ _ τ_p v _ _ _ τ_f τs =>
      τ_p.symbols ∪ v.symbols ∪ τ_f.symbols ∪
        τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅
  | .activatedResLoan _ τ_p τ_c _ τ_f v =>
      τ_p.symbols ∪ τ_c.symbols ∪ τ_f.symbols ∪ v.symbols
  | .cyclicResLoan _ _ _ _ _ τ_f τs v =>
      τ_f.symbols ∪ τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅ ∪ v.symbols
  | .adt _ _ cons αs? τs vs _ _ _ =>
      (if cons then ∅ else headerSymbols αs? ∪ τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅) ∪
        vs.foldl (fun acc v => acc ∪ v.symbols) ∅
  | .bot none _ => ∅
  | .bot (some v) _ => v.symbols
  | .fnPtr _ τs τ_fn τ_fn_0 =>
      τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅ ∪ τ_fn.symbols ∪ τ_fn_0.symbols
  | .ifThenElse s _ v τ_i_0 τ => {s} ∪ v.symbols ∪ τ_i_0.symbols ∪ τ.symbols

/-- Rename physical identities and non-layout annotations without changing runtime data. -/
def Value.substSymbols (σ : SymbolId → SymbolId) : Value → Value
  | .lit q v_lit => .lit (q.map fun (s, vis) => (σ s, vis)) v_lit
  | .var a v => .var a (v.substSymbols σ)
  | .tuple vs => .tuple (vs.map (Value.substSymbols σ))
  | .mutLoan vis ℓ α₀ α τ_f τs =>
      .mutLoan vis ℓ α₀ α (τ_f.substSymbols σ) (τs.map (BC.Value.substSymbols σ))
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      .mutBorrow ℓ α₀ α (τ_p_0.substSymbols σ) (τ_p.substSymbols σ) (v.substSymbols σ)
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
      .deadMutBorrow α (τ_p_0.substSymbols σ) (τ_p.substSymbols σ)
        (τ_c_0.substSymbols σ) (τ_c.substSymbols σ)
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      .cyclicMutLoan vis ℓ Α_c α (τ_f.substSymbols σ) (τs.map (BC.Value.substSymbols σ))
  | .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ Α_c α (τ_p_0.substSymbols σ) (τ_p.substSymbols σ)
        (τ_c_0.substSymbols σ) (τ_c.substSymbols σ) (v.substSymbols σ)
  | .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v =>
      .pinnedMutBorrow ℓ α₀ β (τ_p_0.substSymbols σ) (τ_p.substSymbols σ)
        (τ_c.substSymbols σ) (v.substSymbols σ)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α (v.substSymbols σ) (τ_f.substSymbols σ)
        (τs.map (BC.Value.substSymbols σ))
  | .fakeMutLoan α v => .fakeMutLoan α (v.substSymbols σ)
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α (v.substSymbols σ)
  | .shrBorrow ℓ α₀ τ₀ α τ =>
      .shrBorrow ℓ α₀ (τ₀.substSymbols σ) α (τ.substSymbols σ)
  | .deadShrBorrow α τ₀ τ => .deadShrBorrow α (τ₀.substSymbols σ) (τ.substSymbols σ)
  | .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      .resBorrow res ℓ α₀ α (τ_p.substSymbols σ) (τs.map (BC.Value.substSymbols σ))
        β₀ β (τ_f_0.substSymbols σ) (τ_f.substSymbols σ)
  | .activatedResBorrow α τ_p β τ_f v =>
      .activatedResBorrow α (τ_p.substSymbols σ) β (τ_f.substSymbols σ) (v.substSymbols σ)
  | .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      .cyclicResBorrow ℓ Α_c β₀ β (τ_f_0.substSymbols σ) (τ_f.substSymbols σ) (τ_p.substSymbols σ)
        (τs.map (BC.Value.substSymbols σ))
  | .resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      .resLoan res ℓ α₀ α (τ_p.substSymbols σ) (v.substSymbols σ)
        vis β₀ β (τ_f.substSymbols σ) (τs.map (BC.Value.substSymbols σ))
  | .activatedResLoan α τ_p τ_c β τ_f v =>
      .activatedResLoan α (τ_p.substSymbols σ) (τ_c.substSymbols σ) β
        (τ_f.substSymbols σ) (v.substSymbols σ)
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
      .cyclicResLoan vis ℓ Α_c β₀ β (τ_f.substSymbols σ) (τs.map (BC.Value.substSymbols σ))
        (v.substSymbols σ)
  | .box v => .box (v.substSymbols σ)
  | .adt T n cons αs τs vs ηs ζ φ =>
      .adt T n cons (if cons then αs else αs.map fun (αs, θ₀) => (αs, θ₀.substSymbols σ))
        (if cons then τs else τs.map (BC.Value.substSymbols σ))
        (vs.map (Value.substSymbols σ)) ηs ζ φ
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some (v.substSymbols σ)) τ
  | .fnPtr f τs τ_fn τ_fn_0 =>
      .fnPtr f (τs.map (BC.Value.substSymbols σ)) (τ_fn.substSymbols σ) (τ_fn_0.substSymbols σ)
  | .ifThenElse s b v τ_i_0 τ =>
      .ifThenElse (σ s) b (v.substSymbols σ) (τ_i_0.substSymbols σ) (τ.substSymbols σ)

/-- `v' = expand(s, b, v)`: simplify the conditional values and types on `s`,
    including hidden payloads and the types which are not used for layout
    information, which are expanded with BC's expansion (`BC.Value.Expand`,
    lifted pointwise to lists with `BC.Values.Expand`)
    (`doc/Proofs/llbca.typ`, § Statement evaluation). The reference defines
    `expand` as a function; as BC's expansion, it is mechanized as a relation,
    with one constructor per clause, except for the clauses on bottoms (whose
    optional payload is expanded pointwise: one constructor per case of the
    option) and on conditional values (one constructor per branch of the
    conditional). -/
@[typst "jexpand" [true, true, true, true] false]
inductive Value.Expand (s : SymbolId) (b : Bool) : Value → Value → Prop where
  | lit : ∀ {v v' : Value} {q : Option (SymbolId × Bool)} {v_lit : Literal},
      v = .lit q v_lit →
      v' = .lit q v_lit →
      Expand s b v v'
  | var : ∀ {v v' : Value} {a : String} {v₀ v'₀ : Value},
      v = .var a v₀ →
      v' = .var a v'₀ →
      Expand s b v₀ v'₀ →
      Expand s b v v'
  | tuple : ∀ {v v' : Value} {vs vs' : List Value},
      v = .tuple vs →
      v' = .tuple vs' →
      (hlen : vs.length = vs'.length) →
      (∀ i (hi : i < vs.length), Expand s b vs[i] vs'[i]) →
      Expand s b v v'
  | mutLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_f τ'_f : BC.Value} {τ_s τ'_s : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τ_s →
      v' = .mutLoan vis ℓ α₀ α τ'_f τ'_s →
      BC.Value.Expand s b τ_f τ'_f →
      BC.Values.Expand s b τ_s τ'_s →
      Expand s b v v'
  | mutBorrow : ∀ {v v' : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p : BC.Value} {v_c v'_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      v' = .mutBorrow ℓ α₀ α τ'_p_0 τ'_p v'_c →
      BC.Value.Expand s b τ_p_0 τ'_p_0 →
      BC.Value.Expand s b τ_p τ'_p →
      Expand s b v_c v'_c →
      Expand s b v v'
  | deadMutBorrow : ∀ {v v' : Value} {α : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c : BC.Value},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c →
      v' = .deadMutBorrow α τ'_p_0 τ'_p τ'_c_0 τ'_c →
      BC.Value.Expand s b τ_p_0 τ'_p_0 →
      BC.Value.Expand s b τ_p τ'_p →
      BC.Value.Expand s b τ_c_0 τ'_c_0 →
      BC.Value.Expand s b τ_c τ'_c →
      Expand s b v v'
  | cyclicMutLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f τ'_f : BC.Value} {τ_s τ'_s : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_s →
      v' = .cyclicMutLoan vis ℓ Α_c α τ'_f τ'_s →
      BC.Value.Expand s b τ_f τ'_f →
      BC.Values.Expand s b τ_s τ'_s →
      Expand s b v v'
  | cyclicMutBorrow : ∀ {v v' : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c : BC.Value}
      {v_c v'_c : Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      v' = .cyclicMutBorrow ℓ Α_c α τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c →
      BC.Value.Expand s b τ_p_0 τ'_p_0 →
      BC.Value.Expand s b τ_p τ'_p →
      BC.Value.Expand s b τ_c_0 τ'_c_0 →
      BC.Value.Expand s b τ_c τ'_c →
      Expand s b v_c v'_c →
      Expand s b v v'
  | pinnedMutBorrow : ∀ {v v' : Value} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p τ_c τ'_c : BC.Value} {v_c v'_c : Value},
      v = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c →
      v' = .pinnedMutBorrow ℓ α₀ β τ'_p_0 τ'_p τ'_c v'_c →
      BC.Value.Expand s b τ_p_0 τ'_p_0 →
      BC.Value.Expand s b τ_p τ'_p →
      BC.Value.Expand s b τ_c τ'_c →
      Expand s b v_c v'_c →
      Expand s b v v'
  | virtualMutLoan : ∀ {v v' : Value} {α₀ α : Lifetime} {v_l v'_l : Value}
      {τ_f τ'_f : BC.Value} {τ_s τ'_s : List BC.Value},
      v = .virtualMutLoan α₀ α v_l τ_f τ_s →
      v' = .virtualMutLoan α₀ α v'_l τ'_f τ'_s →
      Expand s b v_l v'_l →
      BC.Value.Expand s b τ_f τ'_f →
      BC.Values.Expand s b τ_s τ'_s →
      Expand s b v v'
  | fakeMutLoan : ∀ {v v' : Value} {α : Option Lifetime} {v_l v'_l : Value},
      v = .fakeMutLoan α v_l →
      v' = .fakeMutLoan α v'_l →
      Expand s b v_l v'_l →
      Expand s b v v'
  | shrLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
      {v_l v'_l : Value},
      v = .shrLoan vis ℓ α v_l →
      v' = .shrLoan vis ℓ α v'_l →
      Expand s b v_l v'_l →
      Expand s b v v'
  | shrBorrow : ∀ {v v' : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ₀ τ'₀ τ τ' : BC.Value},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      v' = .shrBorrow ℓ α₀ τ'₀ α τ' →
      BC.Value.Expand s b τ₀ τ'₀ →
      BC.Value.Expand s b τ τ' →
      Expand s b v v'
  | deadShrBorrow : ∀ {v v' : Value} {α : Option Lifetime} {τ₀ τ'₀ τ τ' : BC.Value},
      v = .deadShrBorrow α τ₀ τ →
      v' = .deadShrBorrow α τ'₀ τ' →
      BC.Value.Expand s b τ₀ τ'₀ →
      BC.Value.Expand s b τ τ' →
      Expand s b v v'
  | resBorrow : ∀ {v v' : Value} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
      {β : Option Lifetime} {τ_p τ'_p τ_f_0 τ'_f_0 τ_f τ'_f : BC.Value}
      {τ_s τ'_s : List BC.Value},
      v = .resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f →
      v' = .resBorrow res ℓ α₀ α τ'_p τ'_s β₀ β τ'_f_0 τ'_f →
      BC.Value.Expand s b τ_p τ'_p →
      BC.Values.Expand s b τ_s τ'_s →
      BC.Value.Expand s b τ_f_0 τ'_f_0 →
      BC.Value.Expand s b τ_f τ'_f →
      Expand s b v v'
  | activatedResBorrow : ∀ {v v' : Value} {α β : Option Lifetime}
      {τ_p τ'_p τ_f τ'_f : BC.Value} {v_c v'_c : Value},
      v = .activatedResBorrow α τ_p β τ_f v_c →
      v' = .activatedResBorrow α τ'_p β τ'_f v'_c →
      BC.Value.Expand s b τ_p τ'_p →
      BC.Value.Expand s b τ_f τ'_f →
      Expand s b v_c v'_c →
      Expand s b v v'
  | cyclicResBorrow : ∀ {v v' : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {τ_f_0 τ'_f_0 τ_f τ'_f τ_p τ'_p : BC.Value}
      {τ_s τ'_s : List BC.Value},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τ_s →
      v' = .cyclicResBorrow ℓ Α_c β₀ β τ'_f_0 τ'_f τ'_p τ'_s →
      BC.Value.Expand s b τ_f_0 τ'_f_0 →
      BC.Value.Expand s b τ_f τ'_f →
      BC.Value.Expand s b τ_p τ'_p →
      BC.Values.Expand s b τ_s τ'_s →
      Expand s b v v'
  | resLoan : ∀ {v v' : Value} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α β : Option Lifetime} {τ_p τ'_p τ_f τ'_f : BC.Value} {v_c v'_c : Value}
      {τ_s τ'_s : List BC.Value},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s →
      v' = .resLoan res ℓ α₀ α τ'_p v'_c vis β₀ β τ'_f τ'_s →
      BC.Value.Expand s b τ_p τ'_p →
      Expand s b v_c v'_c →
      BC.Value.Expand s b τ_f τ'_f →
      BC.Values.Expand s b τ_s τ'_s →
      Expand s b v v'
  | activatedResLoan : ∀ {v v' : Value} {α β : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value} {v_c v'_c : Value},
      v = .activatedResLoan α τ_p τ_c β τ_f v_c →
      v' = .activatedResLoan α τ'_p τ'_c β τ'_f v'_c →
      BC.Value.Expand s b τ_p τ'_p →
      BC.Value.Expand s b τ_c τ'_c →
      BC.Value.Expand s b τ_f τ'_f →
      Expand s b v_c v'_c →
      Expand s b v v'
  | cyclicResLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {τ_f τ'_f : BC.Value} {τ_s τ'_s : List BC.Value}
      {v_c v'_c : Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c →
      v' = .cyclicResLoan vis ℓ Α_c β₀ β τ'_f τ'_s v'_c →
      BC.Value.Expand s b τ_f τ'_f →
      BC.Values.Expand s b τ_s τ'_s →
      Expand s b v_c v'_c →
      Expand s b v v'
  | box : ∀ {v v' v₀ v'₀ : Value},
      v = .box v₀ →
      v' = .box v'₀ →
      Expand s b v₀ v'₀ →
      Expand s b v v'
  /-- An unfolded ADT: its type arguments record layout only. -/
  | adtCons : ∀ {v v' : Value} {T : String} {n : Nat}
      {αs : Option AdtHeader} {τs : List BC.Value} {vs vs' : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool},
      v = .adt T n true αs τs vs ηs ζ φ →
      v' = .adt T n true αs τs vs' ηs ζ φ →
      (hlen : vs.length = vs'.length) →
      (∀ k (hk : k < vs.length), Expand s b vs[k] vs'[k]) →
      Expand s b v v'
  /-- A folded ADT. -/
  | adt : ∀ {v v' : Value} {T : String} {n : Nat}
      {αs αs' : Option AdtHeader} {τs τs' : List BC.Value} {vs vs' : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool},
      v = .adt T n false αs τs vs ηs ζ φ →
      v' = .adt T n false αs' τs' vs' ηs ζ φ →
      Option.Rel (fun h h' => h'.1 = h.1 ∧ BC.Value.Expand s b h.2 h'.2) αs αs' →
      BC.Values.Expand s b τs τs' →
      (hlen : vs.length = vs'.length) →
      (∀ k (hk : k < vs.length), Expand s b vs[k] vs'[k]) →
      Expand s b v v'
  /-- A real bottom (`v? = ∅`). -/
  | botNone : ∀ {v v' : Value} {τ : BC.Value},
      v = .bot none τ →
      v' = .bot none τ →
      Expand s b v v'
  /-- A value viewed at bottom type (`v? = v₀`). -/
  | botSome : ∀ {v v' v₀ v'₀ : Value} {τ : BC.Value},
      v = .bot (some v₀) τ →
      v' = .bot (some v'₀) τ →
      Expand s b v₀ v'₀ →
      Expand s b v v'
  | fnPtr : ∀ {v v' : Value} {f : String} {τs : List BC.Value}
      {τ_fn τ'_fn τ_fn_0 τ'_fn_0 : BC.Value},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      v' = .fnPtr f τs τ'_fn τ'_fn_0 →
      BC.Value.Expand s b τ_fn τ'_fn →
      BC.Value.Expand s b τ_fn_0 τ'_fn_0 →
      Expand s b v v'
  /-- `if s = s' then expand(s, b, v₀)`. -/
  | ifThenElseSame : ∀ {v v' : Value} {b' : Bool} {v₀ : Value} {τ_i_0 τ : BC.Value},
      v = .ifThenElse s b' v₀ τ_i_0 τ →
      Expand s b v₀ v' →
      Expand s b v v'
  /-- `… else ite(s', b', expand(s, b, v₀), expand(s, b, τ_(i,0)), expand(s, b, τ))`. -/
  | ifThenElseOther : ∀ {v v' : Value} {s' : SymbolId} {b' : Bool} {v₀ v'₀ : Value}
      {τ_i_0 τ'_i_0 τ τ' : BC.Value},
      v = .ifThenElse s' b' v₀ τ_i_0 τ →
      s ≠ s' →
      v' = .ifThenElse s' b' v'₀ τ'_i_0 τ' →
      Expand s b v₀ v'₀ →
      BC.Value.Expand s b τ_i_0 τ'_i_0 →
      BC.Value.Expand s b τ τ' →
      Expand s b v v'

/-- `is_shared_loan(v)`: `v` is a shared loan.

    Used by `UpdateView-Base` (`doc/Proofs/llbca.typ`, § View update), whose side
    condition is what makes the view-update judgement syntax-directed. -/
@[typst "pissharedloan" [true] false]
def Value.IsSharedLoan : Value → Prop
  | .shrLoan _ _ _ _ => True
  | _ => False

/-- `is_fake_mutable_loan(v)`: `v` is a fake mutable loan; see
    `Value.IsSharedLoan`. -/
@[typst "pisfakemutloan" [true] false]
def Value.IsFakeMutLoan : Value → Prop
  | .fakeMutLoan _ _ => True
  | _ => False

/-- The latest future-type view stored by a mutable or virtual mutable loan. -/
@[typst "platest" [true, true] false]
def latestFuture : BC.Value → List BC.Value → BC.Value
  | τ_f, [] => τ_f
  | _, τ :: τs => latestFuture τ τs


/-- An element of an LLBC^α environment: either a binding of a value to a named
    or anonymous binder, or a `Frame` — a stack-frame delimiter carrying no data.

    See `doc/Proofs/llbca.typ` (§ Environments). A `Frame` is pushed whenever we
    enter the body of a function, so an environment that has descended into
    several nested calls holds several frames. -/
inductive EnvElem where
  /-- `b ↦ v` -/
  | binding : Binder → Value → EnvElem
  /-- `Frame` -/
  | frame : EnvElem
  deriving Inhabited

/-- An LLBC^α environment: a list of bindings and frame delimiters. -/
structure Env where
  elems : List EnvElem
  deriving Inhabited

/-- `Ω.bindings`: the list of `(b, v)` pairs of `Ω`, frames dropped.

    This is the view every predicate that quantifies over the whole environment
    uses; frames carry no value, so they are simply skipped. It is also the list
    that positions address (`Env.lookup`), so a path can never point at a frame. -/
@[typst "ebindings" [true] false]
def Env.bindings (Ω : Env) : List (Binder × Value) :=
  Ω.elems.filterMap fun e =>
    match e with
    | .binding b v => some (b, v)
    | .frame => none

@[typst "symbof" [true] false]
def Env.symbols (Ω : Env) : Finset SymbolId :=
  Ω.bindings.foldl (fun acc (_, v) => acc ∪ v.symbols) ∅

def Env.substSymbols (σ : SymbolId → SymbolId) (Ω : Env) : Env :=
  ⟨Ω.elems.map fun
    | .binding binder v => .binding binder (v.substSymbols σ)
    | .frame => .frame⟩

/-- `Ω' = expand(s, b, Ω)`: symbolic value expansion lifted pointwise to the
    bindings of an environment (`Value.Expand`); the frames are kept. -/
@[typst "jexpand" [true, true, true, true] false]
def Env.Expand (s : SymbolId) (b : Bool) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun e e' =>
      (e = .frame ∧ e' = .frame) ∨
      ∃ binder v v', e = .binding binder v ∧ e' = .binding binder v' ∧
        Value.Expand s b v v')
    Ω.elems Ω'.elems

/-- `Ω_cur`: the prefix of `Ω` up to, and not including, its first `Frame` — the
    *current frame*. -/
@[typst "ecurframe" [true] false]
def Env.curFrame (Ω : Env) : Env :=
  ⟨Ω.elems.takeWhile (fun e => match e with | .frame => false | _ => true)⟩

/-- `Ω_out`: the elements of `Ω` that follow its first `Frame`. -/
@[typst "eoutframes" [true] false]
def Env.outFrames (Ω : Env) : Env :=
  ⟨(Ω.elems.dropWhile (fun e => match e with | .frame => false | _ => true)).drop 1⟩

def Env.loans (Ω : Env) : List LoanId :=
  Ω.bindings.flatMap (fun (_, v) => v.loans)

@[typst "loansOf" [true] false]
def Env.loanSet (Ω : Env) : Finset LoanId :=
  Ω.loans.toFinset

/-- `lifetimes(Ω)`: every lifetime occurring in the bound values, including
    their embedded BC types and bottom layout annotations. -/
@[typst "plfts" [true] false]
def Env.lifetimeSet (Ω : Env) : Finset Lifetime :=
  Ω.bindings.foldl
    (fun acc bv => acc ∪ bv.2.allLifetimes) ∅

/-- `hidden(Ω)`: the concatenation of the hidden lists of all the bindings of `Ω`, named
    and anonymous, in every frame (`doc/Proofs/llbca.typ`, § Self-referential values). -/
@[typst "phidden" [true] false]
def Env.hidden (Ω : Env) : List Lifetime :=
  Ω.bindings.flatMap (fun (_, v) => v.hidden)

/-- `lifetimes_nl(Ω)`: the union of `lifetimes_nl(v)` over all the bindings of `Ω`. -/
@[typst "plftsnl" [true] false]
def Env.lifetimesNl (Ω : Env) : Finset Lifetime :=
  Ω.bindings.foldl (fun acc bv => acc ∪ bv.2.lifetimes) ∅

/-- The value at binding position `i`.

    Positions address `Env.bindings`, so frames occupy no position: a path can
    never point *at* a frame. Positional access is deliberately *not* restricted
    to the current frame — a path may legitimately reach a binding of an outer
    frame, which is exactly what happens to the shared loan matching a shared
    borrow passed as an argument. -/
@[typst "elookup" [true, true] false]
def Env.lookup (env : Env) (i : Nat) : Option Value :=
  (env.bindings[i]?).map Prod.snd

/-- Resolve a *variable name*, stopping at the first `Frame`: a function body
    cannot name a variable of its caller. The result is a binding position, valid
    in the whole environment because `Env.curFrame` is a prefix of it. -/
@[typst "ecurfindpos" [true, true] false]
def Env.findVarPos (env : Env) (x : String) : Option Nat :=
  env.curFrame.bindings.findIdx? (fun p => p.1 == .named x)

/-- `Ω_cur[x]`: the value bound to the *variable name* `x`, resolved through
    `Env.findVarPos` and therefore stopping at the first `Frame`. -/
def Env.lookupVar (env : Env) (x : String) : Option Value :=
  (env.findVarPos x).bind env.lookup

/-- Replace the value at binding position `i`, counting bindings only and leaving
    the frames where they are. -/
def Env.updateElems : List EnvElem → Nat → Value → List EnvElem
  | [], _, _ => []
  | .frame :: t, i, v => .frame :: Env.updateElems t i v
  | .binding b _ :: t, 0, v => .binding b v :: t
  | .binding b w :: t, i + 1, v => .binding b w :: Env.updateElems t i v

@[typst "eupdate" [true, true, true] false]
def Env.update (env : Env) (i : Nat) (τ : Value) : Env :=
  ⟨Env.updateElems env.elems i τ⟩

/-- Prepend an anonymous binding `_ ↦ v` to the front of the environment. Used by the
    assignment rule, which moves the value being overwritten to a fresh anonymous binding. -/
@[typst "epushanon" [true, true] false]
def Env.pushAnon (env : Env) (v : Value) : Env :=
  ⟨.binding .anon v :: env.elems⟩

/-- Prepend an anonymous binding `_ ↦ v` to the front of the environment.
    Used to *hold* intermediate operand results (e.g. tuple components) and by
    `WellFormedVal`. -/
@[typst "econsanon" [true, true] false]
def Env.consAnon (v : Value) (env : Env) : Env :=
  ⟨.binding .anon v :: env.elems⟩

/-- Push a `Frame` on the environment: done when entering the body of a function. -/
@[typst "epushframe" [true] false]
def Env.pushFrame (env : Env) : Env :=
  ⟨.frame :: env.elems⟩

/-- `Ω.popFrame`, on the element list: anonymize every binding of the current
    frame, then drop the `Frame` that closes it. -/
def Env.popFrameElems : List EnvElem → List EnvElem
  | [] => []
  | .frame :: el => el
  | .binding _ v :: el => .binding .anon v :: Env.popFrameElems el

/-- `Ω_c, Frame, Ω`: push the callee frame `Ω_c` on `Ω`, entering the body of a
    function. -/
@[typst "epushcallframe" [true, true] false]
def Env.pushCallFrame (Ω_c Ω : Env) : Env :=
  ⟨Ω_c.elems ++ .frame :: Ω.elems⟩

/-- `Ω.popFrame`: leave the body of a function.

    The bindings of the current frame are *kept*, as anonymous bindings, because
    they may still hold loans backing borrows that the caller received; only the
    `Frame` marker itself disappears, which is what gives the callee's locals
    back to the caller's frame. See `doc/Proofs/llbca.typ` (§ Statement
    evaluation). -/
@[typst "epopframe" [true] false]
def Env.popFrame (Ω : Env) : Env :=
  ⟨Env.popFrameElems Ω.elems⟩

/-- Prepend a list of anonymous *held* bindings to the front of the environment (the head of the
    list ends up at position `0`). Used to thread the stack of intermediate operand results
    through operand evaluation. -/
def Env.consAnonList : List Value → Env → Env
  | [], env => env
  | v :: vs, env => Env.consAnon v (Env.consAnonList vs env)

/-! ### DocGen annotations -/
attribute [typst "eframe"] EnvElem.frame
attribute [typst "ebinding" [true, true]] EnvElem.binding
attribute [typst "llbcEnv" [true] false] Env.mk
attribute [typst "llbcEnv" [true] false] Env.elems
attribute [typst "avlit" [true, true] true] Value.lit
attribute [typst "avvar" [true, true]] Value.var
attribute [typst "ttuple" [true] false] Value.tuple
attribute [typst "avml" [true, true, true, true, true, true]] Value.mutLoan
attribute [typst "avmb" [true, true, true, true, true, true]] Value.mutBorrow
attribute [typst "avdmb" [true, true, true, true, true]] Value.deadMutBorrow
attribute [typst "avcml" [true, true, true, true, true, true]] Value.cyclicMutLoan
attribute [typst "avcmb" [true, true, true, true, true, true, true, true]] Value.cyclicMutBorrow
attribute [typst "avpmb" [true, true, true, true, true, true, true]] Value.pinnedMutBorrow
attribute [typst "avvml" [true, true, true, true, true]] Value.virtualMutLoan
attribute [typst "avfml" [true, true]] Value.fakeMutLoan
attribute [typst "avsl" [true, true, true, true]] Value.shrLoan
attribute [typst "avsb" [true, true, true, true, true]] Value.shrBorrow
attribute [typst "avdsb" [true, true, true]] Value.deadShrBorrow
attribute [typst "avrb" [true, true, true, true, true, true, true, true, true, true]] Value.resBorrow
attribute [typst "avarb" [true, true, true, true, true]] Value.activatedResBorrow
attribute [typst "avcrb" [true, true, true, true, true, true, true, true]] Value.cyclicResBorrow
attribute [typst "avrl" [true, true, true, true, true, true, true, true, true, true, true]]
  Value.resLoan
attribute [typst "avarl" [true, true, true, true, true, true]] Value.activatedResLoan
attribute [typst "avcrl" [true, true, true, true, true, true, true, true]] Value.cyclicResLoan
attribute [typst "tbox" [true]] Value.box
attribute [typst "avadt" [true, true, true, true, true, true, true, true, true]] Value.adt
attribute [typst "avbot" [true, true] false] Value.bot
attribute [typst "avfnptr" [true, true, true, true] false] Value.fnPtr
attribute [typst "avite" [true, true, true, true, true] false] Value.ifThenElse
attribute [typst "lvbool" [false] false] BorrowCheck.BC.Literal.Val.bool
attribute [typst "lvint" [true, false] false] BorrowCheck.BC.Literal.Val.int

end BorrowCheck.LLBCA

end
