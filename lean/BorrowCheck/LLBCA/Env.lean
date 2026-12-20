/-
  LLBC^α grammar definitions
-/
module

public import BorrowCheck.LLBC.Env
public import BorrowCheck.BC.Rvalue
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.LLBCA.TypeVariable
public import BorrowCheck.DocGen.Attr
public import BorrowCheck.BC.EvalStatement

@[expose] public section

namespace BorrowCheck.LLBCA

abbrev Lifetime := BC.Lifetime
abbrev LoanId := LLBC.LoanId
abbrev Binder := BC.Binder

abbrev SymbolicId := BC.SymbolicId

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
abbrev AdtHeader : Type := List (Option Lifetime) × BC.Ty

/-- LLBC^α values, including concrete symbolic literals and conditional views. -/
inductive Value where
  | lit : Option (SymbolicId × Bool) → Literal → Value
  | var : String → Value → Value
  | tuple : List Value → Value
  /-- Mutable loan `ML vis ℓ α₀ α τ_f τs`: a base future type and its successive
      subtype views. `vis` records whether the loan is *visible*, i.e. whether BC
      sees it as a mutable loan at all; a hidden loan must have a dead current
      lifetime, which confines hidden loans to reorganization. -/
  | mutLoan : Bool → LoanId → Lifetime → Lifetime → BC.Ty → List BC.Ty → Value
  /-- Mutable borrow `MB ℓ α₀ α? τ_(p,0) (τ_p | v_cur)`: `τ_(p,0)` is the immutable
      initial promised view agreed with the loan at creation, `τ_p` the current
      promise. -/
  | mutBorrow : LoanId → Lifetime → Option Lifetime → BC.Ty → BC.Ty → Value → Value
  /-- Dead mutable borrow `DMB α? τ_(p,0) τ_(c,0) (τ_p | τ_c) v?`: `τ_(p,0)` and
      `τ_(c,0)` are the pinned initial promise/current views, unchanged by
      subtyping. As for `bot`, `some v` is a value viewed at the dead borrow's
      type (`Subtype-MutableBorrow-Dead-Right`). -/
  | deadMutBorrow :
      Option Lifetime → BC.Ty → BC.Ty → BC.Ty → BC.Ty → Option Value → Value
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
      Bool → LoanId → BC.LftSet → Option Lifetime → BC.Ty → List BC.Ty → Value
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
      LoanId → BC.LftSet → Option Lifetime → BC.Ty → BC.Ty → BC.Ty → BC.Ty →
        Value → Value
  /-- Pinned mutable borrow `PMB ℓ α₀ β? τ_(p,0) (τ_p | τ_c) v_cur`: a borrow that BC sees as
      dead (`&β? mut (τ_p | τ_c)`, `β?` dead and nonempty only during lifetime-ending
      reorganization) and whose content `v_cur` is no longer subtyped: BC's current view `τ_c`
      is stored apart, so that `v_cur` keeps its kill-step. -/
  | pinnedMutBorrow :
      LoanId → Lifetime → Option Lifetime → BC.Ty → BC.Ty → BC.Ty → Value → Value
  /-- Virtual mutable loan `VML α₀ α v τ_f τs`. -/
  | virtualMutLoan :
      Lifetime → Lifetime → Value → BC.Ty → List BC.Ty → Value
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
      LoanId → Lifetime → BC.Ty → Option Lifetime → BC.Ty → Value
  /-- Dead shared borrow `DSB α? τ₀ τ v?`: `τ₀` is the pinned initial view,
      unchanged by subtyping. As for `bot`, `some v` is a value viewed at the dead
      borrow's type (`Subtype-SharedBorrow-Dead-Right`). -/
  | deadShrBorrow : Option Lifetime → BC.Ty → BC.Ty → Option Value → Value
  /-- `res` selects the reserved BC view; otherwise BC sees a mutable borrow.
      The mutable view requires a dead current reservation lifetime. The last
      two fields are the immutable initial future type `τ_(f,0)` and the
      current future type `τ_f`. -/
  | resBorrow : Bool → LoanId → Lifetime → Lifetime → BC.Ty → List BC.Ty →
      Lifetime → Option Lifetime → BC.Ty → BC.Ty → Value
  | activatedResBorrow :
      Option Lifetime → BC.Ty → Option Lifetime → BC.Ty → Value → Value
  /-- Cyclic reserved borrow `CRB ℓ Α_c (β₀, β?) τ_(f,0) τ_f τ_p τs`; `Α_c` is the set
      of lifetimes stored in the cyclic reserved pair, and `τ_(f,0)` is the
      immutable initial future type. -/
  | cyclicResBorrow :
      LoanId → BC.LftSet → Lifetime → Option Lifetime → BC.Ty → BC.Ty → BC.Ty →
        List BC.Ty → Value
  /-- `res` selects the reserved BC view; otherwise `vis` selects a mutable
      loan or its bare latest future. Both flags leave the payload in place.
      The initial future lifetime is concrete; the current future is optional. -/
  | resLoan : Bool → LoanId → Lifetime → Option Lifetime → BC.Ty → Value →
      Bool → Lifetime → Option Lifetime → BC.Ty → List BC.Ty → Value
  | activatedResLoan :
      Option Lifetime → BC.Ty → BC.Ty → Option Lifetime → BC.Ty → Value → Value
  /-- Cyclic reserved loan `CRL vis ℓ Α_c (β₀, β) τ_f τs v_c`. A CRL/CRB pair uses one
      identifier and one set `Α_c` (the set under which the content `v_c` is
      checked); CRL retains the whole borrow's current value. -/
  | cyclicResLoan :
      Bool → LoanId → BC.LftSet → Lifetime → Lifetime → BC.Ty → List BC.Ty →
        Value → Value
  | box : Value → Value
  /-- ADT `Adt T n cons (αs?, θ₀)? τs υs ηs ζ? φ`: the constructor index `n`, retained even
      when folded, the `cons` boolean recording whether BC should
      see this as a constructor application rather than a folded ADT, the
      optional header (lifetime list and pinned initial header `θ₀`, unchanged by
      subtyping), type arguments, field values, the *hidden list* `ηs`
      (the lifetimes instantiating the existential lifetimes of the constructor of a
      folded value, not in `Γ`), the *fold anchor* `ζ?` (the lifetime of the borrow
      whose kill-step folded the value, or `∅`: the fields are typed in `kill(Γ, ζ?)`)
      and the flag `φ` (whether the value was folded by `Reorg-Forget-MutableBorrow`).
      Well-formedness requires `cons = true ↔ αs? = none`; unfolded type
      arguments record layout only. -/
  | adt : String → Nat → Bool →
      Option AdtHeader → List BC.Ty →
      List Value → List Lifetime → Option Lifetime → Bool → Value
  /-- Set of variants `Variants T n τs υs V`: a value of the BC set of variants
      `T⟨τs⟩.V[n ↦ some (toBC υs)]`. `C_n` is the actual constructor, with field
      values `υs`; `V` gives the BC field types of the other variants of the set
      (indexed by constructor, as in `BC.Ty.variants`; well-formedness requires
      `V(n) = none`), which are only BC types, as the inactive branch of a
      conditional value. The type arguments record layout only. As a
      constructor application (an unfolded ADT value), a set of variants has
      no header, no hidden list, no fold anchor and no fold flag. -/
  | variants : String → Nat → List BC.Ty → List Value → List (Option (List BC.Ty)) → Value
  /-- Bottom `⊥(v?, τ)`: `none` is a real bottom; `some v` is a value viewed at bottom type. -/
  | bot : Option Value → BC.Ty → Value
  /-- Function pointer `FnPtr f ⟨τs⟩ (τ_fn,0, τ_fn)`: the function `f`, the
      instantiation of its type parameters, its visible type `τ_fn` (the
      type BC sees) and its pinned initial visible type `τ_fn,0`, unchanged by
      subtyping, on which the shared views of the pointer are anchored. The
      lifetime arguments are not stored: the visible type is related to the
      generic signature of `f`, which binds all its lifetimes. -/
  | fnPtr : String → List BC.Ty → BC.Ty → BC.Ty → Value
  /-- Conditional value `if s : b (v, τ_(i,0), τ)`: `b` records which branch
      contains `v`; `τ` is the other branch's BC type and `τ_(i,0)` its pinned
      initial view, unchanged by subtyping. -/
  | ifThenElse : SymbolicId → Bool → Value → BC.Ty → BC.Ty → Value
  deriving Inhabited

mutual
/-- Loan identifiers occurring in a value, including values hidden by virtual wrappers. -/
def Value.loans : Value → List LoanId
  | .lit _ _ => []
  | .var _ v => v.loans
  | .tuple vs => Values.loans vs
  | .mutLoan _ ℓ _ _ _ _ => [ℓ]
  | .mutBorrow ℓ _ _ _ _ v_cur => ℓ :: v_cur.loans
  | .deadMutBorrow _ _ _ _ _ none => []
  | .deadMutBorrow _ _ _ _ _ (some v) => v.loans
  | .cyclicMutLoan _ ℓ _ _ _ _ => [ℓ]
  | .cyclicMutBorrow ℓ _ _ _ _ _ _ v_cur => ℓ :: v_cur.loans
  | .pinnedMutBorrow ℓ _ _ _ _ _ v_cur => ℓ :: v_cur.loans
  | .virtualMutLoan _ _ v _ _ => v.loans
  | .fakeMutLoan _ v => v.loans
  | .shrLoan _ ℓ _ v => ℓ :: v.loans
  | .shrBorrow ℓ _ _ _ _ => [ℓ]
  | .deadShrBorrow _ _ _ none => []
  | .deadShrBorrow _ _ _ (some v) => v.loans
  | .resBorrow _ ℓ _ _ _ _ _ _ _ _ => [ℓ]
  | .activatedResBorrow _ _ _ _ v => v.loans
  | .cyclicResBorrow ℓ _ _ _ _ _ _ _ => [ℓ]
  | .resLoan _ ℓ _ _ _ v _ _ _ _ _ => ℓ :: v.loans
  | .activatedResLoan _ _ _ _ _ v => v.loans
  | .cyclicResLoan _ ℓ _ _ _ _ _ v => ℓ :: v.loans
  | .box v => v.loans
  | .adt _ _ _ _ _ vs _ _ _ => Values.loans vs
  | .variants _ _ _ vs _ => Values.loans vs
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
  | .deadMutBorrow _ _ _ _ _ none => []
  | .deadMutBorrow _ _ _ _ _ (some v) => v.hidden
  | .cyclicMutLoan .. => []
  | .cyclicMutBorrow _ _ _ _ _ _ _ v_cur => v_cur.hidden
  | .pinnedMutBorrow _ _ _ _ _ _ v_cur => v_cur.hidden
  | .virtualMutLoan _ _ v _ _ => v.hidden
  | .fakeMutLoan _ v => v.hidden
  | .shrLoan _ _ _ v => v.hidden
  | .shrBorrow .. => []
  | .deadShrBorrow _ _ _ none => []
  | .deadShrBorrow _ _ _ (some v) => v.hidden
  | .resBorrow .. => []
  | .activatedResBorrow _ _ _ _ v => v.hidden
  | .cyclicResBorrow .. => []
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => v.hidden
  | .activatedResLoan _ _ _ _ _ v => v.hidden
  | .cyclicResLoan _ _ _ _ _ _ _ v => v.hidden
  | .box v => v.hidden
  | .adt _ _ _ _ _ vs ηs _ _ => ηs ++ Values.hidden vs
  | .variants _ _ _ vs _ => Values.hidden vs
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

/-- The symbols of the pinned initial header of a folded header. -/
@[typst "symbof" [true] false]
def headerSymbols : Option AdtHeader → Finset SymbolicId
  | none => ∅
  | some (_, θ₀) => θ₀.symbolicIds

/-- The lifetimes occurring in a lifetime set (its `none` members contribute nothing). -/
def lftSetLifetimes (Α : BC.LftSet) : Finset Lifetime :=
  Α.biUnion optionalLifetimeSet

/-- `lifetimes(v)`: the lifetimes occurring in an LLBC^α value (including the hidden lists
    and fold anchors of its ADT values), including the ones of its embedded BC types and
    ignoring layout annotations (bottom annotations and the lifetime and type arguments of
    unfolded constructors, and the type arguments of sets of variants)
    (`doc/Proofs/llbca.typ`, § Self-referential values). -/
@[typst "plfts" [true] false]
def Value.lifetimes : Value → Finset Lifetime
  | .lit _ _ => ∅
  | .var _ v => v.lifetimes
  | .tuple vs => vs.foldl (fun acc v => acc ∪ v.lifetimes) ∅
  | .mutLoan _ _ α₀ α τ_f τs =>
      {α₀, α} ∪ τ_f.lifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .mutBorrow _ α₀ α τ_p_0 τ_p v =>
      {α₀} ∪ optionalLifetimeSet α ∪ τ_p_0.lifetimes ∪ τ_p.lifetimes ∪ v.lifetimes
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none =>
      optionalLifetimeSet α ∪ τ_p_0.lifetimes ∪ τ_p.lifetimes ∪ τ_c_0.lifetimes ∪
        τ_c.lifetimes
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      optionalLifetimeSet α ∪ τ_p_0.lifetimes ∪ τ_p.lifetimes ∪ τ_c_0.lifetimes ∪
        τ_c.lifetimes ∪ v.lifetimes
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
  | .variants T _ τs vs V =>
      (BC.Ty.variants T τs V).lifetimes ∪ vs.foldl (fun acc v => acc ∪ v.lifetimes) ∅
  | .deadShrBorrow α τ₀ τ none => optionalLifetimeSet α ∪ τ₀.lifetimes ∪ τ.lifetimes
  | .deadShrBorrow α τ₀ τ (some v) =>
      optionalLifetimeSet α ∪ τ₀.lifetimes ∪ τ.lifetimes ∪ v.lifetimes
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

/-- Symbols in all concrete payloads and non-layout BC annotations. -/
@[typst "symbof" [true] false]
def Value.symbolicIds : Value → Finset SymbolicId
  | .lit none _ => ∅
  | .lit (some (s, _)) _ => {s}
  | .var _ v | .fakeMutLoan _ v | .shrLoan _ _ _ v | .box v => v.symbolicIds
  | .tuple vs => vs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅
  | .mutLoan _ _ _ _ τ_f τs | .cyclicMutLoan _ _ _ _ τ_f τs =>
      τ_f.symbolicIds ∪ τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅
  | .mutBorrow _ _ _ τ_p_0 τ_p v => τ_p_0.symbolicIds ∪ τ_p.symbolicIds ∪ v.symbolicIds
  | .deadMutBorrow _ τ_p_0 τ_p τ_c_0 τ_c none =>
      τ_p_0.symbolicIds ∪ τ_p.symbolicIds ∪ τ_c_0.symbolicIds ∪ τ_c.symbolicIds
  | .deadMutBorrow _ τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      τ_p_0.symbolicIds ∪ τ_p.symbolicIds ∪ τ_c_0.symbolicIds ∪ τ_c.symbolicIds ∪ v.symbolicIds
  | .cyclicMutBorrow _ _ _ τ_p_0 τ_p τ_c_0 τ_c v =>
      τ_p_0.symbolicIds ∪ τ_p.symbolicIds ∪ τ_c_0.symbolicIds ∪ τ_c.symbolicIds ∪ v.symbolicIds
  | .pinnedMutBorrow _ _ _ τ_p_0 τ_p τ_c v =>
      τ_p_0.symbolicIds ∪ τ_p.symbolicIds ∪ τ_c.symbolicIds ∪ v.symbolicIds
  | .virtualMutLoan _ _ v τ_f τs =>
      v.symbolicIds ∪ τ_f.symbolicIds ∪ τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅
  | .shrBorrow _ _ τ₀ _ τ => τ₀.symbolicIds ∪ τ.symbolicIds
  | .deadShrBorrow _ τ₀ τ none => τ₀.symbolicIds ∪ τ.symbolicIds
  | .deadShrBorrow _ τ₀ τ (some v) => τ₀.symbolicIds ∪ τ.symbolicIds ∪ v.symbolicIds
  | .resBorrow _ _ _ _ τ_p τs _ _ τ_f_0 τ_f | .cyclicResBorrow _ _ _ _ τ_f_0 τ_f τ_p τs =>
      τ_p.symbolicIds ∪ τ_f_0.symbolicIds ∪ τ_f.symbolicIds ∪ τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅
  | .activatedResBorrow _ τ_p _ τ_f v =>
      τ_p.symbolicIds ∪ τ_f.symbolicIds ∪ v.symbolicIds
  | .resLoan _ _ _ _ τ_p v _ _ _ τ_f τs =>
      τ_p.symbolicIds ∪ v.symbolicIds ∪ τ_f.symbolicIds ∪
        τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅
  | .activatedResLoan _ τ_p τ_c _ τ_f v =>
      τ_p.symbolicIds ∪ τ_c.symbolicIds ∪ τ_f.symbolicIds ∪ v.symbolicIds
  | .cyclicResLoan _ _ _ _ _ τ_f τs v =>
      τ_f.symbolicIds ∪ τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅ ∪ v.symbolicIds
  | .adt _ _ cons αs? τs vs _ _ _ =>
      (if cons then ∅ else headerSymbols αs? ∪ τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅) ∪
        vs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅
  | .variants T _ τs vs V =>
      (BC.Ty.variants T τs V).symbolicIds ∪ vs.foldl (fun acc v => acc ∪ v.symbolicIds) ∅
  | .bot none _ => ∅
  | .bot (some v) _ => v.symbolicIds
  | .fnPtr _ τs τ_fn τ_fn_0 =>
      τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) ∅ ∪ τ_fn.symbolicIds ∪ τ_fn_0.symbolicIds
  | .ifThenElse s _ v τ_i_0 τ => {s} ∪ v.symbolicIds ∪ τ_i_0.symbolicIds ∪ τ.symbolicIds

/-- Rename physical identities and non-layout annotations without changing runtime data. -/
def Value.substSymbolicIds (σ : SymbolicId → SymbolicId) : Value → Value
  | .lit q v_lit => .lit (q.map fun (s, vis) => (σ s, vis)) v_lit
  | .var a v => .var a (v.substSymbolicIds σ)
  | .tuple vs => .tuple (vs.map (Value.substSymbolicIds σ))
  | .mutLoan vis ℓ α₀ α τ_f τs =>
      .mutLoan vis ℓ α₀ α (τ_f.substSymbolicIds σ) (τs.map (BC.Ty.substSymbolicIds σ))
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      .mutBorrow ℓ α₀ α (τ_p_0.substSymbolicIds σ) (τ_p.substSymbolicIds σ) (v.substSymbolicIds σ)
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none =>
      .deadMutBorrow α (τ_p_0.substSymbolicIds σ) (τ_p.substSymbolicIds σ)
        (τ_c_0.substSymbolicIds σ) (τ_c.substSymbolicIds σ) none
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v) =>
      .deadMutBorrow α (τ_p_0.substSymbolicIds σ) (τ_p.substSymbolicIds σ)
        (τ_c_0.substSymbolicIds σ) (τ_c.substSymbolicIds σ) (some (v.substSymbolicIds σ))
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      .cyclicMutLoan vis ℓ Α_c α (τ_f.substSymbolicIds σ) (τs.map (BC.Ty.substSymbolicIds σ))
  | .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v =>
      .cyclicMutBorrow ℓ Α_c α (τ_p_0.substSymbolicIds σ) (τ_p.substSymbolicIds σ)
        (τ_c_0.substSymbolicIds σ) (τ_c.substSymbolicIds σ) (v.substSymbolicIds σ)
  | .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v =>
      .pinnedMutBorrow ℓ α₀ β (τ_p_0.substSymbolicIds σ) (τ_p.substSymbolicIds σ)
        (τ_c.substSymbolicIds σ) (v.substSymbolicIds σ)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α (v.substSymbolicIds σ) (τ_f.substSymbolicIds σ)
        (τs.map (BC.Ty.substSymbolicIds σ))
  | .fakeMutLoan α v => .fakeMutLoan α (v.substSymbolicIds σ)
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α (v.substSymbolicIds σ)
  | .shrBorrow ℓ α₀ τ₀ α τ =>
      .shrBorrow ℓ α₀ (τ₀.substSymbolicIds σ) α (τ.substSymbolicIds σ)
  | .deadShrBorrow α τ₀ τ none =>
      .deadShrBorrow α (τ₀.substSymbolicIds σ) (τ.substSymbolicIds σ) none
  | .deadShrBorrow α τ₀ τ (some v) =>
      .deadShrBorrow α (τ₀.substSymbolicIds σ) (τ.substSymbolicIds σ) (some (v.substSymbolicIds σ))
  | .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      .resBorrow res ℓ α₀ α (τ_p.substSymbolicIds σ) (τs.map (BC.Ty.substSymbolicIds σ))
        β₀ β (τ_f_0.substSymbolicIds σ) (τ_f.substSymbolicIds σ)
  | .activatedResBorrow α τ_p β τ_f v =>
      .activatedResBorrow α (τ_p.substSymbolicIds σ) β (τ_f.substSymbolicIds σ) (v.substSymbolicIds σ)
  | .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      .cyclicResBorrow ℓ Α_c β₀ β (τ_f_0.substSymbolicIds σ) (τ_f.substSymbolicIds σ) (τ_p.substSymbolicIds σ)
        (τs.map (BC.Ty.substSymbolicIds σ))
  | .resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      .resLoan res ℓ α₀ α (τ_p.substSymbolicIds σ) (v.substSymbolicIds σ)
        vis β₀ β (τ_f.substSymbolicIds σ) (τs.map (BC.Ty.substSymbolicIds σ))
  | .activatedResLoan α τ_p τ_c β τ_f v =>
      .activatedResLoan α (τ_p.substSymbolicIds σ) (τ_c.substSymbolicIds σ) β
        (τ_f.substSymbolicIds σ) (v.substSymbolicIds σ)
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
      .cyclicResLoan vis ℓ Α_c β₀ β (τ_f.substSymbolicIds σ) (τs.map (BC.Ty.substSymbolicIds σ))
        (v.substSymbolicIds σ)
  | .box v => .box (v.substSymbolicIds σ)
  | .adt T n cons αs τs vs ηs ζ φ =>
      .adt T n cons (if cons then αs else αs.map fun (αs, θ₀) => (αs, θ₀.substSymbolicIds σ))
        (if cons then τs else τs.map (BC.Ty.substSymbolicIds σ))
        (vs.map (Value.substSymbolicIds σ)) ηs ζ φ
  | .variants T n τs vs V =>
      .variants T n τs (vs.map (Value.substSymbolicIds σ))
        (V.map fun υs? => match _ : υs? with
          | none => none
          | some υs => some (υs.map (BC.Ty.substSymbolicIds σ)))
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some (v.substSymbolicIds σ)) τ
  | .fnPtr f τs τ_fn τ_fn_0 =>
      .fnPtr f (τs.map (BC.Ty.substSymbolicIds σ)) (τ_fn.substSymbolicIds σ) (τ_fn_0.substSymbolicIds σ)
  | .ifThenElse s b v τ_i_0 τ =>
      .ifThenElse (σ s) b (v.substSymbolicIds σ) (τ_i_0.substSymbolicIds σ) (τ.substSymbolicIds σ)

/-- `v' = expand(s, b, v)`: simplify the conditional values and types on `s`,
    including hidden payloads and the types which are not used for layout
    information, which are expanded with BC's expansion (`BC.Ty.Expand`,
    lifted pointwise to lists with `BC.Tys.Expand`)
    (`doc/Proofs/llbca.typ`, § Statement evaluation). The reference defines
    `expand` as a function; as BC's expansion, it is mechanized as a relation,
    with one constructor per clause, except for the clauses on bottoms (whose
    optional payload is expanded pointwise: one constructor per case of the
    option) and on conditional values (one constructor per branch of the
    conditional). -/
@[typst "jexpand" [true, true, true, true] false]
inductive Value.Expand (s : SymbolicId) (b : Bool) : Value → Value → Prop where
  | lit : ∀ {v v' : Value} {q : Option (SymbolicId × Bool)} {v_lit : Literal},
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
      {τ_f τ'_f : BC.Ty} {τ_s τ'_s : List BC.Ty},
      v = .mutLoan vis ℓ α₀ α τ_f τ_s →
      v' = .mutLoan vis ℓ α₀ α τ'_f τ'_s →
      BC.Ty.Expand s b τ_f τ'_f →
      BC.Tys.Expand s b τ_s τ'_s →
      Expand s b v v'
  | mutBorrow : ∀ {v v' : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p : BC.Ty} {v_c v'_c : Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      v' = .mutBorrow ℓ α₀ α τ'_p_0 τ'_p v'_c →
      BC.Ty.Expand s b τ_p_0 τ'_p_0 →
      BC.Ty.Expand s b τ_p τ'_p →
      Expand s b v_c v'_c →
      Expand s b v v'
  /-- A dead mutable borrow without a retained value. -/
  | deadMutBorrowNone : ∀ {v v' : Value} {α : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c : BC.Ty},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none →
      v' = .deadMutBorrow α τ'_p_0 τ'_p τ'_c_0 τ'_c none →
      BC.Ty.Expand s b τ_p_0 τ'_p_0 →
      BC.Ty.Expand s b τ_p τ'_p →
      BC.Ty.Expand s b τ_c_0 τ'_c_0 →
      BC.Ty.Expand s b τ_c τ'_c →
      Expand s b v v'
  /-- A value viewed at a dead mutable borrow type. -/
  | deadMutBorrowSome : ∀ {v v' v₀ v'₀ : Value} {α : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c : BC.Ty},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v₀) →
      v' = .deadMutBorrow α τ'_p_0 τ'_p τ'_c_0 τ'_c (some v'₀) →
      BC.Ty.Expand s b τ_p_0 τ'_p_0 →
      BC.Ty.Expand s b τ_p τ'_p →
      BC.Ty.Expand s b τ_c_0 τ'_c_0 →
      BC.Ty.Expand s b τ_c τ'_c →
      Expand s b v₀ v'₀ →
      Expand s b v v'
  | cyclicMutLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f τ'_f : BC.Ty} {τ_s τ'_s : List BC.Ty},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τ_s →
      v' = .cyclicMutLoan vis ℓ Α_c α τ'_f τ'_s →
      BC.Ty.Expand s b τ_f τ'_f →
      BC.Tys.Expand s b τ_s τ'_s →
      Expand s b v v'
  | cyclicMutBorrow : ∀ {v v' : Value} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c : BC.Ty}
      {v_c v'_c : Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      v' = .cyclicMutBorrow ℓ Α_c α τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c →
      BC.Ty.Expand s b τ_p_0 τ'_p_0 →
      BC.Ty.Expand s b τ_p τ'_p →
      BC.Ty.Expand s b τ_c_0 τ'_c_0 →
      BC.Ty.Expand s b τ_c τ'_c →
      Expand s b v_c v'_c →
      Expand s b v v'
  | pinnedMutBorrow : ∀ {v v' : Value} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p τ_c τ'_c : BC.Ty} {v_c v'_c : Value},
      v = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c →
      v' = .pinnedMutBorrow ℓ α₀ β τ'_p_0 τ'_p τ'_c v'_c →
      BC.Ty.Expand s b τ_p_0 τ'_p_0 →
      BC.Ty.Expand s b τ_p τ'_p →
      BC.Ty.Expand s b τ_c τ'_c →
      Expand s b v_c v'_c →
      Expand s b v v'
  | virtualMutLoan : ∀ {v v' : Value} {α₀ α : Lifetime} {v_l v'_l : Value}
      {τ_f τ'_f : BC.Ty} {τ_s τ'_s : List BC.Ty},
      v = .virtualMutLoan α₀ α v_l τ_f τ_s →
      v' = .virtualMutLoan α₀ α v'_l τ'_f τ'_s →
      Expand s b v_l v'_l →
      BC.Ty.Expand s b τ_f τ'_f →
      BC.Tys.Expand s b τ_s τ'_s →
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
      {τ₀ τ'₀ τ τ' : BC.Ty},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      v' = .shrBorrow ℓ α₀ τ'₀ α τ' →
      BC.Ty.Expand s b τ₀ τ'₀ →
      BC.Ty.Expand s b τ τ' →
      Expand s b v v'
  /-- A dead shared borrow without a retained value. -/
  | deadShrBorrowNone : ∀ {v v' : Value} {α : Option Lifetime} {τ₀ τ'₀ τ τ' : BC.Ty},
      v = .deadShrBorrow α τ₀ τ none →
      v' = .deadShrBorrow α τ'₀ τ' none →
      BC.Ty.Expand s b τ₀ τ'₀ →
      BC.Ty.Expand s b τ τ' →
      Expand s b v v'
  /-- A value viewed at a dead shared borrow type. -/
  | deadShrBorrowSome : ∀ {v v' v₀ v'₀ : Value} {α : Option Lifetime}
      {τ₀ τ'₀ τ τ' : BC.Ty},
      v = .deadShrBorrow α τ₀ τ (some v₀) →
      v' = .deadShrBorrow α τ'₀ τ' (some v'₀) →
      BC.Ty.Expand s b τ₀ τ'₀ →
      BC.Ty.Expand s b τ τ' →
      Expand s b v₀ v'₀ →
      Expand s b v v'
  | resBorrow : ∀ {v v' : Value} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
      {β : Option Lifetime} {τ_p τ'_p τ_f_0 τ'_f_0 τ_f τ'_f : BC.Ty}
      {τ_s τ'_s : List BC.Ty},
      v = .resBorrow res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f →
      v' = .resBorrow res ℓ α₀ α τ'_p τ'_s β₀ β τ'_f_0 τ'_f →
      BC.Ty.Expand s b τ_p τ'_p →
      BC.Tys.Expand s b τ_s τ'_s →
      BC.Ty.Expand s b τ_f_0 τ'_f_0 →
      BC.Ty.Expand s b τ_f τ'_f →
      Expand s b v v'
  | activatedResBorrow : ∀ {v v' : Value} {α β : Option Lifetime}
      {τ_p τ'_p τ_f τ'_f : BC.Ty} {v_c v'_c : Value},
      v = .activatedResBorrow α τ_p β τ_f v_c →
      v' = .activatedResBorrow α τ'_p β τ'_f v'_c →
      BC.Ty.Expand s b τ_p τ'_p →
      BC.Ty.Expand s b τ_f τ'_f →
      Expand s b v_c v'_c →
      Expand s b v v'
  | cyclicResBorrow : ∀ {v v' : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {τ_f_0 τ'_f_0 τ_f τ'_f τ_p τ'_p : BC.Ty}
      {τ_s τ'_s : List BC.Ty},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τ_s →
      v' = .cyclicResBorrow ℓ Α_c β₀ β τ'_f_0 τ'_f τ'_p τ'_s →
      BC.Ty.Expand s b τ_f_0 τ'_f_0 →
      BC.Ty.Expand s b τ_f τ'_f →
      BC.Ty.Expand s b τ_p τ'_p →
      BC.Tys.Expand s b τ_s τ'_s →
      Expand s b v v'
  | resLoan : ∀ {v v' : Value} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α β : Option Lifetime} {τ_p τ'_p τ_f τ'_f : BC.Ty} {v_c v'_c : Value}
      {τ_s τ'_s : List BC.Ty},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s →
      v' = .resLoan res ℓ α₀ α τ'_p v'_c vis β₀ β τ'_f τ'_s →
      BC.Ty.Expand s b τ_p τ'_p →
      Expand s b v_c v'_c →
      BC.Ty.Expand s b τ_f τ'_f →
      BC.Tys.Expand s b τ_s τ'_s →
      Expand s b v v'
  | activatedResLoan : ∀ {v v' : Value} {α β : Option Lifetime}
      {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Ty} {v_c v'_c : Value},
      v = .activatedResLoan α τ_p τ_c β τ_f v_c →
      v' = .activatedResLoan α τ'_p τ'_c β τ'_f v'_c →
      BC.Ty.Expand s b τ_p τ'_p →
      BC.Ty.Expand s b τ_c τ'_c →
      BC.Ty.Expand s b τ_f τ'_f →
      Expand s b v_c v'_c →
      Expand s b v v'
  | cyclicResLoan : ∀ {v v' : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {τ_f τ'_f : BC.Ty} {τ_s τ'_s : List BC.Ty}
      {v_c v'_c : Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c →
      v' = .cyclicResLoan vis ℓ Α_c β₀ β τ'_f τ'_s v'_c →
      BC.Ty.Expand s b τ_f τ'_f →
      BC.Tys.Expand s b τ_s τ'_s →
      Expand s b v_c v'_c →
      Expand s b v v'
  | box : ∀ {v v' v₀ v'₀ : Value},
      v = .box v₀ →
      v' = .box v'₀ →
      Expand s b v₀ v'₀ →
      Expand s b v v'
  /-- An unfolded ADT: its type arguments record layout only. -/
  | adtCons : ∀ {v v' : Value} {T : String} {n : Nat}
      {αs : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool},
      v = .adt T n true αs τs vs ηs ζ φ →
      v' = .adt T n true αs τs vs' ηs ζ φ →
      (hlen : vs.length = vs'.length) →
      (∀ k (hk : k < vs.length), Expand s b vs[k] vs'[k]) →
      Expand s b v v'
  /-- A folded ADT. -/
  | adt : ∀ {v v' : Value} {T : String} {n : Nat}
      {αs αs' : Option AdtHeader} {τs τs' : List BC.Ty} {vs vs' : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool},
      v = .adt T n false αs τs vs ηs ζ φ →
      v' = .adt T n false αs' τs' vs' ηs ζ φ →
      Option.Rel (fun h h' => h'.1 = h.1 ∧ BC.Ty.Expand s b h.2 h'.2) αs αs' →
      BC.Tys.Expand s b τs τs' →
      (hlen : vs.length = vs'.length) →
      (∀ k (hk : k < vs.length), Expand s b vs[k] vs'[k]) →
      Expand s b v v'
  /-- A set of variants: its type arguments record layout only. The expansion is
      lifted pointwise to the optional field types of the other variants, through
      `Variants.lookup`, as in BC's `Ty.Expand.variants` (the bound `hk'` is
      Lean-only: it follows from the preceding length premise). -/
  | variants : ∀ {v v' : Value} {T : String} {n : Nat} {τs : List BC.Ty}
      {vs vs' : List Value} {V V' : List (Option (List BC.Ty))},
      v = .variants T n τs vs V →
      v' = .variants T n τs vs' V' →
      (hlen : vs.length = vs'.length) →
      (∀ k (hk : k < vs.length), Expand s b vs[k] vs'[k]) →
      V.length = V'.length →
      (∀ m, BC.Variants.lookup V m = none ↔ BC.Variants.lookup V' m = none) →
      (∀ m υs υs', BC.Variants.lookup V m = some υs ∧ BC.Variants.lookup V' m = some υs' →
        υs.length = υs'.length) →
      (∀ m υs υs', BC.Variants.lookup V m = some υs ∧ BC.Variants.lookup V' m = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length), BC.Ty.Expand s b υs[k] υs'[k]) →
      Expand s b v v'
  /-- A real bottom (`v? = ∅`). -/
  | botNone : ∀ {v v' : Value} {τ : BC.Ty},
      v = .bot none τ →
      v' = .bot none τ →
      Expand s b v v'
  /-- A value viewed at bottom type (`v? = v₀`). -/
  | botSome : ∀ {v v' v₀ v'₀ : Value} {τ : BC.Ty},
      v = .bot (some v₀) τ →
      v' = .bot (some v'₀) τ →
      Expand s b v₀ v'₀ →
      Expand s b v v'
  | fnPtr : ∀ {v v' : Value} {f : String} {τs : List BC.Ty}
      {τ_fn τ'_fn τ_fn_0 τ'_fn_0 : BC.Ty},
      v = .fnPtr f τs τ_fn τ_fn_0 →
      v' = .fnPtr f τs τ'_fn τ'_fn_0 →
      BC.Ty.Expand s b τ_fn τ'_fn →
      BC.Ty.Expand s b τ_fn_0 τ'_fn_0 →
      Expand s b v v'
  /-- `if s = s' then expand(s, b, v₀)`. -/
  | ifThenElseSame : ∀ {v v' : Value} {b' : Bool} {v₀ : Value} {τ_i_0 τ : BC.Ty},
      v = .ifThenElse s b' v₀ τ_i_0 τ →
      Expand s b v₀ v' →
      Expand s b v v'
  /-- `… else ite(s', b', expand(s, b, v₀), expand(s, b, τ_(i,0)), expand(s, b, τ))`. -/
  | ifThenElseOther : ∀ {v v' : Value} {s' : SymbolicId} {b' : Bool} {v₀ v'₀ : Value}
      {τ_i_0 τ'_i_0 τ τ' : BC.Ty},
      v = .ifThenElse s' b' v₀ τ_i_0 τ →
      s ≠ s' →
      v' = .ifThenElse s' b' v'₀ τ'_i_0 τ' →
      Expand s b v₀ v'₀ →
      BC.Ty.Expand s b τ_i_0 τ'_i_0 →
      BC.Ty.Expand s b τ τ' →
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
def latestFuture : BC.Ty → List BC.Ty → BC.Ty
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

/-- An LLBC^α environment: a list of bindings and frame delimiters, together with
    upward hidden constraints `Ω.up` (`η ≤ α` from hidden lifetimes to live lifetimes of `Γ`,
    `doc/Proofs/llbca.typ`, § Environments). -/
structure Env where
  elems : List EnvElem
  upConstraints : Finset BC.LftConstraint := ∅
  deriving Inhabited

/-- `Ω[up := U]`: replace the upward hidden constraints of `Ω` with `U`. -/
@[typst "ewithup" [true, true] false]
def Env.withUp (Ω : Env) (U : Finset BC.LftConstraint) : Env :=
  { elems := Ω.elems, upConstraints := U }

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
def Env.symbolicIds (Ω : Env) : Finset SymbolicId :=
  Ω.bindings.foldl (fun acc (_, v) => acc ∪ v.symbolicIds) ∅

def Env.substSymbolicIds (σ : SymbolicId → SymbolicId) (Ω : Env) : Env :=
  ⟨Ω.elems.map fun
    | .binding binder v => .binding binder (v.substSymbolicIds σ)
    | .frame => .frame,
    Ω.upConstraints⟩

/-- `Ω' = expand(s, b, Ω)`: symbolic value expansion lifted pointwise to the
    bindings of an environment (`Value.Expand`); the frames and upward hidden
    constraints are kept. -/
@[typst "jexpand" [true, true, true, true] false]
def Env.Expand (s : SymbolicId) (b : Bool) (Ω Ω' : Env) : Prop :=
  List.Forall₂
    (fun e e' =>
      (e = .frame ∧ e' = .frame) ∨
      ∃ binder v v', e = .binding binder v ∧ e' = .binding binder v' ∧
        Value.Expand s b v v')
    Ω.elems Ω'.elems ∧
  Ω'.upConstraints = Ω.upConstraints

/-- `Ω_cur`: the prefix of `Ω` up to, and not including, its first `Frame` — the
    *current frame*. -/
@[typst "ecurframe" [true] false]
def Env.curFrame (Ω : Env) : Env :=
  ⟨Ω.elems.takeWhile (fun e => match e with | .frame => false | _ => true), ∅⟩

/-- `Ω_out`: the elements of `Ω` that follow its first `Frame`. -/
@[typst "eoutframes" [true] false]
def Env.outFrames (Ω : Env) : Env :=
  ⟨(Ω.elems.dropWhile (fun e => match e with | .frame => false | _ => true)).drop 1, ∅⟩

def Env.loans (Ω : Env) : List LoanId :=
  Ω.bindings.flatMap (fun (_, v) => v.loans)

@[typst "loansOf" [true] false]
def Env.loanSet (Ω : Env) : Finset LoanId :=
  Ω.loans.toFinset

/-- `lifetimes(Ω)`: the lifetimes occurring in the bound values, including
    their embedded BC types and ignoring layout annotations. -/
@[typst "plfts" [true] false]
def Env.lifetimeSet (Ω : Env) : Finset Lifetime :=
  Ω.bindings.foldl
    (fun acc bv => acc ∪ bv.2.lifetimes) ∅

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
  ⟨Env.updateElems env.elems i τ, env.upConstraints⟩

/-- Prepend an anonymous binding `_ ↦ v` to the front of the environment. Used by the
    assignment rule, which moves the value being overwritten to a fresh anonymous binding. -/
@[typst "epushanon" [true, true] false]
def Env.pushAnon (env : Env) (v : Value) : Env :=
  ⟨.binding .anon v :: env.elems, env.upConstraints⟩

/-- Prepend an anonymous binding `_ ↦ v` to the front of the environment.
    Used to *hold* intermediate operand results (e.g. tuple components) and by
    `WellFormedVal`. -/
@[typst "econsanon" [true, true] false]
def Env.consAnon (v : Value) (env : Env) : Env :=
  ⟨.binding .anon v :: env.elems, env.upConstraints⟩

/-- Push a `Frame` on the environment: done when entering the body of a function. -/
@[typst "epushframe" [true] false]
def Env.pushFrame (env : Env) : Env :=
  ⟨.frame :: env.elems, env.upConstraints⟩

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
  ⟨Ω_c.elems ++ .frame :: Ω.elems, Ω_c.upConstraints ∪ Ω.upConstraints⟩

/-- `Ω.popFrame`: leave the body of a function.

    The bindings of the current frame are *kept*, as anonymous bindings, because
    they may still hold loans backing borrows that the caller received; only the
    `Frame` marker itself disappears, which is what gives the callee's locals
    back to the caller's frame. See `doc/Proofs/llbca.typ` (§ Statement
    evaluation). -/
@[typst "epopframe" [true] false]
def Env.popFrame (Ω : Env) : Env :=
  ⟨Env.popFrameElems Ω.elems, Ω.upConstraints⟩

/-- Prepend a list of anonymous *held* bindings to the front of the environment (the head of the
    list ends up at position `0`). Used to thread the stack of intermediate operand results
    through operand evaluation. -/
def Env.consAnonList : List Value → Env → Env
  | [], env => env
  | v :: vs, env => Env.consAnon v (Env.consAnonList vs env)

/-! ### DocGen annotations -/
attribute [typst "eframe"] EnvElem.frame
attribute [typst "ebinding" [true, true]] EnvElem.binding
-- Note: `DocGen/ToTypst.lean` renders `Env.mk es _` directly as `es`.
attribute [typst "llbcEnv" [true] false] Env.elems
attribute [typst "eup" [false] false] Env.upConstraints
attribute [typst "avlit" [true, true] true] Value.lit
attribute [typst "avvar" [true, true]] Value.var
attribute [typst "ttuple" [true] false] Value.tuple
attribute [typst "avml" [true, true, true, true, true, true]] Value.mutLoan
attribute [typst "avmb" [true, true, true, true, true, true]] Value.mutBorrow
attribute [typst "avdmb" [true, true, true, true, true, true]] Value.deadMutBorrow
attribute [typst "avcml" [true, true, true, true, true, true]] Value.cyclicMutLoan
attribute [typst "avcmb" [true, true, true, true, true, true, true, true]] Value.cyclicMutBorrow
attribute [typst "avpmb" [true, true, true, true, true, true, true]] Value.pinnedMutBorrow
attribute [typst "avvml" [true, true, true, true, true]] Value.virtualMutLoan
attribute [typst "avfml" [true, true]] Value.fakeMutLoan
attribute [typst "avsl" [true, true, true, true]] Value.shrLoan
attribute [typst "avsb" [true, true, true, true, true]] Value.shrBorrow
attribute [typst "avdsb" [true, true, true, true]] Value.deadShrBorrow
attribute [typst "avrb" [true, true, true, true, true, true, true, true, true, true]] Value.resBorrow
attribute [typst "avarb" [true, true, true, true, true]] Value.activatedResBorrow
attribute [typst "avcrb" [true, true, true, true, true, true, true, true]] Value.cyclicResBorrow
attribute [typst "avrl" [true, true, true, true, true, true, true, true, true, true, true]]
  Value.resLoan
attribute [typst "avarl" [true, true, true, true, true, true]] Value.activatedResLoan
attribute [typst "avcrl" [true, true, true, true, true, true, true, true]] Value.cyclicResLoan
attribute [typst "tbox" [true]] Value.box
attribute [typst "avadt" [true, true, true, true, true, true, true, true, true]] Value.adt
attribute [typst "avvariants" [true, true, true, true, true]] Value.variants
attribute [typst "avbot" [true, true] false] Value.bot
attribute [typst "avfnptr" [true, true, true, true] false] Value.fnPtr
attribute [typst "avite" [true, true, true, true, true] false] Value.ifThenElse
attribute [typst "lvbool" [false] false] BorrowCheck.BC.Literal.Val.bool
attribute [typst "lvint" [true, false] false] BorrowCheck.BC.Literal.Val.int

end BorrowCheck.LLBCA

end
