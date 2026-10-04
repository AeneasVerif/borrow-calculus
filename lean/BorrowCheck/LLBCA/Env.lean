/-
  LLBC^α grammar definitions
-/
module

public import BorrowCheck.LLBC.Env
public import BorrowCheck.BC.Rvalue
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
  /-- Mutable borrow `MB ℓ α₀ α? (τ_p | v_cur)`. -/
  | mutBorrow : LoanId → Lifetime → Option Lifetime → BC.Value → Value → Value
  /-- Dead mutable borrow `DMB α? (τ_p | τ_c) v?`. -/
  | deadMutBorrow :
      Option Lifetime → BC.Value → BC.Value → Option Value → Value
  /-- Cyclic mutable loan `CML vis ℓ α? τ_f τs`: the loan half of a *cyclic*
      pair, produced by `ReorgEnd-MutableBorrow-Cyclic` when a mutable loan sits
      inside its own mutable borrow. It stores no value: the value that belongs
      here is the content of the matching cyclic mutable borrow, which place
      evaluation reaches through `PlaceProj-CyclicMutableLoan`. Unlike `ML` it
      carries no initial lifetime (the borrow has ended) and its current
      lifetime is optional. -/
  | cyclicMutLoan :
      Bool → LoanId → Option Lifetime → BC.Value → List BC.Value → Value
  /-- Cyclic mutable borrow `CMB ℓ β? (τ_p | τ_c) v_cur`: the borrow half of a
      cyclic pair. It is exactly a dead mutable borrow that still holds its
      value: it stores an optional (always dead) lifetime and its exact BC
      promise/current types, and **BC sees only those** — the retained LLBCα
      value `v_cur` is hidden from BC. The path judgements enter `v_cur` through
      the dedicated `PathElem.cycle` projection, while place evaluation may not
      (the borrow has ended). -/
  | cyclicMutBorrow :
      LoanId → Option Lifetime → BC.Value → BC.Value → Value → Value
  /-- Virtual mutable loan `VML α₀ α v τ_f τs`. -/
  | virtualMutLoan :
      Lifetime → Lifetime → Value → BC.Value → List BC.Value → Value
  /-- Fake mutable loan `FML α? v`, representing `Subtype-MutableLoan-Same`. -/
  | fakeMutLoan : Option Lifetime → Value → Value
  /-- Shared loan `SL vis ℓ α? v`: as for mutable loans, `vis` records whether
      the loan is *visible*, i.e. whether BC sees it as a shared loan at all
      (`ToBc-SharedLoan-Visible`/`-Hidden`). Unlike a hidden mutable loan, a
      hidden shared loan is not tied to a dead lifetime: it is justified by an
      enclosing *visible* shared loan of a longer lifetime that subsumes it,
      exactly as BC's `Subtype-SharedLoan-Subsumed` requires. -/
  | shrLoan : Bool → LoanId → Option Lifetime → Value → Value
  /-- Shared borrow `SB ℓ P α₀ τ₀ α? τ`. -/
  | shrBorrow :
      LoanId → Projs → Lifetime → BC.Value → Option Lifetime → BC.Value → Value
  /-- Dead shared borrow `DSB α? τ v?`. -/
  | deadShrBorrow : Option Lifetime → BC.Value → Option Value → Value
  /-- `res` selects the reserved BC view; otherwise BC sees a mutable borrow.
      The mutable view requires a dead current reservation lifetime. -/
  | resBorrow : Bool → LoanId → Lifetime → Lifetime → BC.Value → List BC.Value →
      Lifetime → Option Lifetime → BC.Value → Value
  | activatedResBorrow :
      Option Lifetime → BC.Value → Option Lifetime → BC.Value → Value → Value
  | cyclicResBorrow :
      LoanId → Lifetime → Option Lifetime → BC.Value → BC.Value → List BC.Value → Value
  /-- `res` selects the reserved BC view; otherwise `vis` selects a mutable
      loan or its bare latest future. Both flags leave the payload in place.
      The initial future lifetime is concrete; the current future is optional. -/
  | resLoan : Bool → LoanId → Lifetime → Option Lifetime → BC.Value → Value →
      Bool → Lifetime → Option Lifetime → BC.Value → List BC.Value → Value
  | activatedResLoan :
      Option Lifetime → BC.Value → BC.Value → Option Lifetime → BC.Value → Value → Value
  /-- A CRL/CRB pair uses one identifier; CRL retains the whole borrow's current value. -/
  | cyclicResLoan :
      Bool → LoanId → Lifetime → Lifetime → BC.Value → List BC.Value → Value → Value
  | box : Value → Value
  /-- ADT `Adt T n cons (α?⃗)? τ⃗ υ⃗`: the constructor index `n`, retained even
      when folded, the `cons` boolean recording whether BC should
      see this as a constructor application rather than a folded ADT, the
      optional lifetime list, type arguments, and field values.
      Well-formedness requires `cons = true ↔ αs? = none`; unfolded type
      arguments record layout only. -/
  | adt : String → Nat → Bool →
      Option (List (Option Lifetime)) → List BC.Value →
      List Value → Value
  /-- Bottom `⊥(v?, τ)`: `none` is a real bottom; `some v` is a value viewed at bottom type. -/
  | bot : Option Value → BC.Value → Value
  | ifThenElse : SymbolId → Bool → Value → BC.Value → Value
  deriving Inhabited

mutual
/-- Loan identifiers occurring in a value, including values hidden by virtual wrappers. -/
def Value.loans : Value → List LoanId
  | .lit _ _ => []
  | .var _ v => v.loans
  | .tuple vs => Values.loans vs
  | .mutLoan _ ℓ _ _ _ _ => [ℓ]
  | .mutBorrow ℓ _ _ _ v_cur => ℓ :: v_cur.loans
  | .deadMutBorrow _ _ _ none => []
  | .deadMutBorrow _ _ _ (some v) => v.loans
  | .cyclicMutLoan _ ℓ _ _ _ => [ℓ]
  | .cyclicMutBorrow ℓ _ _ _ v_cur => ℓ :: v_cur.loans
  | .virtualMutLoan _ _ v _ _ => v.loans
  | .fakeMutLoan _ v => v.loans
  | .shrLoan _ ℓ _ v => ℓ :: v.loans
  | .shrBorrow ℓ _ _ _ _ _ => [ℓ]
  | .deadShrBorrow _ _ none => []
  | .deadShrBorrow _ _ (some v) => v.loans
  | .resBorrow _ ℓ _ _ _ _ _ _ _ => [ℓ]
  | .activatedResBorrow _ _ _ _ v => v.loans
  | .cyclicResBorrow ℓ _ _ _ _ _ => [ℓ]
  | .resLoan _ ℓ _ _ _ v _ _ _ _ _ => ℓ :: v.loans
  | .activatedResLoan _ _ _ _ _ v => v.loans
  | .cyclicResLoan _ ℓ _ _ _ _ v => ℓ :: v.loans
  | .box v => v.loans
  | .adt _ _ _ _ _ vs => Values.loans vs
  | .bot none _ => []
  | .bot (some v) _ => v.loans
  | .ifThenElse _ _ v _ => v.loans

def Values.loans : List Value → List LoanId
  | [] => []
  | v :: vs => v.loans ++ Values.loans vs
end

@[typst "loansOf" [true] false]
def Value.loanSet (v : Value) : Finset LoanId :=
  v.loans.toFinset

/-- The identifier of the *loan* a value is, if it is one.

    Mutable, shared, reserved, and cyclic loans all live in the same
    namespace: an identifier designates at most one loan, of one kind. -/
def Value.loanId : Value → Option LoanId
  | .mutLoan _ ℓ _ _ _ _ => some ℓ
  | .cyclicMutLoan _ ℓ _ _ _ => some ℓ
  | .shrLoan _ ℓ _ _ => some ℓ
  | .resLoan _ ℓ _ _ _ _ _ _ _ _ _ => some ℓ
  | .cyclicResLoan _ ℓ _ _ _ _ _ => some ℓ
  | _ => none

/-- The identifier of the *mutable borrow* a value is, if it is one.

    Ordinary, reserved, and cyclic borrows share one namespace. Shared borrows are
    deliberately excluded: several shared borrows may name the same shared loan.
    A shared borrow can still not share its identifier with a mutable borrow,
    because both would have to designate a loan of their own kind and
    `Value.loanId` is unique. -/
def Value.mutBorrowId : Value → Option LoanId
  | .mutBorrow ℓ _ _ _ _ => some ℓ
  | .cyclicMutBorrow ℓ _ _ _ _ => some ℓ
  | .resBorrow _ ℓ _ _ _ _ _ _ _ => some ℓ
  | .cyclicResBorrow ℓ _ _ _ _ _ => some ℓ
  | _ => none

/-- The singleton set of an optional lifetime, or the empty set for `none`. -/
def optionalLifetimeSet : Option Lifetime → Finset Lifetime
  | none => ∅
  | some α => {α}

/-- Lifetimes occurring in an LLBC^α value, ignoring bottom and constructor layout annotations. -/
def Value.lifetimes : Value → Finset Lifetime
  | .lit _ _ => ∅
  | .var _ v => v.lifetimes
  | .tuple vs => vs.foldl (fun acc v => acc ∪ v.lifetimes) ∅
  | .mutLoan _ _ α₀ α τ_f τs =>
      {α₀, α} ∪ τ_f.lifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .mutBorrow _ α₀ α τ_p v =>
      {α₀} ∪ optionalLifetimeSet α ∪ τ_p.lifetimes ∪ v.lifetimes
  | .deadMutBorrow α τ_p τ_c none =>
      optionalLifetimeSet α ∪ τ_p.lifetimes ∪ τ_c.lifetimes
  | .deadMutBorrow α τ_p τ_c (some v) =>
      optionalLifetimeSet α ∪ τ_p.lifetimes ∪ τ_c.lifetimes ∪ v.lifetimes
  | .cyclicMutLoan _ _ α τ_f τs =>
      optionalLifetimeSet α ∪ τ_f.lifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .cyclicMutBorrow _ β τ_p τ_c v =>
      optionalLifetimeSet β ∪ τ_p.lifetimes ∪ τ_c.lifetimes ∪ v.lifetimes
  | .virtualMutLoan α₀ α v τ_f τs =>
      {α₀, α} ∪
        v.lifetimes ∪ τ_f.lifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .fakeMutLoan α v => optionalLifetimeSet α ∪ v.lifetimes
  | .shrLoan _ _ α v => optionalLifetimeSet α ∪ v.lifetimes
  | .shrBorrow _ _ α₀ τ₀ α τ =>
      {α₀} ∪ τ₀.lifetimes ∪ optionalLifetimeSet α ∪ τ.lifetimes
  | .adt _ _ cons αs? τs vs =>
      (if cons then ∅ else
        (αs?.toList.flatten.flatMap Option.toList).toFinset ∪
          τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅) ∪
      vs.foldl (fun acc v => acc ∪ v.lifetimes) ∅
  | .deadShrBorrow α τ none => optionalLifetimeSet α ∪ τ.lifetimes
  | .deadShrBorrow α τ (some v) =>
      optionalLifetimeSet α ∪ τ.lifetimes ∪ v.lifetimes
  | .resBorrow _ _ α₀ α τ_p τs β₀ β τ_f =>
      {α₀, α, β₀} ∪ optionalLifetimeSet β ∪ τ_p.lifetimes ∪
        τ_f.lifetimes ∪ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .activatedResBorrow α τ_p β τ_f v_b =>
      optionalLifetimeSet α ∪ optionalLifetimeSet β ∪
        τ_p.lifetimes ∪ τ_f.lifetimes ∪ v_b.lifetimes
  | .cyclicResBorrow _ β₀ β τ_f τ_p τs =>
      {β₀} ∪ optionalLifetimeSet β ∪ τ_f.lifetimes ∪ τ_p.lifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .resLoan _ _ α₀ α τ_p v_c _ β₀ β τ_f τs =>
      {α₀, β₀} ∪ optionalLifetimeSet α ∪ optionalLifetimeSet β ∪ τ_p.lifetimes ∪
        v_c.lifetimes ∪ τ_f.lifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      optionalLifetimeSet α ∪ optionalLifetimeSet β ∪
        τ_p.lifetimes ∪ τ_c.lifetimes ∪ τ_f.lifetimes ∪ v_l.lifetimes
  | .cyclicResLoan _ _ β₀ β τ_f τs v_c =>
      {β₀, β} ∪ τ_f.lifetimes ∪ v_c.lifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅
  | .box v => v.lifetimes
  | .bot none _ => ∅
  | .bot (some v) _ => v.lifetimes
  | .ifThenElse _ _ v τ => v.lifetimes ∪ τ.lifetimes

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
  | .mutBorrow _ α₀ α τ_p v =>
      {α₀} ∪ optionalLifetimeSet α ∪ τ_p.allLifetimes ∪ v.allLifetimes
  | .deadMutBorrow α τ_p τ_c none =>
      optionalLifetimeSet α ∪ τ_p.allLifetimes ∪ τ_c.allLifetimes
  | .deadMutBorrow α τ_p τ_c (some v) =>
      optionalLifetimeSet α ∪ τ_p.allLifetimes ∪ τ_c.allLifetimes ∪
        v.allLifetimes
  | .cyclicMutLoan _ _ α τ_f τs =>
      optionalLifetimeSet α ∪ τ_f.allLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .cyclicMutBorrow _ β τ_p τ_c v =>
      optionalLifetimeSet β ∪ τ_p.allLifetimes ∪ τ_c.allLifetimes ∪
        v.allLifetimes
  | .virtualMutLoan α₀ α v τ_f τs =>
      {α₀, α} ∪ v.allLifetimes ∪ τ_f.allLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .fakeMutLoan α v => optionalLifetimeSet α ∪ v.allLifetimes
  | .shrLoan _ _ α v => optionalLifetimeSet α ∪ v.allLifetimes
  | .shrBorrow _ _ α₀ τ₀ α τ =>
      {α₀} ∪ τ₀.allLifetimes ∪ optionalLifetimeSet α ∪ τ.allLifetimes
  | .adt _ _ _ αs? τs vs =>
      (αs?.toList.flatten.flatMap Option.toList).toFinset ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∪
        vs.foldl (fun acc v => acc ∪ v.allLifetimes) ∅
  | .deadShrBorrow α τ none => optionalLifetimeSet α ∪ τ.allLifetimes
  | .deadShrBorrow α τ (some v) =>
      optionalLifetimeSet α ∪ τ.allLifetimes ∪ v.allLifetimes
  | .resBorrow _ _ α₀ α τ_p τs β₀ β τ_f =>
      {α₀, α, β₀} ∪ optionalLifetimeSet β ∪ τ_p.allLifetimes ∪
        τ_f.allLifetimes ∪ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .activatedResBorrow α τ_p β τ_f v_b =>
      optionalLifetimeSet α ∪ optionalLifetimeSet β ∪
        τ_p.allLifetimes ∪ τ_f.allLifetimes ∪ v_b.allLifetimes
  | .cyclicResBorrow _ β₀ β τ_f τ_p τs =>
      {β₀} ∪ optionalLifetimeSet β ∪ τ_f.allLifetimes ∪ τ_p.allLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .resLoan _ _ α₀ α τ_p v_c _ β₀ β τ_f τs =>
      {α₀, β₀} ∪ optionalLifetimeSet α ∪ optionalLifetimeSet β ∪ τ_p.allLifetimes ∪
        v_c.allLifetimes ∪ τ_f.allLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      optionalLifetimeSet α ∪ optionalLifetimeSet β ∪
        τ_p.allLifetimes ∪ τ_c.allLifetimes ∪ τ_f.allLifetimes ∪ v_l.allLifetimes
  | .cyclicResLoan _ _ β₀ β τ_f τs v_c =>
      {β₀, β} ∪ τ_f.allLifetimes ∪ v_c.allLifetimes ∪
        τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅
  | .box v => v.allLifetimes
  | .bot none τ => τ.allLifetimes
  | .bot (some v) τ => τ.allLifetimes ∪ v.allLifetimes
  | .ifThenElse _ _ v τ => v.allLifetimes ∪ τ.allLifetimes

/-- Symbols in all concrete payloads and non-layout BC annotations. -/
@[typst "symbof" [true] false]
def Value.symbols : Value → Finset SymbolId
  | .lit none _ => ∅
  | .lit (some (s, _)) _ => {s}
  | .var _ v | .fakeMutLoan _ v | .shrLoan _ _ _ v | .box v => v.symbols
  | .tuple vs => vs.foldl (fun acc v => acc ∪ v.symbols) ∅
  | .mutLoan _ _ _ _ τ_f τs | .cyclicMutLoan _ _ _ τ_f τs =>
      τ_f.symbols ∪ τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅
  | .mutBorrow _ _ _ τ_p v => τ_p.symbols ∪ v.symbols
  | .deadMutBorrow _ τ_p τ_c none => τ_p.symbols ∪ τ_c.symbols
  | .deadMutBorrow _ τ_p τ_c (some v) | .cyclicMutBorrow _ _ τ_p τ_c v =>
      τ_p.symbols ∪ τ_c.symbols ∪ v.symbols
  | .virtualMutLoan _ _ v τ_f τs =>
      v.symbols ∪ τ_f.symbols ∪ τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅
  | .shrBorrow _ _ _ τ₀ _ τ => τ₀.symbols ∪ τ.symbols
  | .deadShrBorrow _ τ none => τ.symbols
  | .deadShrBorrow _ τ (some v) => τ.symbols ∪ v.symbols
  | .resBorrow _ _ _ _ τ_p τs _ _ τ_f | .cyclicResBorrow _ _ _ τ_f τ_p τs =>
      τ_p.symbols ∪ τ_f.symbols ∪ τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅
  | .activatedResBorrow _ τ_p _ τ_f v =>
      τ_p.symbols ∪ τ_f.symbols ∪ v.symbols
  | .resLoan _ _ _ _ τ_p v _ _ _ τ_f τs =>
      τ_p.symbols ∪ v.symbols ∪ τ_f.symbols ∪
        τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅
  | .activatedResLoan _ τ_p τ_c _ τ_f v =>
      τ_p.symbols ∪ τ_c.symbols ∪ τ_f.symbols ∪ v.symbols
  | .cyclicResLoan _ _ _ _ τ_f τs v =>
      τ_f.symbols ∪ τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅ ∪ v.symbols
  | .adt _ _ cons _ τs vs =>
      (if cons then ∅ else τs.foldl (fun acc τ => acc ∪ τ.symbols) ∅) ∪
        vs.foldl (fun acc v => acc ∪ v.symbols) ∅
  | .bot none _ => ∅
  | .bot (some v) _ => v.symbols
  | .ifThenElse s _ v τ => {s} ∪ v.symbols ∪ τ.symbols

/-- Rename physical identities and non-layout annotations without changing runtime data. -/
def Value.substSymbols (σ : SymbolId → SymbolId) : Value → Value
  | .lit q v_lit => .lit (q.map fun (s, vis) => (σ s, vis)) v_lit
  | .var a v => .var a (v.substSymbols σ)
  | .tuple vs => .tuple (vs.map (Value.substSymbols σ))
  | .mutLoan vis ℓ α₀ α τ_f τs =>
      .mutLoan vis ℓ α₀ α (τ_f.substSymbols σ) (τs.map (BC.Value.substSymbols σ))
  | .mutBorrow ℓ α₀ α τ_p v =>
      .mutBorrow ℓ α₀ α (τ_p.substSymbols σ) (v.substSymbols σ)
  | .deadMutBorrow α τ_p τ_c none =>
      .deadMutBorrow α (τ_p.substSymbols σ) (τ_c.substSymbols σ) none
  | .deadMutBorrow α τ_p τ_c (some v) =>
      .deadMutBorrow α (τ_p.substSymbols σ) (τ_c.substSymbols σ)
        (some (v.substSymbols σ))
  | .cyclicMutLoan vis ℓ α τ_f τs =>
      .cyclicMutLoan vis ℓ α (τ_f.substSymbols σ) (τs.map (BC.Value.substSymbols σ))
  | .cyclicMutBorrow ℓ α τ_p τ_c v =>
      .cyclicMutBorrow ℓ α (τ_p.substSymbols σ) (τ_c.substSymbols σ) (v.substSymbols σ)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α (v.substSymbols σ) (τ_f.substSymbols σ)
        (τs.map (BC.Value.substSymbols σ))
  | .fakeMutLoan α v => .fakeMutLoan α (v.substSymbols σ)
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α (v.substSymbols σ)
  | .shrBorrow ℓ P α₀ τ₀ α τ =>
      .shrBorrow ℓ P α₀ (τ₀.substSymbols σ) α (τ.substSymbols σ)
  | .deadShrBorrow α τ none => .deadShrBorrow α (τ.substSymbols σ) none
  | .deadShrBorrow α τ (some v) =>
      .deadShrBorrow α (τ.substSymbols σ) (some (v.substSymbols σ))
  | .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f =>
      .resBorrow res ℓ α₀ α (τ_p.substSymbols σ) (τs.map (BC.Value.substSymbols σ))
        β₀ β (τ_f.substSymbols σ)
  | .activatedResBorrow α τ_p β τ_f v =>
      .activatedResBorrow α (τ_p.substSymbols σ) β (τ_f.substSymbols σ) (v.substSymbols σ)
  | .cyclicResBorrow ℓ β₀ β τ_f τ_p τs =>
      .cyclicResBorrow ℓ β₀ β (τ_f.substSymbols σ) (τ_p.substSymbols σ)
        (τs.map (BC.Value.substSymbols σ))
  | .resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      .resLoan res ℓ α₀ α (τ_p.substSymbols σ) (v.substSymbols σ)
        vis β₀ β (τ_f.substSymbols σ) (τs.map (BC.Value.substSymbols σ))
  | .activatedResLoan α τ_p τ_c β τ_f v =>
      .activatedResLoan α (τ_p.substSymbols σ) (τ_c.substSymbols σ) β
        (τ_f.substSymbols σ) (v.substSymbols σ)
  | .cyclicResLoan vis ℓ β₀ β τ_f τs v =>
      .cyclicResLoan vis ℓ β₀ β (τ_f.substSymbols σ) (τs.map (BC.Value.substSymbols σ))
        (v.substSymbols σ)
  | .box v => .box (v.substSymbols σ)
  | .adt T n cons αs τs vs =>
      .adt T n cons αs (if cons then τs else τs.map (BC.Value.substSymbols σ))
        (vs.map (Value.substSymbols σ))
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some (v.substSymbols σ)) τ
  | .ifThenElse s b v τ => .ifThenElse (σ s) b (v.substSymbols σ) (τ.substSymbols σ)

/-- `expand(s, b, v)`: apply BC's `expand` to the types which appear at a current
    position of the BC image of `v` (and to the initial views of shared borrows), and
    turn the visible Boolean literals annotated with `s` into transparent literals
    whose annotation is hidden. Hidden values (absent from the BC image), fake mutable
    loans (whose content appears in a future type in BC) and values whose BC image is
    an ended mutable borrow are not traversed. -/
@[typst "pexpand" [true, true, true] false]
def Value.expand (s : SymbolId) (b : Bool) : Value → Value
  | .lit (some (s', true)) l =>
      if s = s' ∧ l.lit.isBool then .lit (some (s', false)) ⟨true, l.lit⟩
      else .lit (some (s', true)) l
  | .lit q l => .lit q l
  | .var a v => .var a v
  | .tuple vs => .tuple (vs.map (expand s b))
  | .mutLoan true ℓ α₀ α τ_f τs => .mutLoan true ℓ α₀ α τ_f τs
  | .mutLoan false ℓ α₀ α τ_f τs =>
      .mutLoan false ℓ α₀ α (τ_f.expand s b) (τs.map (BC.Value.expand s b))
  | .mutBorrow ℓ α₀ none τ_p v => .mutBorrow ℓ α₀ none τ_p v
  | .mutBorrow ℓ α₀ (some α) τ_p v => .mutBorrow ℓ α₀ (some α) τ_p (expand s b v)
  | .deadMutBorrow none τ_p τ_c v => .deadMutBorrow none τ_p τ_c v
  | .deadMutBorrow (some α) τ_p τ_c v => .deadMutBorrow (some α) τ_p (τ_c.expand s b) v
  | .cyclicMutLoan true ℓ α τ_f τs => .cyclicMutLoan true ℓ α τ_f τs
  | .cyclicMutLoan false ℓ α τ_f τs =>
      .cyclicMutLoan false ℓ α (τ_f.expand s b) (τs.map (BC.Value.expand s b))
  | .cyclicMutBorrow ℓ none τ_p τ_c v => .cyclicMutBorrow ℓ none τ_p τ_c v
  | .cyclicMutBorrow ℓ (some α) τ_p τ_c v =>
      .cyclicMutBorrow ℓ (some α) τ_p (τ_c.expand s b) v
  | .virtualMutLoan α₀ α v τ_f τs => .virtualMutLoan α₀ α v τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α v
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α (expand s b v)
  | .shrBorrow ℓ P α₀ τ₀ α τ =>
      .shrBorrow ℓ P α₀ (τ₀.expand s b) α (τ.expand s b)
  | .deadShrBorrow α τ v => .deadShrBorrow α (τ.expand s b) v
  | .resBorrow true ℓ α₀ α τ_p τs β₀ β τ_f => .resBorrow true ℓ α₀ α τ_p τs β₀ β τ_f
  | .resBorrow false ℓ α₀ α τ_p τs β₀ none τ_f => .resBorrow false ℓ α₀ α τ_p τs β₀ none τ_f
  | .resBorrow false ℓ α₀ α τ_p τs β₀ (some β) τ_f =>
      .resBorrow false ℓ α₀ α (τ_p.expand s b) (τs.map (BC.Value.expand s b)) β₀ (some β)
        τ_f
  | .activatedResBorrow α τ_p β τ_f v => .activatedResBorrow α τ_p β τ_f v
  | .cyclicResBorrow ℓ β₀ none τ_f τ_p τs => .cyclicResBorrow ℓ β₀ none τ_f τ_p τs
  | .cyclicResBorrow ℓ β₀ (some β) τ_f τ_p τs =>
      .cyclicResBorrow ℓ β₀ (some β) τ_f (τ_p.expand s b) (τs.map (BC.Value.expand s b))
  | .resLoan true ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      .resLoan true ℓ α₀ α τ_p (expand s b v) vis β₀ β τ_f τs
  | .resLoan false ℓ α₀ α τ_p v true β₀ β τ_f τs =>
      .resLoan false ℓ α₀ α τ_p v true β₀ β τ_f τs
  | .resLoan false ℓ α₀ α τ_p v false β₀ β τ_f τs =>
      .resLoan false ℓ α₀ α τ_p v false β₀ β (τ_f.expand s b)
        (τs.map (BC.Value.expand s b))
  | .activatedResLoan α τ_p τ_c β τ_f v =>
      .activatedResLoan α τ_p (τ_c.expand s b) β τ_f v
  | .cyclicResLoan true ℓ β₀ β τ_f τs v => .cyclicResLoan true ℓ β₀ β τ_f τs v
  | .cyclicResLoan false ℓ β₀ β τ_f τs v =>
      .cyclicResLoan false ℓ β₀ β (τ_f.expand s b) (τs.map (BC.Value.expand s b)) v
  | .box v => .box (expand s b v)
  | .adt T n true αs τs vs => .adt T n true αs τs (vs.map (expand s b))
  | .adt T n false αs τs vs => .adt T n false αs τs vs
  | .bot v τ => .bot v τ
  | .ifThenElse s' b' v τ => .ifThenElse s' b' (expand s b v) (τ.expand s b)

/-- Simplify conditional guards, including hidden payloads and non-layout types. -/
@[typst "simpifs" [true, true, true] false]
def Value.simpIfs (s : SymbolId) (b : Bool) : Value → Value
  | .lit q v_lit => .lit q v_lit
  | .var a v => .var a (simpIfs s b v)
  | .tuple vs => .tuple (vs.map (simpIfs s b))
  | .mutLoan vis ℓ α₀ α τ_f τs =>
      .mutLoan vis ℓ α₀ α (τ_f.simpIfs s b) (τs.map (BC.Value.simpIfs s b))
  | .mutBorrow ℓ α₀ α τ_p v =>
      .mutBorrow ℓ α₀ α (τ_p.simpIfs s b) (simpIfs s b v)
  | .deadMutBorrow α τ_p τ_c none =>
      .deadMutBorrow α (τ_p.simpIfs s b) (τ_c.simpIfs s b) none
  | .deadMutBorrow α τ_p τ_c (some v) =>
      .deadMutBorrow α (τ_p.simpIfs s b) (τ_c.simpIfs s b)
        (some (simpIfs s b v))
  | .cyclicMutLoan vis ℓ α τ_f τs =>
      .cyclicMutLoan vis ℓ α (τ_f.simpIfs s b) (τs.map (BC.Value.simpIfs s b))
  | .cyclicMutBorrow ℓ α τ_p τ_c v =>
      .cyclicMutBorrow ℓ α (τ_p.simpIfs s b) (τ_c.simpIfs s b) (simpIfs s b v)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α (simpIfs s b v) (τ_f.simpIfs s b)
        (τs.map (BC.Value.simpIfs s b))
  | .fakeMutLoan α v => .fakeMutLoan α (simpIfs s b v)
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α (simpIfs s b v)
  | .shrBorrow ℓ P α₀ τ₀ α τ =>
      .shrBorrow ℓ P α₀ (τ₀.simpIfs s b) α (τ.simpIfs s b)
  | .deadShrBorrow α τ none => .deadShrBorrow α (τ.simpIfs s b) none
  | .deadShrBorrow α τ (some v) =>
      .deadShrBorrow α (τ.simpIfs s b) (some (simpIfs s b v))
  | .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f =>
      .resBorrow res ℓ α₀ α (τ_p.simpIfs s b) (τs.map (BC.Value.simpIfs s b))
        β₀ β (τ_f.simpIfs s b)
  | .activatedResBorrow α τ_p β τ_f v =>
      .activatedResBorrow α (τ_p.simpIfs s b) β (τ_f.simpIfs s b) (simpIfs s b v)
  | .cyclicResBorrow ℓ β₀ β τ_f τ_p τs =>
      .cyclicResBorrow ℓ β₀ β (τ_f.simpIfs s b) (τ_p.simpIfs s b)
        (τs.map (BC.Value.simpIfs s b))
  | .resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      .resLoan res ℓ α₀ α (τ_p.simpIfs s b) (simpIfs s b v)
        vis β₀ β (τ_f.simpIfs s b) (τs.map (BC.Value.simpIfs s b))
  | .activatedResLoan α τ_p τ_c β τ_f v =>
      .activatedResLoan α (τ_p.simpIfs s b) (τ_c.simpIfs s b) β
        (τ_f.simpIfs s b) (simpIfs s b v)
  | .cyclicResLoan vis ℓ β₀ β τ_f τs v =>
      .cyclicResLoan vis ℓ β₀ β (τ_f.simpIfs s b) (τs.map (BC.Value.simpIfs s b))
        (simpIfs s b v)
  | .box v => .box (simpIfs s b v)
  | .adt T n cons αs τs vs =>
      .adt T n cons αs (if cons then τs else τs.map (BC.Value.simpIfs s b))
        (vs.map (simpIfs s b))
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some (simpIfs s b v)) τ
  | .ifThenElse s' b' v τ =>
      if s = s' then simpIfs s b v
      else .ifThenElse s' b' (simpIfs s b v) (τ.simpIfs s b)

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

/-- `expand` on the elements of an environment: only the named bindings of the
    current frame (the prefix before the first `Frame`) are expanded. -/
def EnvElem.expandCurrent (s : SymbolId) (b : Bool) : List EnvElem → List EnvElem
  | [] => []
  | .frame :: rest => .frame :: rest
  | .binding (.named x) v :: rest =>
      .binding (.named x) (v.expand s b) :: expandCurrent s b rest
  | .binding .anon v :: rest => .binding .anon v :: expandCurrent s b rest

@[typst "pexpand" [true, true, true] false]
def Env.expand (s : SymbolId) (b : Bool) (Ω : Env) : Env :=
  ⟨EnvElem.expandCurrent s b Ω.elems⟩

@[typst "simpifs" [true, true, true] false]
def Env.simpIfs (s : SymbolId) (b : Bool) (Ω : Env) : Env :=
  ⟨Ω.elems.map fun
    | .binding binder v => .binding binder (v.simpIfs s b)
    | .frame => .frame⟩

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
attribute [typst "avmb" [true, true, true, true, true]] Value.mutBorrow
attribute [typst "avdmb" [true, true, true, true]] Value.deadMutBorrow
attribute [typst "avcml" [true, true, true, true, true]] Value.cyclicMutLoan
attribute [typst "avcmb" [true, true, true, true, true]] Value.cyclicMutBorrow
attribute [typst "avvml" [true, true, true, true, true]] Value.virtualMutLoan
attribute [typst "avfml" [true, true]] Value.fakeMutLoan
attribute [typst "avsl" [true, true, true, true]] Value.shrLoan
attribute [typst "avsb" [true, false, true, true, true, true]] Value.shrBorrow
attribute [typst "avdsb" [true, true, true]] Value.deadShrBorrow
attribute [typst "avrb" [true, true, true, true, true, true, true, true, true]] Value.resBorrow
attribute [typst "avarb" [true, true, true, true, true]] Value.activatedResBorrow
attribute [typst "avcrb" [true, true, true, true, true, true]] Value.cyclicResBorrow
attribute [typst "avrl" [true, true, true, true, true, true, true, true, true, true, true]]
  Value.resLoan
attribute [typst "avarl" [true, true, true, true, true, true]] Value.activatedResLoan
attribute [typst "avcrl" [true, true, true, true, true, true, true]] Value.cyclicResLoan
attribute [typst "tbox" [true]] Value.box
attribute [typst "avadt" [true, true, true, true, true, true]] Value.adt
attribute [typst "avbot" [true, true] false] Value.bot
attribute [typst "avite" [true, true, true, true] false] Value.ifThenElse
attribute [typst "lvbool" [false] false] BorrowCheck.BC.Literal.Val.bool
attribute [typst "lvu32" [false] false] BorrowCheck.BC.Literal.Val.u32
attribute [typst "lvi32" [false] false] BorrowCheck.BC.Literal.Val.i32

end BorrowCheck.LLBCA

end
