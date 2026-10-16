/-
  BorrowCheck.BC.Callable — the callability predicate on BC types

  See `doc/BC/09-callable.typ` for the canonical definition, and
  `doc/BC/14-adt.typ` for the `has Callable` marker of a type declaration.

  This lives in its own module, like `Moveable.lean`, because
  `DeclWellFormed.lean` needs callability to state the well-formedness of the
  `has Callable` marker, and must not depend on the evaluation judgements.
-/
module

public import BorrowCheck.BC.Declarations
public import BorrowCheck.BC.Subtyping

@[expose] public section

namespace BorrowCheck.BC

/-- Callability, parameterized by the predicate `live Γ α?` that the lifetimes
    occurring in the type must satisfy.

    `callable(𝒟, Δ, Γ, τ)` (`Value.Callable`) instantiates `live` with liveness
    `Γ ⊢ α?` (`LftLiveNonempty`, false at `∅`). The LLBCα well-formedness of a
    function pointer (`LLBCA.Value.WellFormed`) treats `∅` as live, and
    instantiates `live` with validity (`LftLiveOpt`). The binder of a function
    pointer is opened with fresh lifetimes, made live. -/
def Value.CallableAt (D : DeclCtx) (Δ : TyVarCtx) (live : LftCtx → Option LftVar → Prop)
    (Γ : LftCtx) : Value → Prop
  | .lit _ => True
  | .var a => TyVarCallable Δ a
  | .tuple τs => ∀ τ ∈ τs, τ.CallableAt D Δ live Γ
  | .mutBorrow α τ_p τ_c =>
      live Γ α ∧ τ_p.CallableAt D Δ live Γ ∧ τ_c.CallableAt D Δ live Γ
  | .shrBorrow α τ => live Γ α ∧ τ.CallableAt D Δ live Γ
  | .box τ => τ.CallableAt D Δ live Γ
  -- An ADT is callable only if its declaration has the `has Callable` marker;
  -- then all its type arguments must be callable.
  | .adt T αs τs =>
      ∃ T_d, D.HasTypeDecl T T_d ∧ T_d.hasCallable = true ∧
        (∀ α ∈ αs, live Γ α) ∧
        (∀ τ ∈ τs, τ.CallableAt D Δ live Γ)
  -- The type arguments of a constructor application only describe the layout.
  | .cons _ _ _ υs => ∀ υ ∈ υs, υ.CallableAt D Δ live Γ
  | .fnPtr n C τs τ =>
      ∃ βs : List Lifetime,
        Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes) ∧
        (∀ τ' ∈ τs, (τ'.openBody (βs.map some)).CallableAt D Δ live (Γ.addLives βs)) ∧
        (τ.openBody (βs.map some)).CallableAt D Δ live (Γ.addLives βs)
  -- loans, reserved borrows and loans, bottom, symbolic values and conditional
  -- types are not callable
  | .mutLoan .. | .shrLoan .. | .resBorrow .. | .resLoan .. | .bot _
  | .symbolic .. | .ifThenElse .. => False
  termination_by τ => τ.size
  decreasing_by value_size_decreasing

/-- `callable(𝒟, Δ, Γ, τ)`: `τ` is a type that a function can manipulate in its
    signature — it contains no `⊥`, loan, reserved borrow, symbolic value or
    conditional type, and all its lifetimes are live in `Γ`.
    See `doc/BC/09-callable.typ`. -/
@[typst "pcallable" [true, true, true, true] false]
def Value.Callable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ : Value) : Prop :=
  τ.CallableAt D Δ LftLiveNonempty Γ

end BorrowCheck.BC

end
