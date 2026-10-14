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

/-- Callability, parameterized by the predicate `live` that the lifetimes
    occurring in the type must satisfy, given the list `A` of the arities of the
    function-pointer binders enclosing them (innermost first).

    `callable(𝒟, Δ, Γ, τ)` (`Value.Callable`) instantiates `live` with liveness
    `Γ ⊢ α?` (`LftLiveOrBound`, false at `∅`, true at a bound lifetime if and
    only if it refers to an enclosing binder). The LLBCα well-formedness of a
    function pointer (`LLBCA.Value.WellFormed`) treats `∅` as live, and
    instantiates `live` with `LftValidOrBound`. -/
def Value.CallableAt (D : DeclCtx) (Δ : TyVarCtx) (live : Option LftVar → List Nat → Prop) :
    Value → (A : List Nat := []) → Prop
  | .lit _, _ => True
  | .var a, _ => TyVarCallable Δ a
  | .tuple τs, A => ∀ τ ∈ τs, τ.CallableAt D Δ live A
  | .mutBorrow α τ_p τ_c, A =>
      live α A ∧ τ_p.CallableAt D Δ live A ∧ τ_c.CallableAt D Δ live A
  | .shrBorrow α τ, A => live α A ∧ τ.CallableAt D Δ live A
  | .box τ, A => τ.CallableAt D Δ live A
  -- An ADT is callable only if its declaration has the `has Callable` marker;
  -- then all its type arguments must be callable.
  | .adt T αs τs, A =>
      ∃ T_d, D.HasTypeDecl T T_d ∧ T_d.hasCallable = true ∧
        (∀ α ∈ αs, live α A) ∧
        (∀ τ ∈ τs, τ.CallableAt D Δ live A)
  -- The type arguments of a constructor application only describe the layout.
  | .cons _ _ _ υs, A => ∀ υ ∈ υs, υ.CallableAt D Δ live A
  -- The binder is not opened: the bodies are checked under the binder, whose
  -- arity is pushed on `A` (`doc/BC/09-callable.typ`). The constraints `C` are
  -- ignored.
  | .fnPtr n _ τs τ, A =>
      (∀ τ' ∈ τs, τ'.CallableAt D Δ live (n :: A)) ∧ τ.CallableAt D Δ live (n :: A)
  -- loans, reserved borrows and loans, bottom, symbolic values and conditional
  -- types are not callable
  | .mutLoan .., _ | .shrLoan .., _ | .resBorrow .., _ | .resLoan .., _ | .bot _, _
  | .symbolic .., _ | .ifThenElse .., _ => False
  termination_by τ _ => sizeOf τ
  decreasing_by
    all_goals
      simp only [Value.tuple.sizeOf_spec, Value.mutBorrow.sizeOf_spec,
        Value.shrBorrow.sizeOf_spec, Value.box.sizeOf_spec,
        Value.adt.sizeOf_spec, Value.cons.sizeOf_spec, Value.fnPtr.sizeOf_spec]
    all_goals
      first
        | omega
        | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

/-- `callable(𝒟, Δ, Γ, τ)`: `τ` is a type that a function can manipulate in its
    signature — it contains no `⊥`, loan, reserved borrow, symbolic value or
    conditional type, and all its lifetimes are live in `Γ` (a bound lifetime
    being live if and only if it refers to an enclosing binder).
    See `doc/BC/09-callable.typ`. -/
@[typst "pcallable" [true, true, true, true] false]
def Value.Callable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ : Value) : Prop :=
  τ.CallableAt D Δ (LftLiveOrBound Γ · ·)

end BorrowCheck.BC

end
