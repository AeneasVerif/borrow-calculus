/-
  BorrowCheck.BC.Callable — the callability predicate on BC types

  See `doc/BC/09-callable.typ` for the canonical definition, and
  `doc/BC/14-adt.typ` for the callability clause of a type declaration.

  This lives in its own module, like `Moveable.lean`, because
  `DeclWellFormed.lean` needs callability to state the well-formedness of a
  callability clause, and must not depend on the evaluation judgements.
-/
module

public import BorrowCheck.BC.Declarations
public import BorrowCheck.BC.Subtyping

@[expose] public section

namespace BorrowCheck.BC

/-- Callability, parameterized by the predicate `live` that the lifetimes
    occurring in the type must satisfy, and by the predicate `allLive` that the
    type arguments of an ADT must satisfy (all their lifetimes satisfy `live`).

    `callable(𝒟, Δ, Γ, τ)` (`Value.Callable`) instantiates `live` with liveness
    `Γ ⊢ α?` (`LftLiveNonempty`, false at `∅`) and `allLive` with `Γ ⊢ live(τ)`
    (`Value.AllLiveLifetimes`). The LLBCα well-formedness of a function pointer
    (`doc/Proofs/llbca.typ`, § Function pointers) uses the variant "where we
    consider `∅` as live", which instantiates `live` with `LftLiveOpt` and
    `allLive` with `Value.AllValidLifetimes`. -/
def Value.CallableAt (D : DeclCtx) (Δ : TyVarCtx) (live : Option Lifetime → Prop)
    (allLive : Value → Prop) : Value → Prop
  | .lit _ => True
  | .var a => TyVarCallable Δ a
  | .tuple τs => ∀ τ ∈ τs, τ.CallableAt D Δ live allLive
  | .mutBorrow α τ_p τ_c =>
      live α ∧ τ_p.CallableAt D Δ live allLive ∧ τ_c.CallableAt D Δ live allLive
  | .shrBorrow α τ => live α ∧ τ.CallableAt D Δ live allLive
  | .box τ => τ.CallableAt D Δ live allLive
  -- An ADT is callable only if its declaration has the `has Callable` marker;
  -- then every type argument must have live lifetimes, and only the type
  -- arguments of the parameters marked as callable have to be callable.
  | .adt T αs τs =>
      ∃ T_d, D.HasTypeDecl T T_d ∧ T_d.hasCallable = true ∧
        (∀ α ∈ αs, live α) ∧
        (∀ τ ∈ τs, allLive τ) ∧
        (∀ j (hj : j < τs.length), T_d.callableClause j = true →
          τs[j].CallableAt D Δ live allLive)
  -- The type arguments of a constructor application only describe the layout.
  | .cons _ _ _ υs => ∀ υ ∈ υs, υ.CallableAt D Δ live allLive
  | .fnPtr τs τ =>
      (∀ τ' ∈ τs, τ'.CallableAt D Δ live allLive) ∧ τ.CallableAt D Δ live allLive
  -- loans, reserved borrows and loans, bottom, symbolic values and conditional
  -- types are not callable
  | .mutLoan .. | .shrLoan .. | .resBorrow .. | .resLoan .. | .bot _
  | .symbolic .. | .ifThenElse .. => False
  termination_by τ => sizeOf τ
  decreasing_by
    all_goals
      simp only [Value.tuple.sizeOf_spec, Value.mutBorrow.sizeOf_spec,
        Value.shrBorrow.sizeOf_spec, Value.box.sizeOf_spec,
        Value.adt.sizeOf_spec, Value.cons.sizeOf_spec, Value.fnPtr.sizeOf_spec]
    all_goals
      first
        | omega
        | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)
        | (have := List.sizeOf_lt_of_mem (List.getElem_mem ‹_ < _›); omega)

/-- `callable(𝒟, Δ, Γ, τ)`: `τ` is a type that a function can manipulate in its
    signature — it contains no `⊥`, loan, reserved borrow, symbolic value or
    conditional type, and all its lifetimes are live in `Γ`.
    See `doc/BC/09-callable.typ`. -/
@[typst "pcallable" [true, true, true, true] false]
def Value.Callable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ : Value) : Prop :=
  τ.CallableAt D Δ (LftLiveNonempty Γ) (Value.AllLiveLifetimes Γ)

end BorrowCheck.BC

end
