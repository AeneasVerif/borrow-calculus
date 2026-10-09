/-
  BorrowCheck.BC.Moveable — the moveability predicate on BC types

  See `doc/BC/09-operand.typ` (`Op-Move`) and `doc/BC/14-adt.typ` (the move
  clause of a type declaration) for the canonical definitions.

  This lives in its own module rather than beside `Op-Move` in `EvalRvalue.lean`
  because `DeclWellFormed.lean` needs moveability to state the well-formedness of
  a move clause, and must not depend on the evaluation judgements.
-/
module

public import BorrowCheck.BC.Declarations

@[expose] public section

namespace BorrowCheck.BC

mutual

@[typst "vmoveable" [true, true, true]]
def Value.isMoveable (D : DeclCtx) (Δ : TyVarCtx) : Value → Prop
  | .lit _ => True
  | .var name => TyVarMove Δ name
  | .tuple vs => Values.isMoveable D Δ vs
  | .mutBorrow .. => True
  | .shrBorrow .. => True
  | .resBorrow .. => True
  | .box _ => True
  -- A loan is moveable exactly when its lifetime is empty: a loan for a non-empty
  -- lifetime records an outstanding borrow, but a loan for `∅` can never be claimed,
  -- so the place simply holds `τ`.
  | .mutLoan α τ => α = none ∧ τ.isMoveable D Δ
  | .shrLoan α τ => α = none ∧ τ.isMoveable D Δ
  | .resLoan α _ _ β τ_f =>
      α = none ∧ β = none ∧ τ_f.isMoveable D Δ
  -- An ADT is moveable only if it declares a move clause, and then only the
  -- type parameters that the clause selects have to be moveable.
  | .adt T _ τs =>
      ∃ T_d C, D.HasTypeDecl T T_d ∧ T_d.move = some C ∧
        Values.isMoveableSel D Δ τs C
  -- A constructor application is moveable when all its fields are.
  | .cons _ _ _ υs => Values.isMoveable D Δ υs
  | .bot _ => True
  | .fnPtr .. => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.isMoveable D Δ ∧ τ₁.isMoveable D Δ

def Values.isMoveable (D : DeclCtx) (Δ : TyVarCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.isMoveable D Δ ∧ Values.isMoveable D Δ vs

/-- Moveability of the type parameters selected by a moveability clause.

    The two lists are walked in lockstep. Surplus type parameters (when the value
    carries more arguments than the clause has entries) impose no condition: this
    can only happen outside the well-formed regime, since `TypeDecl.Consistent`
    forces the clause to have one entry per type parameter and `Value.WellFormed`
    forces the arguments to have the declared arity. -/
def Values.isMoveableSel (D : DeclCtx) (Δ : TyVarCtx) :
    List Value → List Bool → Prop
  | [], _ => True
  | _ :: _, [] => True
  | v :: vs, b :: bs =>
      (b = true → v.isMoveable D Δ) ∧ Values.isMoveableSel D Δ vs bs

end

abbrev valuesMoveable (D : DeclCtx) (Δ : TyVarCtx) (vs : List Value) : Prop :=
  ∀ v ∈ vs, v.isMoveable D Δ
end BorrowCheck.BC

end
