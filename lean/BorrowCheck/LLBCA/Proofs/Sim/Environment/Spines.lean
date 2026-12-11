module

public import BorrowCheck.LLBCA.Path

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Spines of a value (proof layer)

The path shapes along which the ⊥-wrap walk and the deep crossability of
`Environment/DeepBot.lean` move (design R27.36 §1.1): `Value.BoxBorrowAlong` (boxes, tuples,
mutable borrows) and `Value.FoldedSpineAlong` (also ADT fields and the fields of sets of variants, the loan nodes a fold may sit
below, and conditional values). Moved unchanged from `Environment/WrapWalkEnv.lean`, which
re-exports them, so that `Environment/Invariant.lean` can state the P3D conjuncts. -/

/-- `P` crosses only boxes, tuples and mutable borrows of `v`. -/
def Value.BoxBorrowAlong : Value → PathElems → Prop
  | _, [] => True
  | .box v, .deref :: P => v.BoxBorrowAlong P
  | .mutBorrow _ _ _ _ _ v, .deref :: P => v.BoxBorrowAlong P
  | .tuple vs, .field i :: P => ∃ v, vs[i]? = some v ∧ v.BoxBorrowAlong P
  | _, _ :: _ => False

/-- `P` crosses only boxes, tuples, mutable borrows, ADT fields (constructed or folded), fake,
    shared, reserved (`res = true`) and activated loans, activated borrows and if-then-else nodes
    of `v`: the spine of a wrap below folded values. -/
def Value.FoldedSpineAlong : Value → PathElems → Prop
  | _, [] => True
  | .box v, .deref :: P => v.FoldedSpineAlong P
  | .mutBorrow _ _ _ _ _ v, .deref :: P => v.FoldedSpineAlong P
  | .tuple vs, .field i :: P => ∃ v, vs[i]? = some v ∧ v.FoldedSpineAlong P
  | .adt _ _ _ _ _ vs _ _ _, .field i :: P => ∃ v, vs[i]? = some v ∧ v.FoldedSpineAlong P
  | .variants _ _ _ vs _, .field i :: P => ∃ v, vs[i]? = some v ∧ v.FoldedSpineAlong P
  | .fakeMutLoan _ v, .loan :: P => v.FoldedSpineAlong P
  | .shrLoan _ _ _ v, .loan :: P => v.FoldedSpineAlong P
  | .resLoan true _ _ _ _ v _ _ _ _ _, .loan :: P => v.FoldedSpineAlong P
  | .activatedResLoan _ _ _ _ _ v, .loan :: P => v.FoldedSpineAlong P
  | .activatedResBorrow _ _ _ _ v, .loan :: P => v.FoldedSpineAlong P
  | .ifThenElse _ _ v _ _, .ifThenElse :: P => v.FoldedSpineAlong P
  | _, _ :: _ => False
