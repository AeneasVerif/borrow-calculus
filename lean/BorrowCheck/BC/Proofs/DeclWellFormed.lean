/-
  BorrowCheck.BC.Proofs.DeclWellFormed — proof-only helpers about the binders of
  a type declaration.
-/
module

public import BorrowCheck.BC.DeclWellFormed

@[expose] public section

namespace BorrowCheck.BC

/-- The bare type-variable context of a declaration: only the type variables it
    binds, with no constraint. -/
def TypeDecl.boundTyVarCtx (T_d : TypeDecl) : TyVarCtx :=
  { names := { a | a ∈ T_d.boundTypeVars }, constraints := ∅ }

/-- `Δ(T_d)` (`TypeDecl.tyVarCtx`) binds the same type variables as the
    bare type-variable context of the declaration. -/
theorem TypeDecl.tyVarCtx_names (T_d : TypeDecl) :
    T_d.tyVarCtx.names = T_d.boundTyVarCtx.names := rfl

/-- The lifetime context of a constructor without existential lifetime is the
    lifetime context of its declaration. -/
theorem TypeDecl.ctorLftCtx_of_ctorExists_nil {T_d : TypeDecl} {n : Nat}
    (hc : T_d.Consistent) (h : T_d.ctorExists n = []) :
    T_d.ctorLftCtx n hc = T_d.lftCtx hc := by
  simp only [TypeDecl.ctorLftCtx, TypeDecl.lftCtx, h, List.toFinset_nil, Finset.union_empty]

end BorrowCheck.BC

end
