/-
  BorrowCheck.BC.Proofs.DeclWellFormed — proof-only helpers about the binders of
  a type declaration.
-/
module

public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.BC.Proofs.Declarations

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

/-- In a well-formed declaration context, every type declaration found by
    lookup is well formed. -/
theorem DeclCtx.WellFormed.typeDecl {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : TypeDecl} (h : D.HasTypeDecl T T_d) : T_d.WellFormed D :=
  hD.1 T_d h.mem

/-- In a well-formed declaration context, every function declaration found by
    lookup is well formed. -/
theorem DeclCtx.WellFormed.funDecl {D : DeclCtx} (hD : D.WellFormed)
    {f : String} {f_d : FunDecl} (h : D.HasFunDecl f f_d) : f_d.WellFormed D :=
  hD.2.1 f_d h.mem

/-- `TypeDecl.WellFormedCtors`, read on the field types of a constructor. -/
theorem TypeDecl.WellFormedCtors.types {D : DeclCtx} {T_d : TypeDecl}
    (h : T_d.WellFormedCtors D) {C : Constructor} (hC : C ∈ T_d.constructors)
    (k : Nat) (hk : k < C.types.length) :
    C.types[k].WellFormed D T_d.tyVarCtx := by
  rw [Constructor.getElem_types]
  exact h C hC k _

end BorrowCheck.BC

end
