/-
  BorrowCheck.BC.Proofs.DeclWellFormed — proof-only helpers about the binders of
  a type declaration.
-/
module

public import BorrowCheck.BC.DeclWellFormed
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

/-- The lifetime binders of a consistent declaration are pairwise distinct. -/
theorem TypeDecl.Consistent.lifetimes_nodup {T_d : TypeDecl} (h : T_d.Consistent) :
    (T_d.lifetimes.map LftBinder.name).Nodup :=
  h.2.2.2.2.2.1

/-- The type-variable binders of a consistent declaration are pairwise distinct. -/
theorem TypeDecl.Consistent.typeVars_nodup {T_d : TypeDecl} (h : T_d.Consistent) :
    (T_d.typeVars.map TyVarBinder.name).Nodup :=
  h.2.2.2.2.2.2.1

/-- The lifetimes bound by the binders of a constructor: those of the declaration and the
    existential lifetimes of the constructor. -/
theorem TypeDecl.mem_ctorBinders_boundLifetimes {T_d : TypeDecl} {n : Nat} {a : Lifetime} :
    a ∈ (T_d.ctorBinders n).boundLifetimes ↔
      a ∈ T_d.boundLifetimes ∪ (T_d.ctorExists n).toFinset := by
  simp [TypeDecl.boundLifetimes, TypeDecl.ctorBinders, List.map_map, Function.comp_def]

/-- The lifetime context `Γ_n` of a constructor without existential lifetime is the
    lifetime context of the declaration. -/
theorem TypeDecl.ctorLftCtx_of_ctorExists_nil {T_d : TypeDecl} {n : Nat}
    (hc : T_d.Consistent) (hex : T_d.ctorExists n = []) :
    T_d.ctorLftCtx n hc = T_d.lftCtx hc := by
  unfold TypeDecl.ctorLftCtx TypeDecl.lftCtx
  congr 1
  simp [hex]

/-- The well-formed forgettability conditions, read on a field of a constructor. -/
theorem TypeDecl.WellFormed.forgettable {D : DeclCtx} {T_d : TypeDecl} (h : T_d.WellFormed D)
    {n : Nat} (hn : n < T_d.constructors.length) {τ : Value} (hτ : τ ∈ (T_d.ctor n).types) :
    Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n h.1) ∅ false τ :=
  h.2.2.2.2.2.2.1 n hn τ hτ

/-- `TypeDecl.WellFormedCtors`, read on the field types of a constructor. -/
theorem TypeDecl.WellFormedCtors.types {D : DeclCtx} {T_d : TypeDecl}
    (h : T_d.WellFormedCtors D) {C : Constructor} (hC : C ∈ T_d.constructors)
    (k : Nat) (hk : k < C.types.length) :
    C.types[k].WellFormed D T_d.tyVarCtx := by
  rw [Constructor.getElem_types]
  exact h C hC k _

end BorrowCheck.BC

end
