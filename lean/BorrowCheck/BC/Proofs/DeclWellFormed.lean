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

/-- `TypeDecl.WellFormedCtors`, read on the fields of a constructor. -/
theorem TypeDecl.WellFormedCtors.mem {D : DeclCtx} {T_d : TypeDecl}
    (h : T_d.WellFormedCtors D) {C : Constructor} (hC : C ∈ T_d.constructors)
    (k : Nat) (hk : k < C.fields.length) :
    C.fields[k].type.WellFormed D T_d.tyVarCtx := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hC
  have hctor : T_d.ctor n = T_d.constructors[n] := by
    simp [TypeDecl.ctor, hn]
  have hk' : k < (T_d.ctor n).fields.length := by
    rw [hctor]
    exact hk
  have := h n hn k hk'
  simp only [hctor] at this
  exact this

/-- `TypeDecl.WellFormedCtors`, read on the field types of a constructor. -/
theorem TypeDecl.WellFormedCtors.types {D : DeclCtx} {T_d : TypeDecl}
    (h : T_d.WellFormedCtors D) {C : Constructor} (hC : C ∈ T_d.constructors)
    (k : Nat) (hk : k < C.types.length) :
    C.types[k].WellFormed D T_d.tyVarCtx := by
  rw [Constructor.getElem_types]
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hC
  have hctor : T_d.ctor n = T_d.constructors[n] := by
    simp [TypeDecl.ctor, hn]
  have hk' : k < (T_d.ctor n).fields.length := by
    rw [hctor]
    simpa [Constructor.types] using hk
  have := h n hn k hk'
  simp only [hctor] at this
  exact this

/-- The lifetime context of a constructor without existential lifetimes is the
    lifetime context of the declaration. -/
theorem TypeDecl.ctorLftCtx_of_ctorExists_nil {T_d : TypeDecl} {n : Nat}
    (hc : T_d.Consistent) (hex : T_d.ctorExists n = []) :
    T_d.ctorLftCtx n hc = T_d.lftCtx hc := by
  unfold TypeDecl.ctorLftCtx TypeDecl.lftCtx
  congr 1
  simp [hex]

/-- `TypeDecl.WfForgettable`, read on the field types of a constructor, under
    the lifetime context of that constructor. -/
theorem TypeDecl.WfForgettable.types {D : DeclCtx} {T_d : TypeDecl} {hc : T_d.Consistent}
    (h : T_d.WfForgettable D hc) {n : Nat} (hn : n < T_d.constructors.length)
    {τ : Ty} (hτ : τ ∈ (T_d.ctor n).types) :
    Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n hc) ∅ false τ := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa [Constructor.types] using hk
  simpa [Constructor.getElem_types] using h n hn k hk'

/-- `TypeDecl.WfCopyable`, read on the field types of a constructor. -/
theorem TypeDecl.WfCopyable.types {D : DeclCtx} {T_d : TypeDecl} (h : T_d.WfCopyable D)
    {C : List Bool} (hC : T_d.copy = some C) {Ctor : Constructor}
    (hCtor : Ctor ∈ T_d.constructors) {τ : Ty} (hτ : τ ∈ Ctor.types) :
    Copyable D T_d.tyVarCtxCopy τ := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hCtor
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
  have hctor : T_d.ctor n = T_d.constructors[n] := by
    simp [TypeDecl.ctor, hn]
  have hk' : k < (T_d.ctor n).fields.length := by
    rw [hctor]
    simpa [Constructor.types] using hk
  have := (h C hC n hn).2 k hk'
  simp only [hctor] at this
  simpa [Constructor.getElem_types] using this

/-- `TypeDecl.WfMoveable`, read on the field types of a constructor. -/
theorem TypeDecl.WfMoveable.types {D : DeclCtx} {T_d : TypeDecl} (h : T_d.WfMoveable D)
    {C : List Bool} (hC : T_d.move = some C) {Ctor : Constructor}
    (hCtor : Ctor ∈ T_d.constructors) {τ : Ty} (hτ : τ ∈ Ctor.types) :
    τ.Moveable D T_d.tyVarCtxMove := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hCtor
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
  have hctor : T_d.ctor n = T_d.constructors[n] := by
    simp [TypeDecl.ctor, hn]
  have hk' : k < (T_d.ctor n).fields.length := by
    rw [hctor]
    simpa [Constructor.types] using hk
  have := h C hC n hn k hk'
  simp only [hctor] at this
  simpa [Constructor.getElem_types] using this

end BorrowCheck.BC

end
