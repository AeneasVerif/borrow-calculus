/-
  BorrowCheck.BC.Proofs.Declarations — facts about declaration lookup.
-/
module

public import BorrowCheck.BC.Declarations

@[expose] public section

namespace BorrowCheck.BC

/-- The field types of an explicitly built constructor. -/
@[simp] theorem Constructor.types_mk (name : Option String)
    (fields : List Field) :
    (Constructor.mk name fields).types = fields.map Field.type := rfl

/-- A constructor has as many field types as fields. -/
theorem Constructor.length_types (C : Constructor) : C.types.length = C.fields.length :=
  List.length_map _

/-- The `k`-th field type of a constructor is the type of its `k`-th field. -/
theorem Constructor.getElem_types (C : Constructor) (k : Nat) (hk : k < C.types.length) :
    C.types[k] = (C.fields[k]'(C.length_types ▸ hk) : Value) :=
  List.getElem_map _

/-- Type-declaration lookup is functional. -/
theorem DeclCtx.HasTypeDecl.unique {D : DeclCtx} {T : String} {T_d T_d' : TypeDecl}
    (h : D.HasTypeDecl T T_d) (h' : D.HasTypeDecl T T_d') : T_d = T_d' := by
  unfold DeclCtx.HasTypeDecl at h h'
  rw [h] at h'
  exact Option.some.inj h'

/-- Function-declaration lookup is functional. -/
theorem DeclCtx.HasFunDecl.unique {D : DeclCtx} {f : String} {f_d f_d' : FunDecl}
    (h : D.HasFunDecl f f_d) (h' : D.HasFunDecl f f_d') : f_d = f_d' := by
  unfold DeclCtx.HasFunDecl at h h'
  rw [h] at h'
  exact Option.some.inj h'

/-- A type declaration found by lookup is one of the declarations of the context. -/
theorem DeclCtx.HasTypeDecl.mem {D : DeclCtx} {T : String} {T_d : TypeDecl}
    (h : D.HasTypeDecl T T_d) : T_d ∈ D.types :=
  List.mem_of_find?_eq_some h

/-- A type declaration found by lookup under the name `T` is named `T`. -/
theorem DeclCtx.HasTypeDecl.name_eq {D : DeclCtx} {T : String} {T_d : TypeDecl}
    (h : D.HasTypeDecl T T_d) : T_d.name = T := by
  simpa using List.find?_some h

/-- A function declaration found by lookup is one of the declarations of the context. -/
theorem DeclCtx.HasFunDecl.mem {D : DeclCtx} {f : String} {f_d : FunDecl}
    (h : D.HasFunDecl f f_d) : f_d ∈ D.funs :=
  List.mem_of_find?_eq_some h

/-- A function declaration found by lookup under the name `f` is named `f`. -/
theorem DeclCtx.HasFunDecl.name_eq {D : DeclCtx} {f : String} {f_d : FunDecl}
    (h : D.HasFunDecl f f_d) : f_d.name = f := by
  simpa using List.find?_some h

end BorrowCheck.BC

end
