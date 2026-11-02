/-
  BorrowCheck.BC.Proofs.Declarations — facts about declaration lookup.
-/
module

public import BorrowCheck.BC.Declarations

@[expose] public section

namespace BorrowCheck.BC

/-- The field types of an explicitly built constructor. -/
@[simp] theorem Constructor.types_mk (name : Option String)
    (γs : List Lifetime) (fields : List Field) :
    (Constructor.mk name γs fields).types = fields.map Field.type := rfl

/-- A constructor has as many field types as fields. -/
theorem Constructor.length_types (C : Constructor) : C.types.length = C.fields.length :=
  List.length_map _

/-- The `k`-th field type of a constructor is the type of its `k`-th field. -/
theorem Constructor.getElem_types (C : Constructor) (k : Nat) (hk : k < C.types.length) :
    C.types[k] = (C.fields[k]'(C.length_types ▸ hk) : Value) :=
  List.getElem_map _

/-! ### Instantiated field types -/

/-- The lifetime arguments of `TypeDecl.fieldTypes` for the binders of the declaration:
    `αs` completed with `∅` (or truncated) to the arity of `T_d`. A map fixing `∅`
    commutes with the completion. -/
theorem TypeDecl.mapIdx_getD_map (T_d : TypeDecl) {L L' : Type} (αs : List (Option L))
    {f : Option L → Option L'} (hf : f none = none) :
    T_d.lifetimes.mapIdx (fun i _ => ((αs.map f)[i]?).getD none) =
      (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none)).map f := by
  refine List.ext_getElem (by simp) (fun i h₁ h₂ => ?_)
  simp only [List.getElem_mapIdx, List.getElem_map, List.getElem?_map]
  cases αs[i]? with
  | none => exact hf.symm
  | some a => rfl

/-- The completion of an argument list of the declared arity is the list itself. -/
theorem TypeDecl.mapIdx_getD_of_length {T_d : TypeDecl} {L : Type} {αs : List (Option L)}
    (hlen : αs.length = T_d.lifetimes.length) :
    T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) = αs := by
  refine List.ext_getElem (by simp [hlen]) (fun i h₁ h₂ => ?_)
  simp [List.getElem?_eq_getElem h₂]

/-- A nonempty entry of the completion of an argument list is an entry of the list. -/
theorem TypeDecl.mem_of_mem_mapIdx_getD {T_d : TypeDecl} {L : Type} {αs : List (Option L)}
    {a : L} (h : some a ∈ T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none)) :
    some a ∈ αs := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_mapIdx] at he
  cases hαi : αs[i]? with
  | none => rw [hαi] at he; cases he
  | some b =>
      rw [hαi, Option.getD_some] at he
      subst he
      exact List.mem_of_getElem? hαi

/-- The instantiation `∅⃗` of the existential lifetimes is fixed by a map fixing `∅`. -/
theorem TypeDecl.emptyExistsArgs_map (T_d : TypeDecl) (n : Nat)
    {f : Option Lifetime → Option Lifetime} (hf : f none = none) :
    (T_d.emptyExistsArgs n).map f = T_d.emptyExistsArgs n := by
  simp [TypeDecl.emptyExistsArgs, hf]

/-- There are as many instantiated field types as declared fields. -/
theorem TypeDecl.length_fieldTypes (T_d : TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List Value) (γs : List (Option Lifetime)) :
    (T_d.fieldTypes n αs τs γs).length = (T_d.ctor n).types.length := by
  simp [TypeDecl.fieldTypes]

/-- The binders of a constructor keep the type variables of the declaration. -/
@[simp] theorem TypeDecl.ctorBinders_typeVars (T_d : TypeDecl) (n : Nat) :
    (T_d.ctorBinders n).typeVars = T_d.typeVars := rfl

/-- The binders of a constructor with no existential lifetime are those of the
    declaration. -/
theorem TypeDecl.ctorBinders_of_ctorExists_nil {T_d : TypeDecl} {n : Nat}
    (h : T_d.ctorExists n = []) : T_d.ctorBinders n = T_d := by
  simp [TypeDecl.ctorBinders, h]

/-- The instantiation `∅⃗` of the existential lifetimes of a constructor without
    existential lifetime is empty. -/
theorem TypeDecl.emptyExistsArgs_of_ctorExists_nil {T_d : TypeDecl} {n : Nat}
    (h : T_d.ctorExists n = []) : T_d.emptyExistsArgs n = [] := by
  simp [TypeDecl.emptyExistsArgs, h]

/-- A constructor index out of range has no existential lifetime. -/
theorem TypeDecl.ctorExists_of_length_le {T_d : TypeDecl} {n : Nat}
    (hn : T_d.constructors.length ≤ n) : T_d.ctorExists n = [] := by
  simp [TypeDecl.ctorExists, TypeDecl.ctor, List.getElem?_eq_none hn]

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
