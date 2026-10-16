/-
  BorrowCheck.BC.Proofs.HR.LCvSubst — local closure outside the layout
  annotations (`Value.LCv`) is preserved by shifting and by declaration
  substitution; instantiated field types are closed outside the layout
  annotations. Split from `HR/LayoutRename.lean` so that it can be used
  before `BC.Proofs.Transitivity`.
-/
module

public import BorrowCheck.BC.Proofs.HR.LCv
public import BorrowCheck.BC.Proofs.Substitution

@[expose] public section

namespace BorrowCheck.BC

private theorem TypeDecl.LC_substLftVar' {T_d : TypeDecl}
    {αs : List (Option LftVar)} {a : Option LftVar}
    (ha : LftVar.Closed a) (hαs : ∀ α ∈ αs, LftVar.Closed α) :
    LftVar.Closed (T_d.substLftVar αs a) := by
  rcases a with _ | ⟨α⟩ | b
  · trivial
  · simp only [TypeDecl.substLftVar]
    rcases TypeDecl.lftArg_eq_none_or_mem (T_d := T_d) (αs := αs) (α := α) with h | h
    · rw [h]; trivial
    · exact hαs _ h
  · exact ha


/-- Instantiating a declared type closed outside the layout annotations with
    arguments closed outside the layout annotations gives a type closed outside
    the layout annotations. -/
theorem Value.LCv_substDecl {T_d : TypeDecl} (τ : Value) :
    ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Value),
      τ.LCv A → (∀ α ∈ αs, LftVar.Closed α) → Values.LCv A τs →
        (τ.substDecl T_d αs τs).LCv A := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

/-- The field types of a declared constructor, instantiated with closed
    lifetime arguments and type arguments closed outside the layout
    annotations, are closed outside the layout annotations. -/
theorem TypeDecl.fieldTypes_LCv {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} {n : Nat} {αs : List (Option LftVar)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d) (hα : ∀ α ∈ αs, LftVar.ClosedIn [] α) (hτ : Values.LCv [] τs) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length), (T_d.fieldTypes n αs τs)[k].LCv [] := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

end BorrowCheck.BC

end
