module

public import BorrowCheck.BC.Proofs.FieldTypesExists
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

/-! # Proof-side forms of former lemmas over `TypeDecl.fieldTypesExists`

Restatements, over `TypeDecl.fieldTypesExists`, of lemmas that the self-referential branch
used on the five-argument `TypeDecl.fieldTypes` (renamed `TypeDecl.fieldTypesExists` upstream). -/

namespace BorrowCheck.BC

/-- `TypeDecl.fieldTypes_wellFormed` with existential arguments. -/
theorem TypeDecl.fieldTypesExists_wellFormed {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} {γs : List (Option Lifetime)}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypesExists n αs τs γs).length),
      (T_d.fieldTypesExists n αs τs γs)[k].WellFormed D Δ := by
  obtain ⟨⟨T_d', hd', -, hlenτ⟩, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hadt
  obtain rfl := hd.unique hd'
  exact TypeDecl.fieldTypesExists_wellFormed_of_args hD hd hlenτ hargs

end BorrowCheck.BC

end
