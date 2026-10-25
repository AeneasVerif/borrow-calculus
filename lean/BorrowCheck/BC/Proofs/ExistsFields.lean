module

public import BorrowCheck.BC.Proofs.ToShared

@[expose] public section

/-!
# Field types at an existential instantiation

The variance of a declaration relates the field types of a constructor at two
argument vectors when its existential lifetimes are instantiated with the same
lifetimes on both sides (`TypeDecl.fieldTypes_subtype` is the case `∅⃗`).
-/

namespace BorrowCheck.BC

/-- `TypeDecl.fieldTypes_subtype` with the existential lifetimes of the constructor
    instantiated with the same `γ⃗` on both sides. -/
theorem TypeDecl.fieldTypes_subtype_exists {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {T_d : TypeDecl} (hcons : T_d.Consistent)
    (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D) (hcall : T_d.WfCallable D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (γs : List (Option Lifetime))
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMV D Δ Γ (T_d.adtMode j .regular) (T_d.tyVarVariance j) τs[j] τs'[j])
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs γs).length),
      Subtype D Δ Γ Α (T_d.fieldTypes n αs τs γs)[k]
        ((T_d.fieldTypes n αs' τs' γs)[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  -- TODO(exadt-w3): as `TypeDecl.fieldTypes_subtype`, by `WfVariance.substDecl` for the
  -- constructor binders (`TypeDecl.ctorBinders`): the existential binders receive the same
  -- lifetime `γ_l` on both sides, so their (invariant) occurrences compare reflexively.
  sorry

end BorrowCheck.BC
