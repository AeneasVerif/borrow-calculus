module

public import BorrowCheck.BC.Proofs.FillEmpty
public import BorrowCheck.BC.Proofs.VarianceTransport
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping

@[expose] public section

namespace BorrowCheck.BC

/-! # Filling the empty layout lifetimes of an instantiated field type (proof lemma)

`reports/bc3-inv-deadright.md` #26 (merge-api, WP3). Upstream's `TypeDecl.Consistent` only binds
the lifetimes of a declared field outside its layout annotations, so an instantiated field type
may carry `∅` in its layout annotations (`TypeDecl.fieldTypes_noEmptyLifetime_eraseLayout` is
the erased form). Filling them by a lifetime `η` (`Ty.fillEmpty`) gives a type without empty
lifetime, well formed, with the same lifetimes outside the layout annotations, layout
equivalent to the field type (so forgettable when the field type is), and with the same
instantiation by any declaration not binding `η` (`Ty.substDecl_fillEmpty`). Proof-only. -/

/-- **The fill kit of an instantiated field type** (#26): see the module docstring. -/
theorem TypeDecl.fieldTypes_fillEmpty_kit {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    {βs : List (Option Lifetime)} {υs : List Ty}
    (hlen : U_d.lifetimes.length = βs.length)
    (hβ : ∀ β ∈ βs, β ≠ none) (hυ : ∀ υ ∈ υs, υ.noEmptyLifetime)
    {n : Nat} (hex : U_d.ctorExists n = []) {f : Ty} (hf : f ∈ U_d.fieldTypes n βs υs)
    (hw : f.WellFormed D Δ) (η : Lifetime) :
    (f.fillEmpty η).noEmptyLifetime ∧ (f.fillEmpty η).WellFormed D Δ ∧
      (f.fillEmpty η).lifetimes = f.lifetimes ∧
      ∀ (Γ : LftCtx) (Α : LftSet) (ins : Bool), Forgettable D Δ Γ Α ins f →
        Forgettable D Δ Γ Α ins (f.fillEmpty η) := by
  have hfn := TypeDecl.fieldTypes_noEmptyLifetime_eraseLayout hD hd hlen hβ hυ hex hf
  have hw' := hw.fillEmpty hD η
  have he := Ty.eraseLayout_fillEmpty (η := η) hfn
  have hLE : Ty.LayoutEquivalent D (f.fillEmpty η) f :=
    Ty.LayoutEquivalent.of_erase hD hw'.toLayout hw.toLayout he
      (Ty.eraseAllLfts_mapOptLifetimes _ _)
  refine ⟨Ty.noEmptyLifetime_fillEmpty η f, hw', Ty.lifetimes_fillEmpty hfn,
    fun Γ Α ins hff => ?_⟩
  exact .subtype (hLE.subtypeRecCS hD .regular Δ Γ Α hw'.closed hw.closed hw'.toL hw.toL).1 hff

end BorrowCheck.BC

end
