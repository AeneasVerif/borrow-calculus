/-
  BorrowCheck.BC.Proofs.StrongEnd.TrivEq — an ending of a type without lifetimes of
  the ending context is a subtype of it (`Ty.EndLifetimes.subtype_of_noLifetime`,
  used by the pointer-call simulation, B18).
-/
module

public import BorrowCheck.BC.Proofs.StrongEnd.Transport

@[expose] public section

namespace BorrowCheck.BC

/-- **An ending of a type without lifetimes of the ending context is a subtype of
    it**: the type is its own ending (`Ty.EndLifetimes.refl_of_noLifetime`), and two
    endings of a well-formed type are related (`Ty.EndLifetimes.relatedRec`). -/
theorem Ty.EndLifetimes.subtype_of_noLifetime {D : DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) {Ξ : LftCtx} {τ τ' : Ty} (hend : τ.EndLifetimes D Ξ τ')
    (hno : τ.NoLifetimeFor Ξ) (hw : τ.WellFormed D Δ) (Γ : LftCtx) :
    Subtype D Δ Γ ∅ τ' τ :=
  (Ty.EndLifetimes.relatedRec (Γ := Γ) hD (Ty.EndLifetimes.refl_of_noLifetime hD hno hw)
    hw.toL hw.closed hend).2.1

end BorrowCheck.BC

end
