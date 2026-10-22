/-
  BorrowCheck.BC.Proofs.StrongEnd.TrivEq — an ending of a type without lifetimes of
  the ending context is a subtype of it (`Value.EndLifetimes.subtype_of_noLifetime`,
  used by the pointer-call simulation, B18).
-/
module

public import BorrowCheck.BC.Proofs.StrongEnd.Transport

@[expose] public section

namespace BorrowCheck.BC

/-- **An ending of a type without lifetimes of the ending context is a subtype of
    it**: the type is its own ending (`Value.EndLifetimes.refl_of_noLifetime`), and two
    endings of a well-formed type are related (`Value.EndLifetimes.relatedRec`). The
    `callable` part of well-formedness is needed: `P2<⊥ u32>` ends to
    `P2<⊥ (mutLoan γ u32)>`, and Subtype-Adt asks the marked argument to be
    `callable`. -/
theorem Value.EndLifetimes.subtype_of_noLifetime {D : DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) {Ξ : LftCtx} {τ τ' : Value} (hend : τ.EndLifetimes D Δ Ξ τ')
    (hno : τ.noLifetimeFor Ξ) (hw : τ.WellFormed D Δ) (Γ : LftCtx) :
    Subtype D Δ Γ ∅ τ' τ :=
  (Value.EndLifetimes.relatedRec (Γ := Γ) hD (Value.EndLifetimes.refl_of_noLifetime hD hno hw)
    hw.toL hw.closed hw.toCS hend).2.1

end BorrowCheck.BC

end
