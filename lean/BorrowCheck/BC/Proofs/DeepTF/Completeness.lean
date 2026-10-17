/-
  BorrowCheck.BC.Proofs.DeepTF.Completeness — completeness of the deep trans-free
  normal form (`DeepTF/Defs.lean`): every core regular or shared derivation from a
  well-formed source has a deep trans-free derivation.

  Structural recursion on the core derivation, mirroring `Subtype.toTransFree`
  (`TransFree.lean`): every rule maps to its deep trans-free twin (the reserved
  conversions to their focused forms with a reflexive continuation), and
  `Subtype-Trans` / `SharedSubtype-Trans` are discharged by cut elimination
  (`SubtypeDTF.trans`, `SharedDTF.trans`, `DeepTF/Cut.lean`). `Forgettable`
  premises are kept as they are.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Cut

@[expose] public section

namespace BorrowCheck.BC

/-- Layout-equivalent values are deep trans-free subtypes of each other in both
    directions, in any context, when they are closed outside their layout
    annotations. -/
theorem Value.LayoutEquivalent.subtypeDTF {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) :
    ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet},
      v.Closed → v.WellFormedL D Δ → w.WellFormedL D Δ →
      SubtypeDTF D Δ Γ Α v w ∧ SubtypeDTF D Δ Γ Α w v := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

end BorrowCheck.BC

end
