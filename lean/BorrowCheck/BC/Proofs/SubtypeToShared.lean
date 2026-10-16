/-
  BorrowCheck.BC.Proofs.SubtypeToShared — every subtyping derivation from a
  well-formed source is also a shared-subtyping derivation.

  `Subtype-Trans` maps to `SharedSubtype-Trans`, so the bridge does not depend
  on the transitivity theory and can be used by the variance soundness lemmas
  (`BC.Proofs.Variance`).
-/
module

public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

/-- Every subtyping derivation from a source satisfying the recursive part of
    well-formedness is also a shared-subtyping derivation. The source supplies the additional
    promise/current compatibility required by shared reserved activation. The rules
    that have no exact shared counterpart are still covered:
    `Subtype-SharedLoan-Dead-Left` and `Subtype-SharedLoan-Subsumed` both map to
    `SharedSubtype-SharedLoan-Left`, which drops the source loan without any
    deadness or subsumption premise, and `Subtype-MutableLoan-Same` maps to
    `SharedSubtype-MutableLoan-Right` after weakening the context with
    `SharedSubtype.kill_mono`. The shared judgement has no index `Α`, so the
    bridge holds at every `Α`. -/
theorem Subtype.toSharedRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₀ : v₀.WellFormedL D Δ) :
    SharedSubtype D Δ Γ v₀ v₁ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

/-- `Subtype.toSharedRec` from a well-formed source. Only the recursive part
    of well-formedness is used: closedness of the lifetimes plays no role. -/
theorem Subtype.toShared {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₀ : v₀.WellFormed D Δ) :
    SharedSubtype D Δ Γ v₀ v₁ :=
  h.toSharedRec hD h₀.toL

/-- A variance-indexed subtyping is a shared one, from a recursively well-formed
    source. -/
theorem SubtypeV.toSharedRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SubtypeV D Δ Γ p τ τ') (h₀ : τ.WellFormedL D Δ) :
    SharedSubtypeV D Δ Γ p τ τ' := by
  have h₁ : τ'.WellFormedL D Δ := (h.wellFormedL_iff hD).mp h₀
  cases h with
  | covariant h => exact .covariant (h.toSharedRec hD h₀)
  | contravariant h => exact .contravariant (h.toSharedRec hD h₁)
  | invariant h h' =>
      exact .invariant (h.toSharedRec hD h₀) (h'.toSharedRec hD h₁)

/-- `SubtypeV.toSharedRec` from a well-formed source. -/
theorem SubtypeV.toShared {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SubtypeV D Δ Γ p τ τ') (h₀ : τ.WellFormed D Δ) :
    SharedSubtypeV D Δ Γ p τ τ' :=
  h.toSharedRec hD h₀.toL

end BorrowCheck.BC

end
