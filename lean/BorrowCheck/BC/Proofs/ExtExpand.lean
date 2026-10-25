module

public import BorrowCheck.BC.Proofs.ExtSubtyping
public import BorrowCheck.BC.Proofs.ExpandSubtyping

@[expose] public section

/-!
# Extended subtyping and the simplification of conditional types

The counterparts, for extended subtyping and extended forgettability, of
`Subtype.expandRec` and `Forgettable.expandRec`.
-/

namespace BorrowCheck.BC

/-- **Simplification preserves extended subtyping** between structurally
    well-formed types closed outside their layout annotations. -/
theorem ExtSubtype.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {v w : Value}
    (s : SymbolId) (b : Bool)
    (h : ExtSubtype D Δ Γ Α m v w) (hw : v.WellFormedL D Δ) (hcv : v.Closed) :
    ExtSubtype D Δ Γ Α m (v.expandFn s b) (w.expandFn s b) := by
  -- TODO(exadt-w3): induction on extended subtyping, as for `Subtype.expand_of_compat`
  -- (the rules are structural in the conditional types).
  sorry

/-- **Simplification preserves extended forgettability** of structurally
    well-formed types closed outside their layout annotations. -/
theorem ExtForgettable.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {inside : Bool}
    {v : Value} (s : SymbolId) (b : Bool)
    (h : ExtForgettable D Δ Γ μ Α inside v) (hw : v.WellFormedL D Δ) (hc : v.Closed) :
    ExtForgettable D Δ Γ μ Α inside (v.expandFn s b) := by
  -- TODO(exadt-w3): induction on extended forgettability, as for
  -- `Forgettable.expand_of_compat`, together with `ExtSubtype.expandRec`.
  sorry

end BorrowCheck.BC

end
