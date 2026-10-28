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
    well-formed types closed outside their layout annotations, in a context whose bindable
    lifetimes are not consumed (`exists(Γ) ∩ consumed(Γ) = ∅`). -/
theorem ExtSubtype.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {v w : Value}
    (s : SymbolId) (b : Bool)
    (h : ExtSubtype D Δ Γ Α m v w) (hw : v.WellFormedL D Δ) (hcv : v.Closed)
    (hX : Γ.exists ∩ Γ.consumed = ∅) :
    ExtSubtype D Δ Γ Α m (v.expandFn s b) (w.expandFn s b) := by
  -- TODO(exadt-w3): induction on extended subtyping with layout-closed endpoints: for every
  -- `v' ≈ v.e` and `w' ≈ w.e` (layout equivalence, `fieldTypes(τ⃗.e)[k] ≈ (fieldTypes(τ⃗)[k]).e`)
  -- free of forbidden lifetimes outside layouts, `Γ, Α ⊢^∃_m v' ≤ w'`. The fold rules
  -- (Cons-Adt, Adt-Struct, the `-View` rules, ExtForgettable-Struct) feed the layout-equivalent
  -- field types to the field premises; ReservedLoan-Activate closes through its sealed future
  -- step (IH in `seal(Γ)`, then Bot or `ExtSubtype.of_layout`); the other copying rules
  -- (ReservedBorrow-Activate/-Right, ReservedLoan-Dead-Right, Shared-ReservedLoan-Activate)
  -- close by Trans in `seal(Γ)` with `ExtSubtype.of_layout`, the copied types being free of
  -- forbidden lifetimes outside layouts because `exists(Γ) ∩ consumed(Γ) = ∅` (a lifetime bound
  -- by Cons-Adt is not forbidden in its fields).
  sorry

/-- **Simplification preserves extended forgettability** of structurally
    well-formed types closed outside their layout annotations, in a context whose bindable
    lifetimes are not consumed. -/
theorem ExtForgettable.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {inside : Bool}
    {v : Value} (s : SymbolId) (b : Bool)
    (h : ExtForgettable D Δ Γ μ Α inside v) (hw : v.WellFormedL D Δ) (hc : v.Closed)
    (hX : Γ.exists ∩ Γ.consumed = ∅) :
    ExtForgettable D Δ Γ μ Α inside (v.expandFn s b) := by
  -- TODO(exadt-w3): together with `ExtSubtype.expandRec` (same layout-closed induction):
  -- ExtForgettable-MutableBorrow through its ExtSubtype premise in `kill(Γ, β)`,
  -- ExtForgettable-Struct through the layout-equivalent field types.
  sorry

end BorrowCheck.BC

end
