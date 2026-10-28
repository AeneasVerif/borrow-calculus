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
  -- TODO(exadt-w3): FALSE as stated (decision D-EXP). `expandFn` does not enter the layout
  -- annotations (`⊥` contents, constructor type arguments), so the field types of an ADT at the
  -- simplified arguments are only layout-equivalent to the simplified field types; the rules
  -- coupling a component of both sides (ReservedBorrow-Activate, ReservedLoan-Activate, ...)
  -- cannot absorb the difference when a lifetime of that component is forbidden.
  -- Counterexample: `γ ∈ Γ.exists ∩ Γ.consumed`; `S<A>` with one existential `γ` and one field
  -- `&δ mut P P`, `P = &γ ⊥(A)`; `v = S::0 [resBorrow(α, P[τ], δ, P[τ])]` (α dead),
  -- `w = S<δ, τ>`, `τ = if s then int else int`: Cons-Adt binds `γ` but `γ` stays consumed in the
  -- field context; after simplification the field type is `&δ mut P[int] P[int]` while the source
  -- keeps `P[τ]`, and relating them needs SharedBorrow on the forbidden `γ`. Even for a
  -- well-formed `Γ`, ReservedLoan-Activate couples the future type and has a forgettability
  -- premise in the unsealed context, which may bind. Obligation once `expandFn` simplifies the
  -- layout annotations too: induction on extended subtyping, as `subtypeBlock_expand` (no layout
  -- step left).
  sorry

/-- **Simplification preserves extended forgettability** of structurally
    well-formed types closed outside their layout annotations. -/
theorem ExtForgettable.expandRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {inside : Bool}
    {v : Value} (s : SymbolId) (b : Bool)
    (h : ExtForgettable D Δ Γ μ Α inside v) (hw : v.WellFormedL D Δ) (hc : v.Closed) :
    ExtForgettable D Δ Γ μ Α inside (v.expandFn s b) := by
  -- TODO(exadt-w3): FALSE as stated (decision D-EXP), with `ExtSubtype.expandRec`:
  -- ExtForgettable-MutableBorrow embeds its counterexample (the content-to-promise premise in
  -- `kill(Γ, β)`), and ExtForgettable-Struct meets the same field-type mismatch. Obligation once
  -- `expandFn` simplifies the layout annotations too: induction on extended forgettability,
  -- together with `ExtSubtype.expandRec`.
  sorry

end BorrowCheck.BC

end
