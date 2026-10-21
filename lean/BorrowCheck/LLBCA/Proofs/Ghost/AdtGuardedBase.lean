module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.LLBCA.Polarity

@[expose] public section

/-!
# Guarded type arguments (RC-15): basic transport

`SubtypeMixed-Adt` compares, at `ε ≠ ∘`, the type arguments at the guarded positions of the
declaration (`TyParamGuarded`) by BC's variance-indexed subtyping in `Γ`. The transports of
the mixed judgements carry this premise by mapping BC's subtyping (`BC.SubtypeV.map`).
-/

namespace BorrowCheck.BC

/-- Map a transport of BC's subtyping (at the empty index) over a variance-indexed
    comparison. -/
theorem SubtypeV.map {D D' : DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : LftCtx} {p : Variance}
    {f : Value → Value} {a b : Value} (h : SubtypeV D Δ Γ p a b)
    (hf : ∀ {x y : Value}, Subtype D Δ Γ ∅ x y → Subtype D' Δ' Γ' ∅ (f x) (f y)) :
    SubtypeV D' Δ' Γ' p (f a) (f b) := by
  cases h with
  | covariant h => exact .covariant (hf h)
  | contravariant h => exact .contravariant (hf h)
  | invariant h₀ h₁ => exact .invariant (hf h₀) (hf h₁)

/-- Map a transport of BC's subtyping (at the empty index) relating two (possibly different)
    images of the endpoints over a variance-indexed comparison. -/
theorem SubtypeV.map₂ {D D' : DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : LftCtx} {p : Variance}
    {f g : Value → Value} {a b : Value} (h : SubtypeV D Δ Γ p a b)
    (hf : ∀ {x y : Value}, Subtype D Δ Γ ∅ x y → Subtype D' Δ' Γ' ∅ (f x) (g y))
    (hg : ∀ {x y : Value}, Subtype D Δ Γ ∅ x y → Subtype D' Δ' Γ' ∅ (g x) (f y)) :
    SubtypeV D' Δ' Γ' p (f a) (g b) := by
  cases h with
  | covariant h => exact .covariant (hf h)
  | contravariant h => exact .contravariant (hg h)
  | invariant h₀ h₁ => exact .invariant (hf h₀) (hg h₁)

/-- Map a transport of BC's subtyping (at the empty index) that needs a side condition on both
    endpoints over a variance-indexed comparison. -/
theorem SubtypeV.mapP {D D' : DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : LftCtx} {p : Variance}
    {P : Value → Prop} {a b : Value} (h : SubtypeV D Δ Γ p a b) (ha : P a) (hb : P b)
    (hf : ∀ {x y : Value}, P x → P y → Subtype D Δ Γ ∅ x y → Subtype D' Δ' Γ' ∅ x y) :
    SubtypeV D' Δ' Γ' p a b := by
  cases h with
  | covariant h => exact .covariant (hf ha hb h)
  | contravariant h => exact .contravariant (hf hb ha h)
  | invariant h₀ h₁ => exact .invariant (hf ha hb h₀) (hf hb ha h₁)

/-- Map a transport of BC's subtyping (at the empty index) that needs a side condition on the
    source of each comparison over a variance-indexed comparison. -/
theorem SubtypeV.mapSrc {D D' : DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : LftCtx} {p : Variance}
    {P : Value → Prop} {f : Value → Value} {a b : Value} (h : SubtypeV D Δ Γ p a b) (ha : P a)
    (hb : P b)
    (hf : ∀ {x y : Value}, P x → Subtype D Δ Γ ∅ x y → Subtype D' Δ' Γ' ∅ (f x) (f y)) :
    SubtypeV D' Δ' Γ' p (f a) (f b) := by
  cases h with
  | covariant h => exact .covariant (hf ha h)
  | contravariant h => exact .contravariant (hf hb h)
  | invariant h₀ h₁ => exact .invariant (hf ha h₀) (hf hb h₁)

end BorrowCheck.BC

end
