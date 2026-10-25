module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.BC.Proofs.ExtSubtyping

@[expose] public section

/-! Dead lifetimes replaced by `∅`: forgettability with a dead innermost
forgotten-borrow lifetime `μ^?`, and pinned shared views in `shared-exists(α)` for a
dead `α`.

When the lifetime `μ^?` of the innermost mutable borrow being forgotten is dead, the
constraints `μ^? ≤ η` that `Forgettable-Adt` / `ExtForgettable-Cons-Exists` add for the
hidden lifetimes `η⃗` hold anyway, so the derivation can be replayed at `μ^? = ∅`. -/

namespace BorrowCheck.BC

/-- An extended forgettability derivation at a dead `μ^?` is one at `μ^? = ∅`. -/
theorem ExtForgettable.mu_dead_none {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (hμ : LftDead Γ.ctx μ) (h : ExtForgettable D Δ Γ μ Α inside τ) :
    ExtForgettable D Δ Γ none Α inside τ := by
  -- TODO(exadt-w3): induction on `h`; `μ^?` is only consulted by
  -- ExtForgettable-Cons-Exists, whose context `Γ ∪ {μ^? ≤ γ⃗}` is `Γ ∪ {∅ ≤ γ⃗}` up to
  -- constraints that hold since `μ^?` is dead (the mutable-borrow rules reset `μ^?`).
  sorry

/-- `ExtForgettable.of_extSubtype` at an arbitrary innermost forgotten borrow `μ^?`. -/
theorem ExtForgettable.of_extSubtype_mu {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {μ : Option Lifetime} {Α Α' : LftSet} {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : ExtSubtype D Δ (.ext Γ) Α' .regular a b)
    (hb : ExtForgettable D Δ (.ext Γ) μ Α inside b) :
    ExtForgettable D Δ (.ext Γ) μ Α inside a := by
  -- TODO(exadt-w3): as `ExtForgettable.of_extSubtype` (stated at `μ^? = ∅`), by
  -- induction on extended subtyping; `μ^?` is only consulted by
  -- ExtForgettable-Cons-Exists, which the induction carries unchanged.
  sorry

/-- Extended forgettability at `μ^?` is extended forgettability at `endLft(Γ, μ^?)`. -/
theorem ExtForgettable.mu_endLft {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (h : ExtForgettable D Δ Γ μ Α inside τ) :
    ExtForgettable D Δ Γ (LftCtx.endLft Γ.ctx μ) Α inside τ := by
  by_cases hd : LftDead Γ.ctx μ
  · rw [LftCtx.endLft, if_pos hd]
    exact h.mu_dead_none hd
  · rw [LftCtx.endLft, if_neg hd]
    exact h

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- The pinned view of a shared borrow whose lifetime is dead survives replacing that
    lifetime by `∅` in the mode of the view. -/
theorem ExtSubtype.sharedExists_dead_none {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option Lifetime} {τ₀ τ : BC.Value} (hdead : BC.LftDead Γ α)
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists α) τ₀ τ) :
    BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists none) τ₀ τ := by
  -- TODO(exadt-w3): `shared-exists(α)` ⇒ `shared-exists(∅)` for a dead `α`: the `-View`
  -- rules instantiate the existential lifetimes with the mode's lifetime (`α`, resp. `∅`),
  -- and the `-Exists` rules compare it with `≤`; needed: renaming the dead `α` to `∅` in
  -- the existential instantiations (dead lifetimes are interchangeable in `Γ`).
  sorry

/-- An LLBCα forgettability derivation at a dead `μ^?` is one at `μ^? = ∅`. -/
theorem Forgettable.mu_dead_none {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {v : Value}
    (hμ : BC.LftDead Γ.ctx μ) (h : Forgettable D Δ Γ μ Α inside v) :
    Forgettable D Δ Γ none Α inside v := by
  -- TODO(exadt-w3): induction on `h` with `BC.ExtForgettable.mu_dead_none`;
  -- `μ^?` is only consulted by Forgettable-Adt, whose context `Γ ∪ {μ^? ≤ η⃗}` is
  -- `Γ ∪ {∅ ≤ η⃗}` up to constraints that hold since `μ^?` is dead.
  sorry

end BorrowCheck.LLBCA

end
