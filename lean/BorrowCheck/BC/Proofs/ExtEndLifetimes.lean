module

public import BorrowCheck.BC.Proofs.ExtSubtyping
public import BorrowCheck.BC.Proofs.StrongEnd.Transport

@[expose] public section

/-!
# Extended subtyping and the ending of lifetimes

The counterpart, for extended subtyping in `ext(Γ)`, of
`SharedSubtype.endLifetimesSan`: ending lifetimes transports extended subtyping,
the lifetime of a mode `shared-exists(ρ^?)` being ended with the types.
-/

namespace BorrowCheck.BC

/-- The mode reached by ending the lifetimes of `Ξ`: the lifetime `ρ^?` of a mode
    `shared-exists(ρ^?)` is ended as the lifetimes of the types are. -/
noncomputable def ExtSubtypeMode.endLft (Ξ : LftCtx) : ExtSubtypeMode → ExtSubtypeMode
  | .sharedExists ρ => .sharedExists (Ξ.endLft ρ)
  | .regular => .regular
  | .fnptr => .fnptr
  | .sharedStrict => .sharedStrict

@[simp] theorem ExtSubtypeMode.endLft_strict (Ξ : LftCtx) (m : ExtSubtypeMode) :
    (m.endLft Ξ).strict = m.strict.endLft Ξ := by
  cases m with
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl
  | sharedExists ρ => rfl

@[simp] theorem ExtSubtypeMode.endLft_share (Ξ : LftCtx) (m : ExtSubtypeMode)
    (β : Option Lifetime) :
    (m.endLft Ξ).share (Ξ.endLft β) = (m.share β).endLft Ξ := by
  cases m with
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl
  | sharedExists ρ => rfl

theorem ExtSubtypeMode.IsShared.endLft {Ξ : LftCtx} {m : ExtSubtypeMode} (hm : m.IsShared) :
    (m.endLft Ξ).IsShared := by
  rcases hm with rfl | ⟨ρ, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

/-- **Ending lifetimes transports extended subtyping in `ext(Γ)`** between sanitized
    endpoints: the counterpart of `SharedSubtype.endLifetimesSan`. -/
theorem ExtSubtype.endLifetimesSan {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ) {m : ExtSubtypeMode}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : ExtSubtype D Δ (.ext Γ) ∅ m τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ)
    (h₀ : (τ₀.sanitize []).EndLifetimes D Ξ τ'₀)
    (h₁ : (τ₁.sanitize []).EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.Closed := by lcv_close)
    (hl₁ : τ₁.Closed := by lcv_close) :
    ExtSubtype D Δ (.ext Γ') ∅ (m.endLft Ξ) τ'₀ τ'₁ := by
  -- TODO(exadt-w3): induction on extended subtyping, as for
  -- `subtypeBlock_endTransportSanitized`; the `-View` rules instantiate the
  -- existential lifetimes with `ρ^?`, which is ended with the types.
  sorry

end BorrowCheck.BC

end
