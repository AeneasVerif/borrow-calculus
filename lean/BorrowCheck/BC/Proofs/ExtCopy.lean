module

public import BorrowCheck.BC.Proofs.ExtSubtyping
public import BorrowCheck.BC.Proofs.CopyTransport

@[expose] public section

/-!
# Extended subtyping and relaxed copyability

The counterpart, for extended subtyping in `ext(Γ)`, of `SubtypeM.copyableD`.
-/

namespace BorrowCheck.BC

/-- **Relaxed copyability is preserved by going down an extended subtyping** in
    `⟨Γ₀, X, ∅⟩` (in particular `ext(Γ₀)`), in every mode: the counterpart of
    `SubtypeM.copyableD`. -/
theorem ExtSubtype.copyableD {D : DeclCtx} {Δ Δ' : TyVarCtx} {Γ₀ : LftCtx}
    {X : Finset Lifetime} {Α : LftSet}
    {m : ExtSubtypeMode} {μ τ : Value} (h : ExtSubtype D Δ ⟨Γ₀, X, ∅⟩ Α m μ τ) :
    (∀ α : Option Lifetime, LftDead Γ₀ α → Γ₀.kill α = Γ₀) →
    τ.CopyableD Γ₀ Δ' → μ.CopyableD Γ₀ Δ' := by
  -- TODO(exadt-w3): induction on extended subtyping, as for `SubtypeM.copyableD`; the
  -- constructor rules relate ADTs and constructor applications, neither of which is
  -- `CopyableD` unless its fields are (the bound lifetimes of `X` instantiate the
  -- existential lifetimes of the fields), and the `-Exists` rules only relax lifetimes.
  sorry

end BorrowCheck.BC

end
