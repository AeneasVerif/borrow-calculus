module

public import BorrowCheck.LLBCA.Subtyping

@[expose] public section

/-! Scratch (not imported, not committed): review S1 of
`reports/review-selfref-deadborrow-r3.md` (`hAR`), see
`reports/selfref-deadborrow-falsifiers.md` §2.

Key derivations, in an LLBCα context where `η` is live and unconstrained (so BC may put it in
the hide set `Α` of Reorg-Subtype-Exists):

* `lazy_hasType`: after BC weakens the reserved borrow's `τ_p` from `&η τ` to `&∅ τ`
  (Lft-Dead-Le at the borrow lifetime), the ARB well-formedness conjunct
  `HasType(v_b, &β mut (τ_f | τ_p))` still holds with the *unchanged* inner value
  `v_b = MB(…, SB(…, η, τ))`: `η` survives in `v_b` and in no BC-visible position.
* `lazy_step`: Subtype-ActivatedReservedBorrow realises that weakening with `v_b ≤ v_b`
  (reflexive inner step).
* `mirror_step`: the simulation could instead mirror the weakening inside `v_b`
  (Subtype-SharedBorrow to the lifetime `∅`), after which `η` no longer occurs in a counted
  position of `v_b` (only in the pin `α₀`). -/

namespace BorrowCheck.LLBCA.Tests.SelfRefHAR

open BorrowCheck.BC (LftDead LftGe LftLe)

/-- `&η τ ≤ &∅ τ` in any context: Lft-Dead-Le on `∅` (no constraint on `η` is used). -/
theorem shr_weaken {ℓ₀ : LoanId} {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    (η : Lifetime) (τ : BC.Value) :
    BC.Subtype D Δ Γ Α (Value.shrBorrow ℓ₀ η τ (some η) τ).toBC
      (Value.shrBorrow ℓ₀ η τ none τ).toBC :=
  .shrBorrow (α := some η) (β := none) (τ := τ) (τ' := τ) (by simp [Value.toBC]) (by simp [Value.toBC])
    (.deadLe .empty) (.refl rfl)

/-- The ARB inner value keeps `η` while BC's `τ_p` is `&∅ τ`: `HasType` still holds. -/
theorem lazy_hasType {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    (ℓ ℓ' : LoanId) (β₀ η : Lifetime) (β : Option Lifetime) (τ_f0 τ_f τ : BC.Value) :
    HasType D Δ Γ Α
      (.mutBorrow ℓ β₀ β τ_f0 τ_f (.shrBorrow ℓ' η τ (some η) τ))
      (.mutBorrow β τ_f (Value.shrBorrow ℓ' η τ none τ).toBC) := by
  unfold HasType
  exact .mutBorrow (by simp [Value.toBC]) rfl (.refl rfl) (.refl rfl) (shr_weaken (ℓ₀ := ℓ') η τ)

/-- Subtype-ActivatedReservedBorrow with a reflexive inner step: the LLBCα state keeps `η`
    in `v_b` while its BC view (and BC's own type) no longer mentions it. -/
theorem lazy_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} (ℓ ℓ' : LoanId) (α : Option Lifetime) (β₀ η : Lifetime)
    (β : Option Lifetime) (τ_f0 τ_f τ : BC.Value) :
    Subtype D Δ Γ Α Λ
      (.activatedResBorrow α (Value.shrBorrow ℓ' η τ (some η) τ).toBC β τ_f
        (.mutBorrow ℓ β₀ β τ_f0 τ_f (.shrBorrow ℓ' η τ (some η) τ)))
      (.activatedResBorrow α (Value.shrBorrow ℓ' η τ none τ).toBC β τ_f
        (.mutBorrow ℓ β₀ β τ_f0 τ_f (.shrBorrow ℓ' η τ (some η) τ))) :=
  .activatedResBorrow rfl rfl
    (.resBorrow rfl rfl (.refl rfl) (.refl rfl) (shr_weaken (ℓ₀ := ℓ') η τ) (.refl rfl))
    (.refl rfl) (lazy_hasType ℓ ℓ' β₀ η β τ_f0 τ_f τ)

/-- The mirrored step: the simulation weakens the inner shared borrow too. -/
theorem mirror_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} (ℓ' : LoanId) (η : Lifetime) (τ : BC.Value) :
    Subtype D Δ Γ Α Λ (.shrBorrow ℓ' η τ (some η) τ) (.shrBorrow ℓ' η τ none τ) :=
  .shrBorrow rfl rfl (.deadLe .empty) (.refl rfl)

/-- After the mirrored step, `η` is gone from the BC-visible part of the inner value. -/
example (ℓ' : LoanId) (η : Lifetime) (τ : BC.Value) :
    (Value.shrBorrow ℓ' η τ none τ).toBC = .shrBorrow none τ := by simp [Value.toBC]

end BorrowCheck.LLBCA.Tests.SelfRefHAR

end
