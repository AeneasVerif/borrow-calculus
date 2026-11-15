module

public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.LLBCA.Frozen

@[expose] public section

/-! Scratch (not imported, not committed): `reports/selfref-frozen-avoidance.md`.
The caller binding `b ↦ ⊥(box(ML ℓ η η u32 []), Box<u32>)` passes the frame checks while `η` is
hidden, and fails them once `η` has been renamed onto a revealed, visible, unfrozen `γ`. -/

namespace BorrowCheck.LLBCA.Tests.FrozenAvoidsCex

def η : Lifetime := ⟨"eta"⟩
def γ : Lifetime := ⟨"gamma"⟩
def ρ : Lifetime := ⟨"rho"⟩

def u32 : BC.Value := .lit (.int .u32)

/-- The forgotten caller binding, with loan lifetimes `λ`. -/
def vb (ℓ : LoanId) (κ : Lifetime) : Value :=
  .bot (some (.box (.mutLoan true ℓ κ κ u32 []))) (.box u32)

/-- Callee context before the reveal: caller lifetime `ρ` frozen, `η` hidden. -/
def Γ₀ : LftCtx where
  live := {ρ, η}
  frozen := {ρ}
  constraints := ∅
  frozenLive := by decide
  liveValid := by simp
  hidden := {η}

/-- Callee context after renaming `η ↦ γ` and revealing `γ` (Reorg-Subtype-Exists, `Β = {γ}`). -/
def Γ₁ : LftCtx where
  live := {ρ, γ}
  frozen := {ρ}
  constraints := ∅
  frozenLive := by decide
  liveValid := by simp
  hidden := ∅

/-- Before the reveal the outer-frame check holds (`η` counts as frozen). -/
example (ℓ : LoanId) : Value.FrozenLifetimes Γ₀ (vb ℓ η) := by
  simp [Value.FrozenLifetimes, vb, Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
    Value.AllValidLifetimes, LftCtx.hiddenFrozen, BC.LftCtx.frozenOnly, BC.LftLive, Γ₀, u32]
  exact .lit rfl

/-- After the reveal it fails: `γ` is live, visible and not frozen. -/
example (ℓ : LoanId) : ¬ Value.FrozenLifetimes Γ₁ (vb ℓ γ) := by
  simp [Value.FrozenLifetimes, vb, Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
    Value.AllValidLifetimes, LftCtx.hiddenFrozen, BC.LftCtx.frozenOnly, BC.LftLive, Γ₁, γ, ρ]

/-- Same for `valuefrozen` (the `var`-payload check). -/
example (ℓ : LoanId) : Value.Frozen Γ₀ (vb ℓ η) ∧ ¬ Value.Frozen Γ₁ (vb ℓ γ) := by
  refine ⟨?_, ?_⟩
  · simp [Value.Frozen, vb, Value.FrozenIn, LftCtx.hiddenFrozen, Γ₀, u32, BCValueAllFrozenDeep]
  · simp [Value.Frozen, vb, Value.FrozenIn, LftCtx.hiddenFrozen, Γ₁, γ, ρ]

/-- BC may forget `b : Box<mut_loan η u32>` while `η` is live (Forgettable-Box, then
    Forgettable-MutableLoan at `inside = true`): no constraint on `η` is needed. -/
example (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) :
    BC.Forgettable D Δ Γ ∅ false (.box (.mutLoan (some η) u32)) :=
  .box rfl (.mutLoan (β := some η) rfl (.lit rfl) (.inl rfl))


/-! V2 (outer-spine instance): a second borrow at `η`, weakened to `&∅ mut u32`, stays in a
named caller binding `r₂ ↦ MB ℓ η ∅ u32 (u32 | 0)`; its BC view mentions no lifetime. -/

def wb (ℓ : LoanId) (κ : Lifetime) : Value :=
  .mutBorrow ℓ κ none u32 u32 (.lit none ⟨false, .int .u32 0⟩)

example (ℓ : LoanId) : Value.FrozenLifetimes Γ₀ (wb ℓ η) := by
  simp [Value.FrozenLifetimes, wb, Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
    Value.AllValidLifetimes, LftCtx.hiddenFrozen, BC.LftCtx.frozenOnly, BC.LftLive, Γ₀, u32,
    BC.LftLiveOpt]
  exact .lit rfl

example (ℓ : LoanId) : ¬ Value.FrozenLifetimes Γ₁ (wb ℓ γ) := by
  simp [Value.FrozenLifetimes, wb, Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
    Value.AllValidLifetimes, LftCtx.hiddenFrozen, BC.LftCtx.frozenOnly, BC.LftLive, Γ₁, γ, ρ]

/-- `valuefrozen` rejects `∅` (`LftFrozenOpt Γ none = False`), so this borrow can never be a
    `var` payload: the V2 payload instance does not exist. -/
example (ℓ : LoanId) (Γ : LftCtx) (κ : Lifetime) : ¬ Value.Frozen Γ (wb ℓ κ) := by
  simp [Value.Frozen, wb, Value.FrozenIn, BC.LftFrozenOpt]

end BorrowCheck.LLBCA.Tests.FrozenAvoidsCex

end
