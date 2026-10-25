module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.LLBCA.Proofs.StrongToWeak

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- BC (extended) forgettability of the exact functional image of a well-formed
    value implies LLBCα forgettability. -/
theorem transportForgettableBackward {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool}
    {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    {Γv : LLBCA.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    Forgettable D Δ (.ext Γ) μ Α inside v := by
  -- TODO(exadt-w3): re-prove by induction on `v` against the new LLBCα and BC
  -- forgettability rules (μ^? index, `ExtForgettable` premises, the hidden
  -- lifetimes bindable under mutable borrows/reserved loans, and the context
  -- extension of `Forgettable-Adt` by `μ^? ≤ η⃗`). The old proof (HEAD) is the
  -- template for the unchanged cases.
  sorry

end BorrowCheck.LLBCA

end
