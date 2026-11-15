module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.BC.Proofs.Lifetime

@[expose] public section

/-! Scratch (never imported, never committed): `reports/refute-call-fix.md` §3.4.
The closest candidate against the fix `endable(𝒟, Δ, Γ, Ω_m)` at Eval-Call: a BC-dead borrow
whose current type holds a *live* loan, yet whose kill-step holds, because its promised type
is `⊥` and the loan sits under a `Box` (Forgettable-Box sets `inside`).

  x : &∅ mut (⊥(Box<u32>) | Box<mut_loan κ u32>)      κ live (the reborrow `y`)

`x` passes the new premise (`x_endable`), so the call is accepted. It is benign: the callee
sees the content through the loan type `⊥(Box<u32>)`, so it can only overwrite it, which
leaks the box in LLBC (`overwritable(box) = true`) and in PL; `y` keeps a valid target. -/

namespace BorrowCheck.BC.Tests.RefuteCallFix

def η : Lifetime := ⟨"eta"⟩
def κ : Lifetime := ⟨"kappa"⟩

def u32 : Value := .lit (.int .u32)

/-- The caller's context at the call: `κ` (the reborrow `y`) live; `η` hidden by the fold. -/
def Γm : LftCtx where
  live := {κ}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

/-- The kill-step `Box<mut_loan κ u32> ≤ ⊥(Box<u32>)` holds while `κ` is live
    (Subtype-Bot, Forgettable-Box, Forgettable-MutableLoan with `inside = true`). -/
theorem killstep_bot (D : DeclCtx) (Δ : TyVarCtx) :
    Subtype D Δ Γm ∅ (.box (.mutLoan (some κ) u32)) (.bot (.box u32)) :=
  .bot rfl rfl
    (.box rfl (.mutLoan (β := some κ) rfl (.lit rfl) (.inl rfl)))
    (.box rfl rfl (.symm (.mutLoan (α := some κ) rfl (.refl rfl))))
    (fun h => nomatch h)

/-- Hence the BC-dead borrow is endable: the fix accepts the call. -/
theorem x_endable (D : DeclCtx) (Δ : TyVarCtx) :
    (Value.mutBorrow none (.bot (.box u32)) (.box (.mutLoan (some κ) u32))).Endable D Δ Γm :=
  .mutBorrow (α := none) rfl (fun _ => killstep_bot D Δ)
    (.box rfl (.mutLoan (α := some κ) rfl (.lit rfl)))

end BorrowCheck.BC.Tests.RefuteCallFix
