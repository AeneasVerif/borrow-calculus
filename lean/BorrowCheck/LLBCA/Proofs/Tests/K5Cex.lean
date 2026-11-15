module

public import BorrowCheck.LLBCA.Typing
public import BorrowCheck.BC.Proofs.Lifetime

@[expose] public section

/-! Scratch (not imported, not committed): `reports/selfref-k5-investigation.md`.
BC steps of the K5 scenario (case A: a VML at the hidden lifetime `η` retaining the loan of the
dead borrow), and the VML typing that F1-d would break. -/

namespace BorrowCheck.LLBCA.Tests.K5Cex

def η : Lifetime := ⟨"eta"⟩

def u32 : BC.Value := .lit (.int .u32)

/-- `bb : Box<Box<mut_loan η u32>> ≤ Box<mut_loan η Box<u32>>` (Subtype-Box,
    Subtype-MutableLoan-Right at `η`: in `kill(Γ, η)` the inner loan is dead). -/
example (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) :
    BC.Subtype D Δ Γ ∅ (.box (.box (.mutLoan (some η) u32)))
      (.box (.mutLoan (some η) (.box u32))) :=
  .box rfl rfl
    (.mutLoanRight rfl rfl (by simp)
      (.box rfl rfl (.mutLoanDeadLeft rfl rfl (by simp) (BC.LftDead.killed Γ (some η)) (.refl rfl)))
      (.box rfl (.mutLoan (β := some η) rfl (.lit rfl) (.inl rfl))))

/-- `Box<mut_loan η Box<u32>> ≤ ⊥(Box<Box<u32>>)` in any context (Subtype-Bot: Forgettable-Box,
    then Forgettable-MutableLoan at `inside = true`). -/
example (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) :
    BC.Forgettable D Δ Γ ∅ false (.box (.mutLoan (some η) (.box u32))) :=
  .box rfl (.mutLoan (β := some η) rfl (.box rfl (.lit rfl)) (.inl rfl))

/-- The VML's local typing `has_type(kill(Γ, η), box(ML ℓ η η u32), Box<u32>)` holds
    (`toBC` of the content is `Box<mut_loan η u32>`). -/
example (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) :
    BC.Subtype D Δ (Γ.kill (some η)) ∅ (.box (.mutLoan (some η) u32)) (.box u32) :=
  .box rfl rfl (.mutLoanDeadLeft rfl rfl (by simp) (BC.LftDead.killed Γ (some η)) (.refl rfl))

/-- Rebase (case C → B): a content keeping a live loan at any `κ` is typed by a bottom
    future type in any context, hence also after detaching `κ`. -/
example (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (κ : Lifetime) :
    BC.Subtype D Δ Γ ∅ (.box (.mutLoan (some κ) u32)) (.bot (.box u32)) :=
  .bot rfl rfl (.box rfl (.mutLoan (β := some κ) rfl (.lit rfl) (.inl rfl)))
    (.box rfl rfl (.symm (.mutLoan (α := some κ) rfl (.refl rfl)))) (by simp)

end BorrowCheck.LLBCA.Tests.K5Cex

end
