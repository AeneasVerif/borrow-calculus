/-
  BorrowCheck.LLBCA.Proofs.Sim.Core.OfBC — a BC lifetime context seen as an LLBC^α
  lifetime context without hidden lifetimes (the initial context of the wrapper of the
  top-level theorem). Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCContext

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The LLBC^α lifetime context with BC lifetime context `Γ`, no hidden lifetime and
    no seal. Proof-only. -/
@[coe] def LftCtx.ofBC (Γ : BC.LftCtx) : LftCtx where
  toLftCtx := Γ
  hidden := ∅

/-- A BC lifetime context is an LLBC^α lifetime context without hidden lifetimes. -/
instance : CoeTail BC.LftCtx LftCtx := ⟨LftCtx.ofBC⟩

@[simp] theorem LftCtx.ofBC_toLftCtx (Γ : BC.LftCtx) : (LftCtx.ofBC Γ).toLftCtx = Γ := rfl

@[simp] theorem LftCtx.ofBC_hidden (Γ : BC.LftCtx) : (LftCtx.ofBC Γ).hidden = ∅ := rfl

@[simp] theorem LftCtx.ofBC_sealed (Γ : BC.LftCtx) : (LftCtx.ofBC Γ).sealed = false := rfl

/-- Without hidden lifetimes, `toBC` is the identity. -/
@[simp] theorem LftCtx.ofBC_toBC (Γ : BC.LftCtx) : (LftCtx.ofBC Γ).toBC = Γ :=
  LftCtx.toBC_eq_of_hidden_empty rfl

end BorrowCheck.LLBCA

end
