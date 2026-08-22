/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.SpliceVsTransport —
  **a scratch check, not part of the construction.**

  ⚠⚠ The gating question: is the "strict `forgetBack` transport" assumption
  behind the 111 block-free covariant survivors the **same** assumption as
  `FrozenGC.splice?`'s measure guard?

  **Answer: NO — they coincide only on the `Forgettable-MutableBorrow-Endable`
  sub-case.**  `forgetBack` crosses a mutable borrow by *two* routes, selected by
  the **constructor of the forgettability derivation being transported**, and
  only one of them touches `splice?`:

  * `ForgettableT.mutBorrow`         → `descMutBorrow = .inl` → `forgetMutBorrow`
    takes the `rec` branch: a plain `forgetBack` recursion on the current half.
    **`splice?` is never called.**
  * `ForgettableT.mutBorrowEndable`  → `descMutBorrow = .inr` → `forgetMutBorrow`
    takes the `gc.splice?` branch. **This is the guarded route.**

  (`Step/Forget.lean:171–209` for the routing, `ForgetBack.lean:1394–1404` for the
  two branches of `forgetMutBorrow`.)

  So the splice guard's provable failure gates transport **only** where the
  carried derivation is `mutBorrowEndable`.  Whether the 111 sit there is a
  property of *their* forgettability derivations, and is the one thing left to
  check.

  Nothing here is imported by `BorrowCheck.BC`.  **No `sorry`**, **no `axiom`**,
  **no `native_decide`**.
-/
import BorrowCheck.BC.Proofs.Transitivity

namespace BorrowCheck.BC
namespace SpliceVsTransport

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- ✅ **`Forgettable-MutableBorrow` routes LEFT** — to the `rec` branch of
    `forgetMutBorrow`, which never calls `FrozenGC.splice?`. -/
theorem mutBorrow_routes_left {ins : Bool} {β : Option Lifetime} {τ_p τ_c : Value}
    (hsub : SubtypeT D Δ (Γ.kill β) τ_c τ_p)
    (hf : ForgettableT D Δ Γ true τ_c) :
    ∃ x, (ForgettableT.mutBorrow (D := D) (Δ := Δ) (Γ := Γ) (inside := ins)
      rfl hsub hf).descMutBorrow = .inl x := ⟨_, rfl⟩

/-- ✅ **`Forgettable-MutableBorrow-Endable` routes RIGHT** — to the
    `gc.splice?` branch, the one whose measure guard is provably false on
    all-`base`, block-free mutable-borrow chains. -/
theorem mutBorrowEndable_routes_right {ins : Bool} {β : Option Lifetime}
    {τ_p τ_c : Value} (hsub : SubtypeT D Δ Γ τ_c τ_p) :
    ∃ x, (ForgettableT.mutBorrowEndable (D := D) (Δ := Δ) (Γ := Γ)
      (inside := ins) (β := β) (τ_p := τ_p) rfl hsub).descMutBorrow =
      .inr x := ⟨_, rfl⟩

/-- ⚠ **The two routes are exclusive and exhaustive at a mutable borrow**, so
    "transport crosses the borrow" is *not* one condition but two, and only the
    second is the splice's. -/
theorem routes_exclusive {ins : Bool} {β : Option Lifetime} {τ_p τ_c : Value}
    (h : ForgettableT D Δ Γ ins (.mutBorrow β τ_p τ_c)) :
    (∃ x, h.descMutBorrow = .inl x) ∨ (∃ y, h.descMutBorrow = .inr y) := by
  cases hd : h.descMutBorrow with
  | inl x => exact Or.inl ⟨x, rfl⟩
  | inr y => exact Or.inr ⟨y, rfl⟩

section Audit
#print axioms BorrowCheck.BC.SpliceVsTransport.mutBorrow_routes_left
#print axioms BorrowCheck.BC.SpliceVsTransport.mutBorrowEndable_routes_right
#print axioms BorrowCheck.BC.SpliceVsTransport.routes_exclusive
end Audit

end SpliceVsTransport
end BorrowCheck.BC
