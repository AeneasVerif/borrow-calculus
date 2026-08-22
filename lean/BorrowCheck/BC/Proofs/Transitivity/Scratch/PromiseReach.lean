/-
  Scratch.PromiseReach — is the mutable-borrow PROMISE child genuinely
  `Reachable ∧ Fresh`?

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited.

  The candidate counterexample:

    1. `GenChain.Reachable.entry h₀ h₁`            two COVARIANT `mutBorrow` bases
    2. `GenChain.asMutBorrow?` fires
    3. `GenChain.Reachable.mutBorrowPromise`       ⟹ the PROMISE chain, CONTRAVARIANT

  ⚠ Both questions are settled **generically** below — no concrete instance is
  needed, and a generic answer is strictly stronger than one instance.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTReachable

namespace BorrowCheck.BC
namespace PromiseReach

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## 1. ⛔ `Fresh` is NOT an escape hatch — it DESCENDS

`GenChain.Fresh c` is `c.stamps.Nodup` (`SubtypeTNodes.lean:1434`), and
`GenChain.Fresh.of_subperm` (`:1441`) transports it **downward** along a
`nodes.Subperm`.  `GenChain.asMutBorrow?`'s payload carries exactly that for the
promise child — which is how `composeMutBorrow` discharges the promise call's
freshness (`SubtypeTCompose.lean:1393`). -/

/-- ⛔ **The promise child of a `Fresh` chain is `Fresh`.**  No hypothesis beyond
    the parent's freshness and the view firing.  **The alarm does not die here.** -/
theorem promise_fresh {p : Variance} {a b : Value}
    (ch : GenChain D Δ Γ p a b) (hf : ch.Fresh)
    (v) (hv : v ∈ ch.asMutBorrow?) :
    (v.2.2.2.2.2.2.2.2.2.1.1).Fresh :=
  GenChain.Fresh.of_subperm v.2.2.2.2.2.2.2.2.2.1.2.2 hf

/-- …and so is the current child, for completeness. -/
theorem current_fresh {p : Variance} {a b : Value}
    (ch : GenChain D Δ Γ p a b) (hf : ch.Fresh)
    (v) (hv : v ∈ ch.asMutBorrow?) :
    (v.2.2.2.2.2.2.2.2.2.2.1).Fresh :=
  GenChain.Fresh.of_sublist v.2.2.2.2.2.2.2.2.2.2.2.2 hf

/-! ## 2. `Reachable` — the three-step derivation, as a real term -/

/-- ✅✅ **The promise child of an ENTRY chain is `Reachable`.**  This is the
    candidate's step 3, built rather than argued: `Reachable.entry` supplies the
    parent, the view supplies the payload, and `Reachable.mutBorrowPromise`
    accepts it.

    ⚠ Note what is **not** assumed: nothing about the promise premises' rules.
    `SubtypeT.mutBorrow` constrains its **endpoints**, not the rule its promise
    premise applies — so `h₀`, `h₁` here range over *all* covariant elements the
    entry admits. -/
theorem entry_promise_reachable {a m b : Value}
    (h₀ : SubtypeVT D Δ Γ .covariant a m) (h₁ : SubtypeVT D Δ Γ .covariant m b)
    (v) (hv : v ∈ (GenChain.cons (Gen.base h₀)
      (GenChain.single (Gen.base h₁))).asMutBorrow?) :
    (v.2.2.2.2.2.2.2.2.2.1.1).Reachable :=
  GenChain.Reachable.mutBorrowPromise _ (.entry h₀ h₁) v hv

/-- ✅ **…and it is `Fresh` too**, given the entry is — which
    `GenChain.entry_fresh` proves for the stamped entry. -/
theorem entry_promise_fresh {a m b : Value}
    (h₀ : SubtypeVT D Δ Γ .covariant a m) (h₁ : SubtypeVT D Δ Γ .covariant m b)
    (hf : (GenChain.cons (Gen.base h₀) (GenChain.single (Gen.base h₁))).Fresh)
    (v) (hv : v ∈ (GenChain.cons (Gen.base h₀)
      (GenChain.single (Gen.base h₁))).asMutBorrow?) :
    (v.2.2.2.2.2.2.2.2.2.1.1).Fresh :=
  GenChain.Fresh.of_subperm v.2.2.2.2.2.2.2.2.2.1.2.2 hf

/-- ✅✅ **BOTH AT ONCE** — the exact conjunction the coverage theorem's
    hypotheses ask for, on the promise child of an entry. -/
theorem entry_promise_reachable_fresh {a m b : Value}
    (h₀ : SubtypeVT D Δ Γ .covariant a m) (h₁ : SubtypeVT D Δ Γ .covariant m b)
    (hf : (GenChain.cons (Gen.base h₀) (GenChain.single (Gen.base h₁))).Fresh)
    (v) (hv : v ∈ (GenChain.cons (Gen.base h₀)
      (GenChain.single (Gen.base h₁))).asMutBorrow?) :
    (v.2.2.2.2.2.2.2.2.2.1.1).Reachable ∧ (v.2.2.2.2.2.2.2.2.2.1.1).Fresh :=
  ⟨entry_promise_reachable h₀ h₁ v hv, entry_promise_fresh h₀ h₁ hf v hv⟩

/-! ## 3. ⚠ What remains — and it is the ONE thing that could still kill it

Everything above is **conditional on `hv : v ∈ ch.asMutBorrow?`**, i.e. on the
view **firing** on a two-element chain of covariant `mutBorrow` bases.  That is
the last unverified link, and it is a statement about `GenChain.asMutBorrow?`'s
`cons` case, not about `Reachable` or `Fresh`.

⚠ **If the view fires, the candidate stands**: §1 and §2 are unconditional given
`hv`, and neither `Reachable` nor `Fresh` excludes the promise child.

⚠ **The residual question is also where the promise child's SHAPE is decided** —
whether a two-element parent yields a two-element promise chain, and in which
order.  The claimed residue shape needs both.  ⛔ **I did not verify the view
fires, and I am not asserting it.** -/


/-! ## 4. ⛔ The last link, CLOSED BY CONSTRUCTION — the view fires

**[D]** `GenChain.asMutBorrow?`'s `cons` case (`Step/Loans.lean:1466-1482`) is

```lean
  | some w, some v => … ⟨.cons w.…promise (castLeft … v.…promise).1, …⟩
```

so on a two-element chain it builds a **two-element** promise chain, at
`p.reverse`, as `.cons (head's promise) (tail's promise)` — **in order**, not
reversed.  Below it is instantiated and the view is shown to fire by `rfl`. -/

/-- ✅✅ **`GenChain.asMutBorrow?` FIRES on a two-element chain of covariant
    `Subtype-MutableBorrow` bases** — universally quantified over both rules'
    lifetime and premise arguments. -/
theorem entry_asMutBorrow_isSome
    {α β γ : Option Lifetime} {τp τp' τp'' τc τc' τc'' : Value}
    (hlft₀ : LftGe Γ α β) (hp₀ : SubtypeT D Δ Γ τp' τp)
    (hc₀ : SubtypeT D Δ Γ τc τc')
    (hlft₁ : LftGe Γ β γ) (hp₁ : SubtypeT D Δ Γ τp'' τp')
    (hc₁ : SubtypeT D Δ Γ τc' τc'') :
    ((GenChain.cons
       (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
         (SubtypeT.mutBorrow (v₀ := .mutBorrow α τp τc)
           (v₁ := .mutBorrow β τp' τc') rfl rfl hlft₀ hp₀ hc₀)))
       (GenChain.single
         (Gen.base (Γ := Γ) (p := .covariant) (SubtypeVT.covariant
           (SubtypeT.mutBorrow (v₀ := .mutBorrow β τp' τc')
             (v₁ := .mutBorrow γ τp'' τc'') rfl rfl hlft₁ hp₁
             hc₁))))).asMutBorrow?).isSome = true := rfl

end PromiseReach
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.PromiseReach.promise_fresh
#print axioms BorrowCheck.BC.PromiseReach.current_fresh
#print axioms BorrowCheck.BC.PromiseReach.entry_promise_reachable
#print axioms BorrowCheck.BC.PromiseReach.entry_promise_fresh
#print axioms BorrowCheck.BC.PromiseReach.entry_promise_reachable_fresh
#print axioms BorrowCheck.BC.PromiseReach.entry_asMutBorrow_isSome
end Audit
