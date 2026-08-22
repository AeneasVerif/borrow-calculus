/-
  Scratch.ContraReach — does `wallShape_reachable` extend to CONTRAVARIANT
  two-element `base` chains?

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited.

  **Short answer: the ARGUMENT does not extend, but the CONCLUSION is not
  blocked either.**  A third outcome, not either of the two anticipated.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTReachable

namespace BorrowCheck.BC
namespace ContraReach

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## 1. The covariant fact, restated — and why its proof cannot be reused

`GenChain.Reachable.entry` (`SubtypeTReachable.lean:71-75`) is stated at
`.covariant` **literally**:

```lean
| entry {Γ} {a b c}
    (h₀ : SubtypeVT D Δ Γ .covariant a b)
    (h₁ : SubtypeVT D Δ Γ .covariant b c) :
    GenChain.Reachable (.cons (.base h₀) (.single (.base h₁)))
```

so the one-line proof of `WallReach.wallShape_reachable` — `.entry _ _` — has
**no contravariant analogue**: the constructor cannot be applied at
`.contravariant` at all.  That is a fact about the *term*, so the honest way to
record it is to state the covariant version and note the absence. -/

/-- ✅ The covariant fact (as in `WallReach`), for contrast. -/
theorem twoBase_cov_reachable {a m b : Value}
    (h₀ : SubtypeVT D Δ Γ .covariant a m) (h₁ : SubtypeVT D Δ Γ .covariant m b) :
    (GenChain.cons (Gen.base h₀) (GenChain.single (Gen.base h₁))).Reachable :=
  .entry h₀ h₁

/-! ## 2. ⚠⚠ But contravariant reachability is NOT blocked — `adtArg` supplies it

**[D]** `GenChain.Reachable.adtArg` (`SubtypeTReachable.lean:110-115`) concludes
at `ar.…args j hj hj'`, and `AdtArgsChain.args` (`Step/Adt.lean:1494-1495`) has
type

```lean
  args : ∀ j (hj) (hj'),
    GenChain D Δ Γ (p.compose ((D.lookup T).tyVarVariance j)) τs[j] τs'[j]
```

— **at the same `Γ`**, at the *composed* variance.  And `Variance.compose`
(`Declarations.lean:40-43`) has `.covariant, v => v`.

So from a **covariant** reachable parent, the `j`-th type-argument child is at
the **declared variance of that type variable**.  If the declaration makes it
contravariant, the child is a contravariant reachable chain **in the unkilled
context**. -/

/-- ✅ **[MC]** A covariant parent's ADT type-argument child sits at the declared
    variance — so a contravariant-declared parameter yields a contravariant
    child. -/
theorem compose_cov_contra : Variance.covariant.compose .contravariant
    = .contravariant := rfl

/-- ✅ …and a covariant-declared one keeps the polarity. -/
theorem compose_cov_cov : Variance.covariant.compose .covariant
    = .covariant := rfl

/-- ⚠ By contrast the **field** descent cannot flip: `AdtFieldsChain.fs`
    (`Step/Fields.lean:2280`) is at `p` itself. -/
theorem compose_contra_contra : Variance.contravariant.compose .contravariant
    = .covariant := rfl

/-! ## 3. ⚠ The one other polarity-flipping route, and its cost

**[D]** `GenChain.Reachable.mutLoanRightFront` concludes at `p.reverse` — but at
`Γ.kill α`, not at `Γ` (`MutLoanRight.lean:637`: the payload's chain is
`GenChain D Δ (Γ.kill α) p.reverse b τ'`).  **So that route only ever produces
contravariant chains in a KILLED context.** -/

theorem reverse_cov : Variance.covariant.reverse = .contravariant := rfl

/-! ## 4. ⚠⚠ The verdict, and the concrete test for the 11 chains

**The `entry` argument does NOT extend** — §1.  **But "unfalsifiable by the
model" does NOT follow** — §2: contravariant chains are reachable, at the
unkilled `Γ`, via `adtArg` at a contravariant-declared type variable.

⚠ **What §2 does *not* give is an ARBITRARY contravariant two-element chain.**
`adtArg`'s conclusion is `ar.…args j hj hj'` — a chain *determined by the
parent's `asAdtArg?` payload*, not a free choice of two `SubtypeVT`s.  This is
the same restriction `SubtypeTReachable`'s own header records for every descent
("premised on a reachable parent and that parent's view payload, exactly as the
sixteen descents are, so it cannot be instantiated at an arbitrary chain").

> **Concrete test for each of the 11 unadjudicated chains:**
> a contravariant two-element all-`base` chain `c : GenChain D Δ Γ .contravariant x y`
> is reachable by this route **iff** there is a reachable covariant parent whose
> `asAdtArg?` payload has `τs[j] = x`, `τs'[j] = y` and
> `(D.lookup T).tyVarVariance j = .contravariant`.
> **So: are the chain's endpoints the `j`-th type arguments of some ADT pair with
> a contravariant `j`-th parameter?**  If the model generated them from
> composability alone, with endpoints unrelated to any declaration, the answer is
> very likely **no** — but it is a per-chain question and it must be **checked**,
> not assumed.

⚠ **And the over-approximation cuts toward reachability**, as noted: `Reachable`
admits more than `composeFuel` truly reaches (`NoDeclSub.lean:15`), so a negative
answer here would be *stronger* than it looks, and a positive one weaker. -/

end ContraReach
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.ContraReach.twoBase_cov_reachable
#print axioms BorrowCheck.BC.ContraReach.compose_cov_contra
#print axioms BorrowCheck.BC.ContraReach.compose_cov_cov
#print axioms BorrowCheck.BC.ContraReach.compose_contra_contra
#print axioms BorrowCheck.BC.ContraReach.reverse_cov
end Audit
