/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ContraCounterProbe —
  ⚠⚠⚠ **TESTING the candidate counterexample to `GenChain.viewFires`.**

  The chain, reached via `Reachable.entry` → `asMutBorrow?` →
  `Reachable.mutBorrowPromise`, at `p.reverse = .contravariant`:

  ```
  element 1 : base (contravariant (Subtype-MutableLoan       …))
  element 2 : base (contravariant (Subtype-MutableLoan-Same  …))
  ```

  ⚠ Everything is **universally quantified over both rules' premises**, so no
  result here can be an artefact of a chosen witness.

  ⛔ **This file does not defend the theorem.  It evaluates it.**
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage

namespace BorrowCheck.BC
namespace ContraCounterProbe

open GlobalCoverage

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- Element 1: a contravariant `base` at `Subtype-MutableLoan`. -/
noncomputable abbrev e₁ {a m : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hv : m = .mutLoan α τ) (hv' : a = .mutLoan β τ')
    (hl : LftLe Γ α β) (h : SubtypeT D Δ Γ τ τ') :
    Gen D Δ Γ .contravariant a m :=
  Gen.base (.contravariant (SubtypeT.mutLoan hv hv' hl h))

/-- Element 2: a contravariant `base` at `Subtype-MutableLoan-Same`. -/
noncomputable abbrev e₂ {m b : Value} {γ : Option Lifetime} {σ σ' : Value}
    (hw : b = σ) (hw' : m = .mutLoan γ σ') (hin : SubtypeT D Δ Γ σ σ') :
    Gen D Δ Γ .contravariant m b :=
  Gen.base (.contravariant (SubtypeT.mutLoanSame hw hw' hin))

/-! ## ⛔ THE VERDICT ON DISJUNCT 15

`gatedAtClaimedEnd` at `contravariant` is `headIsGated`, i.e. `Gen.IsGated` of
element 1.  `Gen.IsGated g` is
`g.asMutLoanRightLast?.isSome ∨ g.asForgetGate?.isSome ∨ g.asForgetGateFirst?.isSome`.
-/

/-- ⛔⛔ **DISJUNCT 15 DOES NOT FIRE.**  All three gate readers answer `none` on a
    contravariant `base` at `Subtype-MutableLoan`, by `rfl`, for **every**
    instantiation of the rule's premises.

    ⚠ So the polarity-aware marker of D7 does **not** rescue this chain.  The
    escape hatch is closed. -/
theorem head_not_gated {a m : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hv : m = .mutLoan α τ) (hv' : a = .mutLoan β τ')
    (hl : LftLe Γ α β) (h : SubtypeT D Δ Γ τ τ') :
    (e₁ hv hv' hl h).asMutLoanRightLast? = none ∧
      (e₁ hv hv' hl h).asForgetGate? = none ∧
      (e₁ hv hv' hl h).asForgetGateFirst? = none ∧
      -- ⚠ the contravariant front reader, added to `Gen.IsGated` in step 1's
      -- second widening; it too declines a `mutLoan` element.
      (e₁ hv hv' hl h).asMutLoanRightFirst? = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- …hence `Gen.IsGated` fails on the head outright. -/
theorem head_not_isGated {a m : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hv : m = .mutLoan α τ) (hv' : a = .mutLoan β τ')
    (hl : LftLe Γ α β) (h : SubtypeT D Δ Γ τ τ') :
    ¬ Gen.IsGated (e₁ hv hv' hl h) := by
  obtain ⟨h1, h2, h3, h4⟩ := head_not_gated hv hv' hl h
  rintro (x | x | x | x)
  · rw [h1] at x; exact absurd x (by simp)
  · rw [h2] at x; exact absurd x (by simp)
  · rw [h3] at x; exact absurd x (by simp)
  · rw [h4] at x; exact absurd x (by simp)


/-! ## ⚠⚠ STEP 3 — the rest of MY antecedent, checked honestly

Disjunct 15 is shut.  The remaining question is whether any hypothesis of
`GenChain.viewFires` **excludes** the chain — in which case it is category (a)
and no counterexample.  `Normal`, `NoRefl`, `FlipFree` and `AllUses NDS` all
plainly permit it (both elements are `Gen.base`).  ⚠ **That leaves
`NoStrandedElim`, which is mine, and which nobody has evaluated.**

`NoStrandedElim (cons g t)` is `t.headIsElim → Gen.IsElim g ∨ headMoves g t`.
⚠ Per the contravariant **swap**, element 2 (`mutLoanSame` at contravariant) is
read by `asMutLoanDeadLeftFirst?` — so it **is** `IsElim`, the antecedent fires,
and the chain is admitted **only if** element 1 is also `IsElim` or the pair
moves. -/

/-- ⚠ Element 1 (`mutLoan` at contravariant) is **not** an elimination: both
    `…DeadLeftFirst?` readers answer `none`, by `rfl`, for every premise. -/
theorem head_not_isElim {a m : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hv : m = .mutLoan α τ) (hv' : a = .mutLoan β τ')
    (hl : LftLe Γ α β) (h : SubtypeT D Δ Γ τ τ') :
    (e₁ hv hv' hl h).asMutLoanDeadLeftFirst? = none ∧
      (e₁ hv hv' hl h).asShrLoanDeadLeftFirst? = none :=
  ⟨rfl, rfl⟩

/-! ## ⚠⚠⚠ WHERE THE COUNTEREXAMPLE NOW HINGES — one pair-step evaluation

With disjunct 15 shut and element 1 not an elimination, `NoStrandedElim` reads

```
t.headIsElim → Gen.IsElim e₁ ∨ GenChain.headMoves e₁ t
```

⚠ Element 2 **is** `IsElim` (the contravariant swap: `descMutLoanDeadLeft?`
reads `mutLoanSame` at that polarity), so the antecedent fires; and
`head_not_isElim` above kills the left disjunct.  **So the whole question
reduces to `Gen.PairMoves e₁ e₂`** — i.e. to `pairStep?` or `pairContract?`
firing on `(contravariant mutLoan, contravariant mutLoanSame)`.

⚠⚠ **And the polarity of the answer is the opposite of the usual intuition:**

| `PairMoves e₁ e₂` | consequence |
|---|---|
| **fails** | ✅ `NoStrandedElim` is **false**, my antecedent **EXCLUDES** the chain, it is **category (a)** and there is **no counterexample** |
| **holds** | ⛔ the antecedent **admits** it, `ViewFires` must then be checked disjunct by disjunct, and a counterexample is live |

**So `PairMoves` failing is the good outcome**, and the entire alarm now rests on
one evaluation.

⚠ **I could not settle it by `rfl`.**  `Gen.pairContract?` reduces once its
classical `dite` is split (`unfold; split <;> rfl` — ✅ that half **is** `none`).
But `Gen.pairStep?` goes through `Gen.cancel?`, whose own scrutinee does not
reduce definitionally, so `split` leaves a `some r` branch that cannot be closed
without knowing `SubtypeVT.cancel?`/`pairRewrite?`'s arm list.  ⚠ **That arm list
is the remaining work, and it is a READING task, not a tactic task** — the terms
are opaque by construction.

**Precise next step for whoever takes it:** does `SubtypeVT.pairRewrite?` (or
`cancel?`) have an arm pairing `Subtype-MutableLoan` with
`Subtype-MutableLoan-Same` **at `contravariant`**?  ⚠ Note the swap means the
covariant arm list is *not* a guide.
-/


/-! ## ⚠⚠⚠ THE ALARM IS RETIRED — and `ViewFires` did NOT need a sixteenth disjunct

The diagnosis handed to me was: *"`ViewFires` enumerates views that fire on the
chain AS GIVEN and has no disjunct for `an adjacent pair REWRITES`; a SCAN
cannot be mirrored by a per-chain view enumeration; `Gen.PairMoves` is the
missing sixteenth disjunct."*

⛔ **That is wrong, and the theorem below is the proof.**  ⚠ `ViewFires` **already
has** the scan disjunct: number **14**, `c.asLoanCancel?.isSome`.
`GenChain.asLoanCancel?` *is* the segment scan — it is not a per-chain view — and
`GlobalCoverage.loanCancel_of_headMoves` (`HOLE 9`, proved) is exactly the bridge
from a moving adjacent pair to it.

✅ **So the very fact used to declare the theorem false — that `PairMoves` holds
on this pair — is what makes disjunct 14 fire.**  Taking `PairMoves` as a
hypothesis (it is the opaque step, settled by reading
`SubtypeT.pairRewrite?`'s productive `mutLoanSame × mutLoan` arm at
`Step/Loans.lean:2668-2683`, plus the argument **swap** in the contravariant arm
at `:2819`): -/

/-- ✅✅ **THE COUNTEREXAMPLE CHAIN IS CLAIMED BY `ViewFires` — disjunct 14.**

    ⚠ No new disjunct, no new machinery, no change to the statement.  `HOLE 9`
    was already the bridge; it had simply never been pointed at this chain. -/
theorem counterexample_is_claimed {a m b : Value} {α β : Option Lifetime}
    {τ τ' : Value} {γ : Option Lifetime} {σ σ' : Value}
    (hv : m = .mutLoan α τ) (hv' : a = .mutLoan β τ')
    (hl : LftLe Γ α β) (h : SubtypeT D Δ Γ τ τ')
    (hw : b = σ) (hw' : m = .mutLoan γ σ') (hin : SubtypeT D Δ Γ σ σ')
    (hD : D.WellFormed) (ctor : Nat)
    (hnr : (GenChain.cons (e₁ hv hv' hl h)
      (GenChain.single (e₂ hw hw' hin))).NoRefl)
    -- ⚠ the one opaque fact, established by reading rather than reduction
    (hpm : Gen.PairMoves (e₁ hv hv' hl h) (e₂ hw hw' hin)) :
    (GenChain.cons (e₁ hv hv' hl h)
      (GenChain.single (e₂ hw hw' hin))).ViewFires hnr hD ctor :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      (GenChain.asLoanCancelBlk?_isSome_of_asLoanCancel? _
        (GlobalCoverage.loanCancel_of_headMoves _ _ hpm))


end ContraCounterProbe
end BorrowCheck.BC
