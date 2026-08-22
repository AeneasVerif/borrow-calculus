import BorrowCheck.BC.Proofs.Transitivity.Step.Loans

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.ContraPairContract —
  **does `Gen.pairContract?` claim `(Subtype-MutableLoan,
  Subtype-MutableLoan-Right)` at `contravariant`?**

  ## ⚠⚠ ANSWER: **NO — it declines, and it declines for a structural reason.**

  `SubtypeT.pairContract?` (`Step/Loans.lean`) has exactly **two** productive
  arms, both keyed on the *left* derivation's head constructor:

  * `(shrBorrowDeadRight, shrBorrow)`
  * `(mutBorrowDeadRight, mutBorrow)`

  and an outer `| _ => exact none` catch-all.  **There is no `mutLoan` arm and
  no `mutLoanRight` arm anywhere in the contraction.**  So the pair is declined
  whatever its premises are, at *every* polarity — this is not a fact about
  lifetimes, contexts or the measure, it is a fact about which two rules the
  contraction was written for.

  ## ⚠ Why `rfl` on `Gen.pairContract?` is inconclusive, and how to get past it

  `Gen.pairContract?` opens with

  ```lean
  @dite _ (D.WellFormed ∧ a.WellFormed D Δ) (Classical.propDecidable _) …
  ```

  `Classical.propDecidable` is **opaque**, so no `rfl` can reduce the guard in
  either direction — which is exactly why a direct `rfl` reports nothing.  The
  way through is **not** to decide the guard but to observe that *both* of its
  branches yield `none`: `split` it, and discharge each side.  That is the same
  device `Scratch/BlockComparison.lean:562` uses for `pairContract_none_of_blockR`.

  ⚠ So "inconclusive by `rfl`" was a statement about the **classical guard**,
  not about the contraction.  The contraction itself is decided by `rfl` once
  the guard is split.

  ## Scope of this result

  ⚠ This settles **`Gen.pairContract?` only** — one of the two views
  `GenChain.asLoanCancel?` consults.  It says nothing about `Gen.pairStep?`
  (already reported to decline by `rfl`) nor about any other dispatch arm.
-/

namespace BorrowCheck.BC
namespace ContraPairContract

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — element level: neither loan rule is a contraction head -/

/-- **`Subtype-MutableLoan` on the left ⇒ the contraction declines**, whatever
    the right derivation is and whatever the premises are. -/
theorem subtypeT_pairContract?_mutLoan_none
    {a m b : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : a = .mutLoan α τ) (h₁ : m = .mutLoan β τ')
    (hle : LftLe Γ α β) (hs : SubtypeT D Δ Γ τ τ')
    (hh : SubtypeT D Δ Γ m b) :
    SubtypeT.pairContract? hD hwa (.mutLoan h₀ h₁ hle hs) hh = none := rfl

/-- **`Subtype-MutableLoan-Right` on the left ⇒ the contraction declines.**
    This is the arm that carries the `Γ.kill α` premise; the contraction never
    looks at it. -/
theorem subtypeT_pairContract?_mutLoanRight_none
    {a m b : Value} {α : Option Lifetime} {τ τ' : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : a = τ) (h₁ : m = .mutLoan α τ')
    (hs : SubtypeT D Δ (Γ.kill α) τ τ') (hf : ForgettableT D Δ Γ true τ)
    (hh : SubtypeT D Δ Γ m b) :
    SubtypeT.pairContract? hD hwa (.mutLoanRight h₀ h₁ hs hf) hh = none := rfl

/-! ## §2 — ⚠⚠ THE ROW ITSELF, at `contravariant`

A `Gen … .contravariant a m` wraps a `SubtypeT … m a` — the derivation runs
backwards — and `SubtypeVT.pairContract?` hands the pair to
`SubtypeT.pairContract?` **swapped** (`Step/Loans.lean`, the `contravariant`
arm: `SubtypeT.pairContract? hD hwb h₀ g₀`).

⚠ So the contravariant row `(mutLoan, mutLoanRight)` is tested as
`(mutLoanRight, mutLoan)`.  Both orders are covered below, so the verdict does
not depend on getting that orientation right — which, given how often
front/end orientation has bitten this project, is the point.
-/

/-- ⚠⚠ **THE ANSWER.**  The contravariant adjacent pair
    `(Subtype-MutableLoan, Subtype-MutableLoan-Right)` is **declined** by
    `Gen.pairContract?`, universally in all premises of both rules.

    Note the `split`: it is the **classical guard** that `rfl` cannot see
    through, not the contraction. -/
theorem gen_pairContract?_contra_mutLoan_mutLoanRight_none
    {a m b : Value} {α β : Option Lifetime} {τ τ' : Value}
    {α' : Option Lifetime} {σ σ' : Value}
    (h₀ : m = .mutLoan α τ) (h₁ : a = .mutLoan β τ')
    (hle : LftLe Γ α β) (hs : SubtypeT D Δ Γ τ τ')
    (k₀ : b = σ) (k₁ : m = .mutLoan α' σ')
    (ks : SubtypeT D Δ (Γ.kill α') σ σ') (kf : ForgettableT D Δ Γ true σ) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .contravariant)
        (.contravariant (SubtypeT.mutLoan h₀ h₁ hle hs))).pairContract?
      (Gen.base (.contravariant (SubtypeT.mutLoanRight k₀ k₁ ks kf))) = none := by
  simp only [Gen.pairContract?]
  split
  · rfl
  · rfl

/-- **The mirror order**, for completeness: `(mutLoanRight, mutLoan)` at
    `contravariant` is declined too.  Together with the theorem above, the
    verdict is orientation-independent. -/
theorem gen_pairContract?_contra_mutLoanRight_mutLoan_none
    {a m b : Value} {α β : Option Lifetime} {τ τ' : Value}
    {α' : Option Lifetime} {σ σ' : Value}
    (h₀ : m = σ) (h₁ : a = .mutLoan α' σ')
    (hs : SubtypeT D Δ (Γ.kill α') σ σ') (hf : ForgettableT D Δ Γ true σ)
    (k₀ : b = .mutLoan α τ) (k₁ : m = .mutLoan β τ')
    (kle : LftLe Γ α β) (ks : SubtypeT D Δ Γ τ τ') :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .contravariant)
        (.contravariant (SubtypeT.mutLoanRight h₀ h₁ hs hf))).pairContract?
      (Gen.base (.contravariant (SubtypeT.mutLoan k₀ k₁ kle ks))) = none := by
  simp only [Gen.pairContract?]
  split
  · rfl
  · rfl

/-! ## §3 — the same verdict at `covariant`, for contrast

⚠ The contraction declines this pair at **covariant** too.  So whatever claims
the covariant row (`Row3.lean` reports it CLAIMED), **it is not
`Gen.pairContract?`** — worth knowing before anyone attributes the covariant
row's coverage to the contraction.
-/

theorem gen_pairContract?_cov_mutLoan_mutLoanRight_none
    {a m b : Value} {α β : Option Lifetime} {τ τ' : Value}
    {α' : Option Lifetime} {σ σ' : Value}
    (h₀ : a = .mutLoan α τ) (h₁ : m = .mutLoan β τ')
    (hle : LftLe Γ α β) (hs : SubtypeT D Δ Γ τ τ')
    (k₀ : m = σ) (k₁ : b = .mutLoan α' σ')
    (ks : SubtypeT D Δ (Γ.kill α') σ σ') (kf : ForgettableT D Δ Γ true σ) :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.mutLoan h₀ h₁ hle hs))).pairContract?
      (Gen.base (.covariant (SubtypeT.mutLoanRight k₀ k₁ ks kf))) = none := by
  simp only [Gen.pairContract?]
  split
  · rfl
  · rfl

/-! ## §4 — ⚠⚠ CONTROLS: the method must be able to say "claims", or it says nothing

A `rfl`-proof of `= none` is worthless if the same tactic proves `= none` for a
pair the contraction **does** claim.  This project has been burned by exactly
that shape of non-result, so the discriminating power is checked here rather
than assumed.
-/

/-- ✅ **POSITIVE CONTROL** — the pair the contraction *is* written for,
    `(shrBorrowDeadRight, shrBorrow)`, comes out **`some`** under the same
    reduction, once the classical guard is discharged with `dif_pos`.

    ⚠ So `Gen.pairContract?` is **not** uniformly `none`, the `split … rfl`
    method is **not** a universal solvent, and the `= none` results in §1–§3 are
    genuine refusals rather than an artefact of an irreducible term. -/
theorem control_positive_shrBorrow_claims
    {v₀ : Value} {α β : Option Lifetime} {τ τ' : Value}
    (hD : D.WellFormed) (hwa : v₀.WellFormed D Δ)
    (hd : LftDead Γ α) (hf : ForgettableT D Δ Γ false v₀)
    (hc : Compat D v₀ (.shrBorrow α τ))
    (hle : LftGe Γ α β) (hss : SharedSubtype D Δ Γ τ τ') :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.shrBorrowDeadRight (v₀ := v₀) (α := α) (τ := τ)
          rfl hd hf hc))).pairContract?
      (Gen.base (.covariant (SubtypeT.shrBorrow (α := α) (τ := τ) (β := β)
        (τ' := τ') rfl rfl hle hss)))).isSome = true := by
  simp only [Gen.pairContract?]
  split
  · rfl
  · next hw => exact absurd (And.intro hD hwa) hw

/-- ✅ **NEGATIVE CONTROL** — a deliberately wrong claim.  If this were
    provable by the same means, §2's verdict would be meaningless.  It is
    stated as its refutation: the declined pair is **not** `isSome`. -/
theorem control_negative_contraRow_not_isSome
    {a m b : Value} {α β : Option Lifetime} {τ τ' : Value}
    {α' : Option Lifetime} {σ σ' : Value}
    (h₀ : m = .mutLoan α τ) (h₁ : a = .mutLoan β τ')
    (hle : LftLe Γ α β) (hs : SubtypeT D Δ Γ τ τ')
    (k₀ : b = σ) (k₁ : m = .mutLoan α' σ')
    (ks : SubtypeT D Δ (Γ.kill α') σ σ') (kf : ForgettableT D Δ Γ true σ) :
    ¬ (((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .contravariant)
        (.contravariant (SubtypeT.mutLoan h₀ h₁ hle hs))).pairContract?
      (Gen.base (.contravariant
        (SubtypeT.mutLoanRight k₀ k₁ ks kf)))).isSome = true) := by
  rw [gen_pairContract?_contra_mutLoan_mutLoanRight_none h₀ h₁ hle hs k₀ k₁ ks kf]
  simp

end ContraPairContract
end BorrowCheck.BC
