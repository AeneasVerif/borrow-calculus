/-
  Scratch.ComposeTableElim — the elimination half of the endpoint-composability
  table, plus the last intro-side cell.

  ⚠ Companion to `Scratch/ComposeTable.lean`, which did the introduction half.
  ⚠⚠ **Two-sided from the start**, per that file's correction: a one-sided list
  cannot exclude anything, because exclusion needs the *other* element's
  endpoint.

  ⚠ **Imports deliberately narrow** — only `Transitivity.NoDeclSub`.  Everything
  here is about `Gen`-level views and rules, so nothing from `Scratch/` is
  needed, and the module builds without the `Scratch` chain.

  Provenance: **[MC]** machine-checked, **[SRC]** read from source.
-/
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub

namespace BorrowCheck.BC
namespace ComposeTableElim

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a m b : Value}

/-! # ⚠⚠ The polarity swap — CHECKED, not assumed

`GlobalCoverage`'s classes are defined from the **views**, and the views are
variance-cased.  **[SRC]** `Step/Loans.lean`:

| view | covariant reads | **contravariant reads** | invariant reads |
| --- | --- | --- | --- |
| `descMutLoanSame?` (`:1998`) | `mutLoanSame` | ⚠ **`mutLoanDeadLeft`** | `mutLoanSame` |
| `descMutLoanDeadLeft?` (`:2255`) | `mutLoanDeadLeft` | ⚠ **`mutLoanSame`** | `mutLoanDeadLeft` |

⛔ **So at contravariant the introduction and elimination classes are fed by the
OPPOSITE rules.**  A rule-level table would therefore need restating per
variance, and a covariant rule list would mis-classify every contravariant
element.

✅ **The view-level table below is unaffected, and this is why**: each lemma
reads the endpoint equation out of *the view's own payload*.  When the
`SubtypeVT.contravariant` wrapper swaps a rule's endpoints, the payload it
presents is swapped with it — so the view still reports the endpoint it claims
to.  ⚠ **I checked this rather than assuming it**; it is the reason the
introduction-side table needed no per-variance rows either. -/

/-! # The elimination side — LEFT endpoints

`Gen.IsElim h` is `h.asMutLoanDeadLeftFirst?.isSome ∨ h.asShrLoanDeadLeftFirst?.isSome`
(written unfolded here so this module need not import `GlobalCoverage.lean`).
Both views carry a **left**-endpoint `PLift`. -/

/-- **Row 1.**  A dead-left mutable-loan elimination begins at a **mutable
    loan**. **[MC]** -/
theorem elim_mutLoanDeadLeft_left (h : Gen D Δ Γ p m b)
    (hx : h.asMutLoanDeadLeftFirst?.isSome = true) :
    ∃ α τ, m = .mutLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τ, _, ⟨he⟩, _⟩ := w
  exact ⟨α, τ, he⟩

/-- **Row 2.**  …and the shared-loan one at a **shared loan**. **[MC]** -/
theorem elim_shrLoanDeadLeft_left (h : Gen D Δ Γ p m b)
    (hx : h.asShrLoanDeadLeftFirst?.isSome = true) :
    ∃ α τ, m = .shrLoan α τ := by
  obtain ⟨w, _⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨α, τ, _, ⟨he⟩, _⟩ := w
  exact ⟨α, τ, he⟩

/-- ⚠⚠ **The elimination side, complete — and it is the exact mirror of
    `intro_ends_in_loan`.**  An elimination **begins** at a loan, mutable or
    shared, and at nothing else.

    ⛔ **Consequence for `NoStrandedElim`**: its clause fires only when the
    tail's head is an elimination, so the LEFT element's **right** endpoint must
    be a `.mutLoan` or a `.shrLoan`.  Any element ending at a `.box`, `.tuple`,
    `.adt`, `.cons`, `.mutBorrow`, `.shrBorrow`, `.lit`, `.var` or `.bot`
    **cannot precede an elimination at all**, so no such pair can be a stranding.

    ⚠ Note the direction carefully: on the introduction side the constraint fell
    on the **neighbour's left** endpoint (and for the forget-right family that
    was unconstrained, which is what made the `bot` exclusion wrong).  **Here it
    falls on the LEFT element's RIGHT endpoint**, which is a different — and
    genuinely restrictive — slot. **[MC]** -/
theorem elim_starts_at_loan (h : Gen D Δ Γ p m b)
    (he : h.asMutLoanDeadLeftFirst?.isSome = true ∨
      h.asShrLoanDeadLeftFirst?.isSome = true) :
    (∃ α τ, m = .mutLoan α τ) ∨ (∃ α τ, m = .shrLoan α τ) := by
  rcases he with h' | h'
  · exact Or.inl (elim_mutLoanDeadLeft_left h h')
  · exact Or.inr (elim_shrLoanDeadLeft_left h h')

/-! # ⚠⚠ The last intro-side cell — `shrLoanRight` (1)

⛔ **It is not a stranding, and for a reason none of the other cells had.**

`GenChain.NoStrandedIntro`'s clause is

    Gen.IsIntro g → t.headIsIntro ∨ GenChain.headMoves g t

so it is satisfied whenever the **neighbour is itself an introduction** — the
end-read view simply walks past `g` and meets the neighbour closer to the end.

⚠⚠ **`shrLoanRight` IS an introduction**: it is one of the two views `Gen.IsIntro`
names.  So `[introduction, shrLoanRight]` discharges the clause by its *first*
disjunct, with no rewrite required and no appeal to `pairRewrite?` at all. -/

/-- ⚠⚠ **The `shrLoanRight` cell is claimed by `headIsIntro`, not by a rewrite.**
    A `Subtype-SharedLoan-Right` element is an introduction, so whatever precedes
    it, `NoStrandedIntro`'s clause is satisfied by the disjunct that requires
    nothing of the pair. **[MC]** -/
theorem shrLoanRight_isIntro {α : Option Lifetime} {τ τ' : Value}
    (hin : SubtypeT D Δ Γ τ τ') :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.shrLoanRight (v₀ := τ) (v₁ := .shrLoan α τ')
          rfl rfl hin))).asMutLoanSameLast?.isSome = true ∨
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.shrLoanRight (v₀ := τ) (v₁ := .shrLoan α τ')
          rfl rfl hin))).asShrLoanRightLast?.isSome = true :=
  Or.inr (Gen.asShrLoanRightLast?_isSome_shrLoanRight rfl rfl hin)

/-! # ⚠⚠ The elimination-side CLAIM CHECK — all four cells resolved

The model's elim-side census was `mutLoan` 21, `shrLoan` 21,
`shrBorrowDeadRight` 1, `shrLoanDeadLeft` 1, as the **left** neighbour of a
stranded elimination.  All four resolve, by three different mechanisms:

| cell | n | verdict |
| --- | --: | --- |
| `shrBorrowDeadRight` | 1 | ⛔ **non-composable** — ends at a `.shrBorrow`, and `elim_starts_at_loan` says an elimination begins at a loan |
| `mutLoan` | 21 | ⛔ **claimed** — `mutLoan_mutLoanDeadLeft_moves` |
| `shrLoan` | 21 | ⛔ **claimed** — `shrLoan_shrLoanDeadLeft_moves` |
| `shrLoanDeadLeft` | 1 | ⛔ **claimed by `IsElim` itself** — `shrLoanDeadLeft_isElim` |

⚠ Note the third mechanism is the mirror of `shrLoanRight_isIntro`:
`NoStrandedElim`'s clause is `t.headIsElim → Gen.IsElim g ∨ headMoves g t`, so a
left neighbour that is **itself** an elimination discharges it by the *first*
disjunct, with no rewrite required.

⚠ Both `moves` proofs are `rfl`, and both had to exclude `cancel?` as well —
`Gen.pairStep?` tries `cancel?` first and only then falls back to the full
`pairRewrite?` (`Step/Loans.lean:3094-3096`).  Since `pairStep?` is `some` here,
that ordering is harmless; it would have mattered only for a decline. -/

/-- ⚠⚠ **The 21-cell (`mutLoan`) is claimed.**  A `Subtype-MutableLoan`
    comparison followed by a dead-left elimination admits a local rewrite —
    `pairRewrite?`'s row 2. **[MC]** -/
theorem mutLoan_mutLoanDeadLeft_moves {α β : Option Lifetime} {τ τ' τ'' : Value}
    (hle : LftLe Γ α β) (hin : SubtypeT D Δ Γ τ τ')
    (hd : LftDead Γ β) (hin' : SubtypeT D Δ Γ τ' τ'') :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoan (v₀ := .mutLoan α τ) (v₁ := .mutLoan β τ')
          rfl rfl hle hin))).pairStep?
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoanDeadLeft (v₀ := .mutLoan β τ') (v₁ := τ'')
          rfl rfl hd hin')))).isSome = true := rfl

/-- ⚠⚠ **The other 21-cell (`shrLoan`) is claimed.** **[MC]** -/
theorem shrLoan_shrLoanDeadLeft_moves {α β : Option Lifetime} {τ τ' τ'' : Value}
    (hle : LftLe Γ α β) (hin : SubtypeT D Δ Γ τ τ')
    (hd : LftDead Γ β) (hin' : SubtypeT D Δ Γ τ' τ'') :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.shrLoan (v₀ := .shrLoan α τ) (v₁ := .shrLoan β τ')
          rfl rfl hle hin))).pairStep?
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.shrLoanDeadLeft (v₀ := .shrLoan β τ') (v₁ := τ'')
          rfl rfl hd hin')))).isSome = true := rfl

/-- ⚠ **A `shrLoanDeadLeft` left neighbour is itself an elimination**, so
    `NoStrandedElim`'s clause is discharged by its first disjunct — the mirror of
    `shrLoanRight_isIntro`. **[MC]** -/
theorem shrLoanDeadLeft_isElim {α : Option Lifetime} {τ τ' : Value}
    (hd : LftDead Γ α) (hin : SubtypeT D Δ Γ τ τ') :
    (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.shrLoanDeadLeft (v₀ := .shrLoan α τ) (v₁ := τ')
          rfl rfl hd hin))).asMutLoanDeadLeftFirst?.isSome = true ∨
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.shrLoanDeadLeft (v₀ := .shrLoan α τ) (v₁ := τ')
          rfl rfl hd hin))).asShrLoanDeadLeftFirst?.isSome = true :=
  Or.inr (Gen.asShrLoanDeadLeftFirst?_isSome_shrLoanDeadLeft rfl rfl hd hin)


end ComposeTableElim
end BorrowCheck.BC

/-! ## Axiom audit — every declaration in this module -/

section AxiomAudit
open BorrowCheck.BC.ComposeTableElim
#print axioms elim_mutLoanDeadLeft_left
#print axioms elim_shrLoanDeadLeft_left
#print axioms elim_starts_at_loan
#print axioms shrLoanRight_isIntro
#print axioms mutLoan_mutLoanDeadLeft_moves
#print axioms shrLoan_shrLoanDeadLeft_moves
#print axioms shrLoanDeadLeft_isElim
end AxiomAudit
