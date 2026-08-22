/-
  Scratch.StrandedBase — the `[introduction, base]` census, checked in Lean.

  ⚠⚠ **Headline: the largest measured cell is NOT a stranding.**  The model
  reports `shrLoan` 24 times as an introduction's right neighbour — the biggest
  cell of 120.  In Lean that pair **moves**, by `rfl`, using a `pairRewrite?` row
  that has been shipped all along.

  Two facts do the work, and the first is what selects the pairing:

  * **endpoint composability** — an introduction's *right* endpoint must be the
    neighbour's *left* endpoint.  `mutLoanSame` ends at a `.mutLoan`
    (`Step/Loans.lean:3508`, `hv' : b = .mutLoan α τ'`), and a `shrLoan`
    comparison begins at a `.shrLoan`.  ⛔ **So `[mutLoanSame, shrLoan]` does not
    typecheck as an adjacent pair at all.**  The only introduction that can be
    followed by a `shrLoan` comparison is `shrLoanRight`, which ends at a
    `.shrLoan` (`:4189`, `hv' : b = .shrLoan α τ'`);
  * **[SRC]** `SubtypeT.pairRewrite?`'s `shrLoanRight` row has an inner
    `| shrLoan hw hw' hle hin' =>` arm (`Step/Loans.lean:2741`) — read from the
    `cases`, not from a name.

  ⇒ the cell is either **non-composable** (if the introduction is `mutLoanSame`)
  or **already claimed** (if it is `shrLoanRight`).  Either way it is not
  stranded.

  ⚠ This is consistent with the standing pattern that every model divergence so
  far has INFLATED apparent residue.  ⛔ It does **not** refute the other cells —
  `bot` 18, `mutLoan` 13 and the elimination side are untested here.

  Provenance: **[MC]** machine-checked, **[SRC]** read from source.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockAdjacency
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub

namespace BorrowCheck.BC
namespace StrandedBase

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- ⚠⚠ **The 24-cell moves.**  A `Subtype-SharedLoan-Right` introduction
    followed by a `Subtype-SharedLoan` comparison admits a local rewrite — so
    `Gen.PairMoves` holds and `NoStrandedIntro`'s obligation is discharged for
    this pair, with no widening of any kind.

    ⚠ Note the proof is `rfl`: nothing here is delicate. **[MC]** -/
theorem shrLoanRight_shrLoan_moves {α β : Option Lifetime} {τ τ' τ'' : Value}
    (hin : SubtypeT D Δ Γ τ τ') (hle : LftLe Γ α β)
    (hin' : SubtypeT D Δ Γ τ' τ'') :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.shrLoanRight (v₀ := τ) (v₁ := .shrLoan α τ')
          rfl rfl hin))).pairStep?
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.shrLoan (v₀ := .shrLoan α τ') (v₁ := .shrLoan β τ'')
          rfl rfl hle hin')))).isSome = true := rfl

/-- **Hence `Gen.PairMoves` for that pair**, in its unfolded form — so the
    `NoStrandedIntro` clause is satisfied, not violated. **[MC]** -/
theorem shrLoanRight_shrLoan_pairMoves {α β : Option Lifetime}
    {τ τ' τ'' : Value} (hin : SubtypeT D Δ Γ τ τ') (hle : LftLe Γ α β)
    (hin' : SubtypeT D Δ Γ τ' τ'') :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.shrLoanRight (v₀ := τ) (v₁ := .shrLoan α τ')
          rfl rfl hin))).pairStep?
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.shrLoan (v₀ := .shrLoan α τ') (v₁ := .shrLoan β τ'')
          rfl rfl hle hin')))).isSome = true ∨
      ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.shrLoanRight (v₀ := τ) (v₁ := .shrLoan α τ')
          rfl rfl hin))).pairContract?
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.shrLoan (v₀ := .shrLoan α τ') (v₁ := .shrLoan β τ'')
          rfl rfl hle hin')))).isSome = true :=
  Or.inl (shrLoanRight_shrLoan_moves hin hle hin')

/-- ⚠⚠ **The 13-cell moves too.**  A `mutLoanSame` introduction followed by a
    `Subtype-MutableLoan` comparison admits a local rewrite — this is
    `pairRewrite?`'s row 2 (`Step/Loans.lean:2668`), read from the `cases`.

    ⚠ Composability selects this pairing exactly as it did the 24-cell: a
    `mutLoanSame` introduction ends at a `.mutLoan` (`intro_mutLoanSame_right`),
    and a `mutLoan` comparison begins at one. **[MC]** -/
theorem mutLoanSame_mutLoan_moves {α β : Option Lifetime} {τ τ' τ'' : Value}
    (hin : SubtypeT D Δ Γ τ τ') (hle : LftLe Γ α β)
    (hin' : SubtypeT D Δ Γ τ' τ'') :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoanSame (v₀ := τ) (v₁ := .mutLoan α τ')
          rfl rfl hin))).pairStep?
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoan (v₀ := .mutLoan α τ') (v₁ := .mutLoan β τ'')
          rfl rfl hle hin')))).isSome = true := rfl

/-- **Hence `Gen.PairMoves` for the 13-cell**, unfolded. **[MC]** -/
theorem mutLoanSame_mutLoan_pairMoves {α β : Option Lifetime}
    {τ τ' τ'' : Value} (hin : SubtypeT D Δ Γ τ τ') (hle : LftLe Γ α β)
    (hin' : SubtypeT D Δ Γ τ' τ'') :
    ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoanSame (v₀ := τ) (v₁ := .mutLoan α τ')
          rfl rfl hin))).pairStep?
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoan (v₀ := .mutLoan α τ') (v₁ := .mutLoan β τ'')
          rfl rfl hle hin')))).isSome = true ∨
      ((Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoanSame (v₀ := τ) (v₁ := .mutLoan α τ')
          rfl rfl hin))).pairContract?
      (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (.mutLoan (v₀ := .mutLoan α τ') (v₁ := .mutLoan β τ'')
          rfl rfl hle hin')))).isSome = true :=
  Or.inl (mutLoanSame_mutLoan_moves hin hle hin')


end StrandedBase
end BorrowCheck.BC

/-! ## Axiom audit — every declaration in this module -/

section AxiomAudit
open BorrowCheck.BC.StrandedBase
#print axioms shrLoanRight_shrLoan_moves
#print axioms shrLoanRight_shrLoan_pairMoves
#print axioms mutLoanSame_mutLoan_moves
#print axioms mutLoanSame_mutLoan_pairMoves
end AxiomAudit
