/-
  Scratch.SectionBAdjudication — the eleven §B chains, adjudicated.

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
  ⛔ No shipped file edited (`Step/Loans.lean` untouched — other agents own it).

  §B (`ModelResidue.lean:20-24`) is 11 chains over 5 shapes, all
  **contravariant**, all two-element all-`base`:

    mutLoan+mutLoanRight            1
    mutLoan+mutLoanSame             2
    shrLoan+shrLoanRight            3
    shrLoanDeadLeft+shrLoan         4
    shrLoanDeadLeft+shrLoanRight    1

  ## The disjunct-14 test, and the swap

  ⚠ `SubtypeVT.pairRewrite?`'s contravariant arm calls `h₀.pairRewrite? g₀`
  (`Step/Loans.lean:2816-2823`) — **arguments SWAPPED**.  So a contravariant
  chain `[R₀, R₁]` needs the row `R₁ × R₀`, not `R₀ × R₁`.

  **[D] The productive rows of `SubtypeT.pairRewrite?`** (`:2650-2780`):
  `mutLoanSame × {mutLoanDeadLeft, mutLoan}`, `mutLoan × mutLoanDeadLeft`,
  `mutLoanRight × mutLoanDeadLeft`, `shrLoanRight × {shrLoanDeadLeft, shrLoan}`,
  `shrLoan × shrLoanDeadLeft`; everything else `| _ => exact none`.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.GlobalCoverage
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleGated

namespace BorrowCheck.BC
namespace SectionB

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## 1. The four CLAIMED shapes — 10 of the 11 chains

Each is a contravariant two-element `base` chain; each fires
`SubtypeVT.pairRewrite?` **by `rfl`** after the swap, hence `Gen.pairStep?`,
hence `Gen.PairMoves`, hence `asLoanCancel?` (disjunct 14) via
`GlobalCoverage.loanCancel_of_headMoves`. -/

section Claimed
variable {a b m : Value} {α β γ : Option Lifetime} {τ τ' τ'' : Value}

/-- Shape `mutLoan+mutLoanSame` (2 chains). Needs `mutLoanSame × mutLoan`. -/
theorem pairMoves_mutLoan_mutLoanSame
    (hle : LftLe Γ α β) (hin : SubtypeT D Δ Γ τ τ')
    (hin' : SubtypeT D Δ Γ b τ) :
    Gen.PairMoves
      (Gen.base (Γ := Γ) (p := .contravariant) (SubtypeVT.contravariant
        (SubtypeT.mutLoan (v₀ := .mutLoan α τ) (v₁ := .mutLoan β τ')
          rfl rfl hle hin)))
      (Gen.base (Γ := Γ) (p := .contravariant) (SubtypeVT.contravariant
        (SubtypeT.mutLoanSame (v₀ := b) (v₁ := .mutLoan α τ) rfl rfl hin'))) := by
  refine Or.inl ?_
  simp only [Gen.pairStep?]
  split
  · rfl
  · rfl

/-- Shape `shrLoan+shrLoanRight` (3 chains). Needs `shrLoanRight × shrLoan`. -/
theorem pairMoves_shrLoan_shrLoanRight
    (hle : LftLe Γ α β) (hin : SubtypeT D Δ Γ τ τ')
    (hin' : SubtypeT D Δ Γ b τ) :
    Gen.PairMoves
      (Gen.base (Γ := Γ) (p := .contravariant) (SubtypeVT.contravariant
        (SubtypeT.shrLoan (v₀ := .shrLoan α τ) (v₁ := .shrLoan β τ')
          rfl rfl hle hin)))
      (Gen.base (Γ := Γ) (p := .contravariant) (SubtypeVT.contravariant
        (SubtypeT.shrLoanRight (v₀ := b) (v₁ := .shrLoan α τ)
          rfl rfl hin'))) := by
  refine Or.inl ?_
  simp only [Gen.pairStep?]
  split
  · rfl
  · rfl

/-- Shape `shrLoanDeadLeft+shrLoan` (4 chains). Needs `shrLoan × shrLoanDeadLeft`. -/
theorem pairMoves_shrLoanDeadLeft_shrLoan
    (hd : LftDead Γ α) (hin : SubtypeT D Δ Γ τ a)
    (hle : LftLe Γ β α) (hin' : SubtypeT D Δ Γ τ' τ) :
    Gen.PairMoves
      (Gen.base (Γ := Γ) (p := .contravariant) (SubtypeVT.contravariant
        (SubtypeT.shrLoanDeadLeft (v₀ := .shrLoan α τ) (v₁ := a)
          rfl rfl hd hin)))
      (Gen.base (Γ := Γ) (p := .contravariant) (SubtypeVT.contravariant
        (SubtypeT.shrLoan (v₀ := .shrLoan β τ') (v₁ := .shrLoan α τ)
          rfl rfl hle hin'))) := by
  refine Or.inl ?_
  simp only [Gen.pairStep?]
  split
  · rfl
  · rfl

/-- Shape `shrLoanDeadLeft+shrLoanRight` (1 chain).
    Needs `shrLoanRight × shrLoanDeadLeft`. -/
theorem pairMoves_shrLoanDeadLeft_shrLoanRight
    (hd : LftDead Γ α) (hin : SubtypeT D Δ Γ τ a)
    (hin' : SubtypeT D Δ Γ b τ) :
    Gen.PairMoves
      (Gen.base (Γ := Γ) (p := .contravariant) (SubtypeVT.contravariant
        (SubtypeT.shrLoanDeadLeft (v₀ := .shrLoan α τ) (v₁ := a)
          rfl rfl hd hin)))
      (Gen.base (Γ := Γ) (p := .contravariant) (SubtypeVT.contravariant
        (SubtypeT.shrLoanRight (v₀ := b) (v₁ := .shrLoan α τ)
          rfl rfl hin'))) := by
  refine Or.inl ?_
  simp only [Gen.pairStep?]
  split
  · rfl
  · rfl

end Claimed

/-! ## 2. ⛔ The ONE shape that is NOT claimed by disjunct 14

`mutLoan+mutLoanRight` at contravariant needs the row `mutLoanRight × mutLoan`.
**[D]** `SubtypeT.pairRewrite?`'s `mutLoanRight` outer case admits **only**
`mutLoanDeadLeft` and then `| _ => exact none` (`Step/Loans.lean:2705-2723`). -/

/-- ⛔ **The rewrite declines**, by `rfl`. -/
theorem pairRewrite?_none_mutLoanRight_mutLoan
    {a b τ τ' τ'' : Value} {α β : Option Lifetime}
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hf : ForgettableT D Δ Γ true τ)
    (hle : LftLe Γ α β) (hin' : SubtypeT D Δ Γ τ' τ'') :
    SubtypeT.pairRewrite?
      (SubtypeT.mutLoanRight (v₀ := τ) (v₁ := .mutLoan α τ') rfl rfl hin hf)
      (SubtypeT.mutLoan (v₀ := .mutLoan α τ') (v₁ := .mutLoan β τ'')
        rfl rfl hle hin') = none := rfl


/-! ## 3. ⛔⛔ The survivor FAILS `AllElemView` — it is step-1 work, and step 1 does not cover it

**[D]** `Gen.HasElemView` (`GlobalCoverage.lean:414-423`) lists
`asMutLoanRightLast?` but **not** `asMutLoanRightFirst?`.  And
**[MC, already in the tree]** `ModelResidue.descMutLoanRight?_contra_eq_none`:
`descMutLoanRight?` is covariant-only.

So a **contravariant `Subtype-MutableLoan-Right` element** is read by no element
view at all. -/

/-- ⛔⛔ **A contravariant `Subtype-MutableLoan-Right` element has NO element
    view.**  All fourteen disjuncts of `Gen.HasElemView` decline. -/
theorem contra_mutLoanRight_not_hasElemView
    {τ τ' : Value} {α : Option Lifetime}
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hf : ForgettableT D Δ Γ true τ)
    (hnr : (Gen.base (Γ := Γ) (p := .contravariant) (SubtypeVT.contravariant
      (SubtypeT.mutLoanRight (v₀ := τ) (v₁ := .mutLoan α τ')
        rfl rfl hin hf))).isRefl? = none) :
    ¬ Gen.HasElemView (Gen.base (Γ := Γ) (p := .contravariant)
      (SubtypeVT.contravariant (SubtypeT.mutLoanRight (v₀ := τ)
        (v₁ := .mutLoan α τ') rfl rfl hin hf))) hnr := by
  intro h
  simp only [Gen.HasElemView] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact Bool.noConfusion h

end SectionB
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.SectionB.pairMoves_mutLoan_mutLoanSame
#print axioms BorrowCheck.BC.SectionB.pairMoves_shrLoan_shrLoanRight
#print axioms BorrowCheck.BC.SectionB.pairMoves_shrLoanDeadLeft_shrLoan
#print axioms BorrowCheck.BC.SectionB.pairMoves_shrLoanDeadLeft_shrLoanRight
#print axioms BorrowCheck.BC.SectionB.pairRewrite?_none_mutLoanRight_mutLoan
#print axioms BorrowCheck.BC.SectionB.contra_mutLoanRight_not_hasElemView
end Audit
