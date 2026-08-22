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
    {τ τ' τ'' : Value} {α β : Option Lifetime}
    (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hf : ForgettableT D Δ Γ true τ)
    (hle : LftLe Γ α β) (hin' : SubtypeT D Δ Γ τ' τ'') :
    SubtypeT.pairRewrite?
      (SubtypeT.mutLoanRight (v₀ := τ) (v₁ := .mutLoan α τ') rfl rfl hin hf)
      (SubtypeT.mutLoan (v₀ := .mutLoan α τ') (v₁ := .mutLoan β τ'')
        rfl rfl hle hin') = none := rfl


/-! ## 3. ⚠⚠ RETRACTED — `contra_mutLoanRight_not_hasElemView` is FALSE, by design

**What this section used to say.**  A contravariant `Subtype-MutableLoan-Right`
element satisfied **none** of `Gen.HasElemView`'s then-fourteen disjuncts.  That
theorem is **withdrawn: it is now false.**

**Why.**  The skeleton owner added `asMutLoanRightFirst?` to `Gen.HasElemView`
(and to `Gen.IsGated`) **because of that theorem** — it named the missing
reader.  The widening makes the fifteenth disjunct **fire** on exactly this
element, so the old conclusion no longer holds.  ⚠ The tree briefly contained
both it and `EleventhVerdict.allElemView_holds`, which proves `AllElemView`
**holds** on the very chain; the `Scratch` target refused that, correctly.

⚠⚠ **Which died and which survived — stated explicitly, because this is the
mirror of the usual case.**  Elsewhere today a machine-checked *fact* held while
the *explanation* of it was wrong.  Here the reverse: **the theorem died and the
underlying fact survived.**  The fact is that `descMutLoanRight?` is
**covariant-only**, so the END-read view `asMutLoanRightLast?` cannot read this
element — which is precisely why a FRONT-read view had to be added.

⚠ **And the restatement is now definition-independent.**  The old statement was
quantified over `Gen.HasElemView`, so widening that definition falsified it.
`no_view_but_the_front_reader` below spells the fourteen views out, so no future
widening can falsify it — only make it less interesting. -/

section Retracted
variable {τ τ' : Value} {α : Option Lifetime}
variable (hin : SubtypeT D Δ (Γ.kill α) τ τ') (hfR : ForgettableT D Δ Γ true τ)

/-- The element in question: a contravariant `Subtype-MutableLoan-Right`. -/
noncomputable abbrev gateElem : Gen D Δ Γ .contravariant (.mutLoan α τ') τ :=
  Gen.base (SubtypeVT.contravariant (SubtypeT.mutLoanRight rfl rfl hin hfR))

/-- ✅ **THE SURVIVING FACT.**  The END-read view declines, because
    `descMutLoanRight?` is covariant-only.  This is what motivated the widening
    and it is unaffected by it. -/
theorem asMutLoanRightLast?_none_contra :
    (gateElem (Γ := Γ) hin hfR).asMutLoanRightLast? = none := rfl

/-- ✅ **The widening works.**  The FRONT-read view — the fifteenth disjunct —
    does read the element. -/
theorem asMutLoanRightFirst?_isSome_contra :
    (gateElem (Γ := Γ) hin hfR).asMutLoanRightFirst?.isSome = true := rfl

/-- ✅ **The old theorem's surviving content, restated definition-independently.**
    None of the **fourteen** views that predate the widening reads this element;
    the fifteenth is the only reader.  ⚠ Spelled out rather than quantified over
    `Gen.HasElemView`, so a future widening cannot falsify it. -/
theorem no_view_but_the_front_reader
    (hnr : (gateElem (Γ := Γ) hin hfR).isRefl? = none) :
    ¬ (((gateElem (Γ := Γ) hin hfR).asBoxB? hnr).isSome = true ∨
       ((gateElem (Γ := Γ) hin hfR).asTupleB? hnr).isSome = true ∨
       (gateElem (Γ := Γ) hin hfR).asAdtHeader?.isSome = true ∨
       (gateElem (Γ := Γ) hin hfR).asMutLoanB?.isSome = true ∨
       (gateElem (Γ := Γ) hin hfR).asShrLoanB?.isSome = true ∨
       (gateElem (Γ := Γ) hin hfR).asMutBorrowB?.isSome = true ∨
       (gateElem (Γ := Γ) hin hfR).asShrBorrowB?.isSome = true ∨
       (gateElem (Γ := Γ) hin hfR).asMutLoanSameLast?.isSome = true ∨
       (gateElem (Γ := Γ) hin hfR).asShrLoanRightLast?.isSome = true ∨
       (gateElem (Γ := Γ) hin hfR).asMutLoanDeadLeftFirst?.isSome = true ∨
       (gateElem (Γ := Γ) hin hfR).asShrLoanDeadLeftFirst?.isSome = true ∨
       (gateElem (Γ := Γ) hin hfR).asMutLoanRightLast?.isSome = true ∨
       (gateElem (Γ := Γ) hin hfR).asForgetGate?.isSome = true ∨
       (gateElem (Γ := Γ) hin hfR).asForgetGateFirst?.isSome = true) := by
  intro h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact Bool.noConfusion h

end Retracted

end SectionB
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.SectionB.pairMoves_mutLoan_mutLoanSame
#print axioms BorrowCheck.BC.SectionB.pairMoves_shrLoan_shrLoanRight
#print axioms BorrowCheck.BC.SectionB.pairMoves_shrLoanDeadLeft_shrLoan
#print axioms BorrowCheck.BC.SectionB.pairMoves_shrLoanDeadLeft_shrLoanRight
#print axioms BorrowCheck.BC.SectionB.pairRewrite?_none_mutLoanRight_mutLoan
#print axioms BorrowCheck.BC.SectionB.asMutLoanRightLast?_none_contra
#print axioms BorrowCheck.BC.SectionB.asMutLoanRightFirst?_isSome_contra
#print axioms BorrowCheck.BC.SectionB.no_view_but_the_front_reader
end Audit
