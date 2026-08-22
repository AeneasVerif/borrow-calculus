/-
  Scratch.StrandedTarget — step 2's intro-side target, pinned in Lean.

  ⚠⚠ **`[mutLoanSame, mutLoanRight]` at covariant is a genuine stranding.**
  Both halves of `Gen.PairMoves` decline, machine-checked below, so the
  `NoStrandedIntro` clause is VIOLATED on this pair.

  Why it survived when the 24- and 13-cells did not:

  * **[SRC]** `SubtypeT.pairRewrite?`'s `mutLoanSame` row has inner arms for
    `mutLoanDeadLeft` and `mutLoan` only, then `| _ => exact none`
    (`Step/Loans.lean:2651-2684`) — `mutLoanRight` is not among them;
  * **[SRC]** `SubtypeT.pairContract?` has just **two** productive rows,
    `shrBorrowDeadRight × shrBorrow` and `mutBorrowDeadRight × mutBorrow`, then
    `| _ => exact none` (`:2906+`) — `mutLoanSame` is not among them;
  * ⚠ and `Gen.pairStep?` tries `cancel?` **first** (`:3094-3096`), so both
    routes had to be excluded — "not in the rewrite row" alone would not have
    been enough.

  ⚠⚠ **A correction to my own earlier reading, recorded so it is not repeated:**
  I said `mutLoanRight`'s LEFT endpoint is a `.mutLoan`.  It is not.
  `Subtype.mutLoanRight` is `v₀ = τ` (unconstrained), `v₁ = .mutLoan α τ'`
  (`BC/Subtyping.lean:342-348`) — an introduction-shaped rule.  The `.mutLoan`
  left endpoint I had in mind is `Gen.asMutLoanRightFirst?`'s payload, which is
  the **contravariant** view, where the `SubtypeVT` wrapper swaps the endpoints.
  ⛔ The pair is composable anyway — precisely *because* the left endpoint is
  unconstrained — so the conclusion stands, but for a different reason than I
  first gave.

  ⚠ **Scope**: this is the covariant pair `[mutLoanSame, mutLoanRight]`.  It is
  **not** the reachability owner's `[mutLoan, mutLoanRight]` at contravariant.
  ⛔ Those two converge on the same *rule* being unread; they are **not** the
  same chain and must not be merged into one claim.

  Provenance: **[MC]** machine-checked, **[SRC]** read from source.
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.BlockAdjacency
import BorrowCheck.BC.Proofs.Transitivity.NoDeclSub

namespace BorrowCheck.BC
namespace StrandedTarget

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
variable {α β : Option Lifetime} {τ τ' τ'' : Value}

/-- The introduction: `Subtype-MutableLoan-Same`, ending at `.mutLoan α τ'`. -/
noncomputable abbrev intro (hin : SubtypeT D Δ Γ τ τ') :
    Gen D Δ Γ .covariant τ (.mutLoan α τ') :=
  Gen.base (.covariant (.mutLoanSame (v₀ := τ) (v₁ := .mutLoan α τ') rfl rfl hin))

/-- The neighbour: `Subtype-MutableLoan-Right`, whose left endpoint is free. -/
noncomputable abbrev nbr (hsub : SubtypeT D Δ (Γ.kill β) (.mutLoan α τ') τ'')
    (hfrg : ForgettableT D Δ Γ true (.mutLoan α τ')) :
    Gen D Δ Γ .covariant (.mutLoan α τ') (.mutLoan β τ'') :=
  Gen.base (.covariant (.mutLoanRight (v₀ := .mutLoan α τ')
    (v₁ := .mutLoan β τ'') rfl rfl hsub hfrg))

/-- **The rewrite half declines.** **[MC]** -/
theorem pairStep_eq_none (hin : SubtypeT D Δ Γ τ τ')
    (hsub : SubtypeT D Δ (Γ.kill β) (.mutLoan α τ') τ'')
    (hfrg : ForgettableT D Δ Γ true (.mutLoan α τ')) :
    (intro hin).pairStep? (nbr hsub hfrg) = none := rfl

/-- **The contraction half declines.**  ⚠ Not `rfl`: `Gen.pairContract?` opens
    with a classical `dite` (`Step/Loans.lean:3012`), so the guard must be
    split. **[MC]** -/
theorem pairContract_eq_none (hin : SubtypeT D Δ Γ τ τ')
    (hsub : SubtypeT D Δ (Γ.kill β) (.mutLoan α τ') τ'')
    (hfrg : ForgettableT D Δ Γ true (.mutLoan α τ')) :
    (intro hin).pairContract? (nbr hsub hfrg) = none := by
  unfold Gen.pairContract?
  split <;> rfl

/-- ⚠⚠⚠ **STEP 2'S INTRO-SIDE TARGET.**  `Gen.PairMoves`, unfolded, is FALSE on
    `[mutLoanSame, mutLoanRight]` at covariant — so an introduction here is
    genuinely stranded and `NoStrandedIntro` fails. **[MC]** -/
theorem not_pairMoves (hin : SubtypeT D Δ Γ τ τ')
    (hsub : SubtypeT D Δ (Γ.kill β) (.mutLoan α τ') τ'')
    (hfrg : ForgettableT D Δ Γ true (.mutLoan α τ')) :
    ¬ (((intro hin).pairStep? (nbr hsub hfrg)).isSome = true ∨
        ((intro hin).pairContract? (nbr hsub hfrg)).isSome = true) := by
  rintro (h | h)
  · rw [pairStep_eq_none hin hsub hfrg] at h; exact absurd h (by simp)
  · rw [pairContract_eq_none hin hsub hfrg] at h; exact absurd h (by simp)

end StrandedTarget
end BorrowCheck.BC

/-! ## Axiom audit — every declaration in this module -/

section AxiomAudit
open BorrowCheck.BC.StrandedTarget
#print axioms pairStep_eq_none
#print axioms pairContract_eq_none
#print axioms not_pairMoves
end AxiomAudit
