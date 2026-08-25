/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RLoanView — laneThird.

  ⭐⭐⭐ **`H4RResidueBorrow` REDUCED to a REC-INDEPENDENT chain-view firing claim.**

  `H4RBorrowPeel.H4RResidueBorrow` (leg-1 gate-free case) is the loan-headed
  residue: a `blockView`, `¬GateBlockR`, `¬GapHeadStructural`, `¬GapHeadBorrow`
  state — its head is (by `elem_quintichotomy`) a loan **intro**, loan **elim**, or
  **mutLoanRight**.  `H4RRecFloor.h4RResidueBorrow_iff_recArm` restates its goal as
  `RecArmResidual` = "one of arms 9–19 fires".

  ⛔⛔ **CORRECTION to the `H4RRecFloor` / `H4RBorrowPeel` docstrings.**  They frame
  the residue as *"CLOSED-MODULO-`rec`"* / *"bottoms out on the `composeFuel`
  circularity"* because arms 9–19 "consume `s.recur`".  That is a **red herring
  for the FIRING question**: a compose arm's `.isSome` equals its VIEW's `.isSome`
  and is **`rec`-value-independent** (`GlobalCoverage.guard_isSome_of_view_*`,
  proved by `unfold`+`split` with the `rec` untouched).  So whether the residue is
  *served* is a pure **chain-view** question, NOT gated on the `composeFuel` `sorry`.

  This module makes that precise: `LoanChainViewFires` (the loan chain views'
  `isSome`) ⟹ `RecArmResidual` ⟹ `s.Covered`, all `sorry`-free and `rec`-independent.
  Hence `H4RResidueBorrow` reduces to the **completeness** claim `LoanViewComplete`
  — "on the residue domain, some loan chain view fires" — the honest OPEN residual.

  ⚠ SCOPE: `LoanChainViewFires` lists the FIVE arms with clean single-view guards
  (loan intro `same`/`right`, loan elim `deadLeft` ×2, scan `cancel`).  The
  `mutLoanRight` arms (13/14, two-view/`walk` guard) and `mutLoanRightInv` (18) are
  NOT in it — if a residue head is a `mutLoanRight`, `LoanViewComplete` as stated is
  incomplete and needs those disjuncts too (flagged in the report).
-/
import BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RRecFloor
import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleGuards

namespace BorrowCheck.BC
namespace H4RLoanView

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- ⭐ **The loan chain views with clean single-view guards fire on `s.w.1`.**  This
    is a pure property of the chain shape — no `rec`, no composition. -/
def LoanChainViewFires (s : AdmittedState D Δ) : Prop :=
  (GenChain.asMutLoanSame? s.w.1).isSome = true ∨
  (GenChain.asShrLoanRight? s.w.1).isSome = true ∨
  (GenChain.asMutLoanDeadLeft? s.w.1).isSome = true ∨
  (GenChain.asShrLoanDeadLeft? s.w.1).isSome = true ∨
  (GenChain.asLoanCancelBlk? s.w.1).isSome = true

/-- ⭐⭐ **View firing ⟹ arm firing (`RecArmResidual`), REC-INDEPENDENT.**  Each
    disjunct is discharged by the matching `guard_isSome_of_view_*` — the `rec` is
    threaded untouched, so the arm fires whenever the view does. -/
theorem recArmResidual_of_loanChainViewFires (s : AdmittedState D Δ)
    (h : LoanChainViewFires s) : H4RRecFloor.RecArmResidual s := by
  rcases h with h | h | h | h | h
  · exact Or.inl
      (GlobalCoverage.guard_isSome_of_view_mutLoanSame s.hwa s.hwb s.c s.hr s.hf s.w s.recur h)
  · exact Or.inr (Or.inl
      (GlobalCoverage.guard_isSome_of_view_shrLoanRight s.hwa s.hwb s.c s.hr s.hf s.w s.recur h))
  · exact Or.inr (Or.inr (Or.inl
      (GlobalCoverage.guard_isSome_of_view_mutLoanDeadLeft s.hwa s.hwb s.c s.hr s.hf s.w s.recur h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (GlobalCoverage.guard_isSome_of_view_shrLoanDeadLeft s.hwa s.hwb s.c s.hr s.hf s.w s.recur h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (GlobalCoverage.guard_isSome_of_view_loanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur h))))))))))

/-- ✅ **View firing ⟹ `Covered`.** -/
theorem covered_of_loanChainViewFires (s : AdmittedState D Δ)
    (h : LoanChainViewFires s) : s.Covered :=
  H4RRecFloor.covered_of_recArmResidual s (recArmResidual_of_loanChainViewFires s h)

/-- ⭐⭐ **The REC-INDEPENDENT completeness target.**  On the loan-headed residue
    domain, some clean loan chain view fires.  This is a pure chain-view claim —
    the honest remaining obligation for `H4RResidueBorrow`. -/
def LoanViewComplete : Prop :=
  ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
    Block1Empty.blockView s → ¬ s.GateBlockR →
    ¬ Block1Arm.GapHeadStructural s → ¬ H4RBorrowPeel.GapHeadBorrow s →
    LoanChainViewFires s

/-- ⭐⭐⭐ **`H4RResidueBorrow` FROM the rec-independent completeness claim, `sorry`-free.** -/
theorem h4RResidueBorrow_of_loanViewComplete (H : LoanViewComplete) :
    H4RBorrowPeel.H4RResidueBorrow :=
  fun s hv hg hstr hbor => covered_of_loanChainViewFires s (H s hv hg hstr hbor)

end H4RLoanView
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.H4RLoanView.recArmResidual_of_loanChainViewFires
#print axioms BorrowCheck.BC.H4RLoanView.covered_of_loanChainViewFires
#print axioms BorrowCheck.BC.H4RLoanView.h4RResidueBorrow_of_loanViewComplete
-- ⭐ POSITIVE CONTROL.
#print axioms BorrowCheck.BC.DeclineSpec.ComposeRec.ofFuel
end Audit
