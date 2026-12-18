module

public import BorrowCheck.BL.Typing.RuleMatchOwnPathI
public import BorrowCheck.BL.Sem.MatchOwnRootLoc

@[expose] public noncomputable section

/-! L6: the look's path hypotheses of C23 at a `LoanPathP` — every `key` step follows a `ref` step. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC
open BorrowCheck.BL.ResCore (KeyAfterRef)

theorem loanPathP_keyAfterRef {Γ : LftCtx} {τ τa : Ty} {P : List Proj} {Pi : PathElems} {ss : List SStepG}
    (h : LoanPathP Γ τ P Pi τa ss) : KeyAfterRef ss := by
  induction h with
  | base => exact .nil
  | field _ _ ih => exact .cons (by simp) ih
  | cons _ _ ih => exact .cons (by simp) ih
  | box _ ih => exact .cons (by simp) ih
  | mutLoan _ _ ih => exact .cons (by simp) ih
  | shrLoan _ ih => exact .cons (by simp) ih
  | resLoan _ _ ih => exact .cons (by simp) ih
  | mutBorrow _ ih => exact ih.refKey

end BorrowCheck.BL.RulesI
