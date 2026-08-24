import BorrowCheck.BC.Proofs.Transitivity.Scratch.LoanBlockRead
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.LoanBlockReadAudit —
  ⭐ `laneLoan`.  The **consolidated axiom audit** for `Scratch/LoanBlockRead`.

  ⛔ **UNREGISTERED.**  Kept separate so `LoanBlockRead` can be frozen and
  registered without dragging `DeclineSpec` into its import closure;
  `#print axioms` reaches across an import, so the audit stays live either way.

  ## ⛔⛔ AN INSTRUMENT DEFECT FOUND HERE, AND IT IS IN THE SHARED SCRIPT

  `Scratch/check_axioms.py` captures the declaration name with the negated class
  `[^\s']+`.  That class **stops at a prime**, so a record for `foo'` is captured
  under the name `foo` and then **deduplicated into `foo`'s own record**.  A
  primed declaration is therefore invisible to the audit, and if it carried
  `sorryAx` while its unprimed sibling did not, the checker would report **clean**.

  ⭐ Measured, not asserted: this module's block declares **44** lines; the
  shipped checker reported **35 emitted**; the fix (`check_axioms_primefix.py`,
  anchoring on the terminator `' depends` rather than a negated class) reports
  **44**.  The eight lost records are exactly this module's eight `…_isSome'`
  lemmas.

  ## The two controls, both mandatory

  * ⭐ a **WRAPPING** control — `DeclineSpec.declineInhabitedWeak_of_declineInhabited`,
    whose axiom list spans lines with the continuation carrying no name.  (⚠ NOT
    `…ofFuel`: that one is short and does not wrap, so it does not exercise the
    defect it was chosen to catch.)
  * ⭐ a **PRIMED** control — the eight `…_isSome'` lemmas, which exercise the
    defect above.

  ⭐ General rule L-f: *a probe that does not print its positive control's hit
  count did not run.*  Both controls are in the same block as the payload, so a
  truncated, cached or never-run audit is unreadable as a pass.
-/



section Audit
#print axioms BorrowCheck.BC.LoanBlockRead.startReadCert2
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmMutCon?
#print axioms BorrowCheck.BC.LoanBlockRead.SubtypeVT.mutLoanDeadBinderL?
#print axioms BorrowCheck.BC.LoanBlockRead.SubtypeVT.mutLoanDeadBinderR?
#print axioms BorrowCheck.BC.LoanBlockRead.Gen.mutLoanDeadBinderL?
#print axioms BorrowCheck.BC.LoanBlockRead.Gen.mutLoanDeadBinderR?
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmMutCov?
#print axioms BorrowCheck.BC.LoanBlockRead.endReadCert2G
#print axioms BorrowCheck.BC.LoanBlockRead.endReadArmMutCon?
#print axioms BorrowCheck.BC.LoanBlockRead.SubtypeVT.shrLoanDeadBinderL?
#print axioms BorrowCheck.BC.LoanBlockRead.SubtypeVT.shrLoanDeadBinderR?
#print axioms BorrowCheck.BC.LoanBlockRead.Gen.shrLoanDeadBinderL?
#print axioms BorrowCheck.BC.LoanBlockRead.Gen.shrLoanDeadBinderR?
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmShrCon?
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmShrCov?
#print axioms BorrowCheck.BC.LoanBlockRead.endReadArmShrCon?
#print axioms BorrowCheck.BC.LoanBlockRead.endReadArmMutInv?
#print axioms BorrowCheck.BC.LoanBlockRead.endReadArmShrInv?
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmMutInv?
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmShrInv?
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmMutCon?_isSome
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmShrCon?_isSome
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmMutCov?_isSome
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmShrCov?_isSome
#print axioms BorrowCheck.BC.LoanBlockRead.endReadArmMutCon?_isSome
#print axioms BorrowCheck.BC.LoanBlockRead.endReadArmShrCon?_isSome
#print axioms BorrowCheck.BC.LoanBlockRead.endReadArmMutInv?_isSome
#print axioms BorrowCheck.BC.LoanBlockRead.endReadArmShrInv?_isSome
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmMutInv?_isSome
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmShrInv?_isSome
#print axioms BorrowCheck.BC.LoanBlockRead.mutLoanDeadBinderL?_isSome_of_first
#print axioms BorrowCheck.BC.LoanBlockRead.shrLoanDeadBinderL?_isSome_of_first
#print axioms BorrowCheck.BC.LoanBlockRead.mutLoanDeadBinderR?_isSome_of_last
#print axioms BorrowCheck.BC.LoanBlockRead.shrLoanDeadBinderR?_isSome_of_last
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmMutCov?_isSome'
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmShrCov?_isSome'
#print axioms BorrowCheck.BC.LoanBlockRead.endReadArmMutCon?_isSome'
#print axioms BorrowCheck.BC.LoanBlockRead.endReadArmShrCon?_isSome'
#print axioms BorrowCheck.BC.LoanBlockRead.endReadArmMutInv?_isSome'
#print axioms BorrowCheck.BC.LoanBlockRead.endReadArmShrInv?_isSome'
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmMutInv?_isSome'
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmShrInv?_isSome'
#print axioms BorrowCheck.BC.LoanBlockRead.loanBlockRead_all_eight
#print axioms BorrowCheck.BC.LoanBlockRead.diagIsInhabited
#print axioms BorrowCheck.BC.LoanBlockRead.diagIsUnread
#print axioms BorrowCheck.BC.LoanBlockRead.offDiagIsInhabited
#print axioms BorrowCheck.BC.LoanBlockRead.offDiagIsRead
#print axioms BorrowCheck.BC.LoanBlockRead.offDiagDeadnessFires
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmMutCon?_eq_none_of_blk
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmMutCov?_eq_none_of_blk
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmShrCon?_eq_none_of_blk
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmShrCov?_eq_none_of_blk
#print axioms BorrowCheck.BC.LoanBlockRead.endReadArmMutCon?_eq_none_of_blk
#print axioms BorrowCheck.BC.LoanBlockRead.endReadArmShrCon?_eq_none_of_blk
#print axioms BorrowCheck.BC.LoanBlockRead.asMutLoanBlk?_none_of_shrLoan_decl
#print axioms BorrowCheck.BC.LoanBlockRead.asMutLoanBlk?_none_of_mutBorrow_decl
#print axioms BorrowCheck.BC.LoanBlockRead.asMutLoanBlk?_none_of_box_decl
#print axioms BorrowCheck.BC.LoanBlockRead.startReadArmMutCon?_eq_none_of_notBlock
#print axioms BorrowCheck.BC.LoanBlockRead.endReadArmMutCon?_eq_none_of_notBlock
-- ⭐ CONTROLS for the checker itself (laneLoan). Both must appear in the
-- three-column report or the instrument did not run:
--   (i)  a WRAPPING control -- its axiom list spans lines and the continuation
--        line carries NO name;
--   (ii) the PRIMED controls -- the eight `…_isSome'` above, which exercise
--        defect (8): a prime in the declaration name, which the shipped
--        `check_axioms.py` silently merges into the unprimed record.
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
