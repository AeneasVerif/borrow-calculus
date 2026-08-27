import BorrowCheck.BC.Proofs.Transitivity.Scratch.TransPortCasesBoth
import BorrowCheck.BC.Proofs.Transitivity.Scratch.TransPortCasesProm
import BorrowCheck.BC.Proofs.Transitivity.Scratch.TransPortCasesThird

section Audit

#print axioms BorrowCheck.BC.TransPortInfra.Bundle
#print axioms BorrowCheck.BC.TransPortInfra.sizeOf_adt_lt_cons

#print axioms BorrowCheck.BC.TransPortCasesThird.bundle_refl
#print axioms BorrowCheck.BC.TransPortCasesThird.bundle_shrBorrow
#print axioms BorrowCheck.BC.TransPortCasesThird.bundle_mutLoan
#print axioms BorrowCheck.BC.TransPortCasesThird.bundle_shrLoan

#print axioms BorrowCheck.BC.TransPortCasesBoth.bundle_box
#print axioms BorrowCheck.BC.TransPortCasesBoth.bundle_tuple
#print axioms BorrowCheck.BC.TransPortCasesBoth.bundle_mutLoanDeadLeft
#print axioms BorrowCheck.BC.TransPortCasesBoth.bundle_shrLoanDeadLeft

#print axioms BorrowCheck.BC.TransPortCasesProm.compose_mutLoanSame_left
#print axioms BorrowCheck.BC.TransPortCasesProm.compose_mutLoanSame_right
#print axioms BorrowCheck.BC.TransPortCasesProm.compose_shrLoanRight_left
#print axioms BorrowCheck.BC.TransPortCasesProm.compose_shrLoanRight_right
#print axioms BorrowCheck.BC.TransPortCasesProm.compose_cons_left
#print axioms BorrowCheck.BC.TransPortCasesProm.compose_cons_right
#print axioms BorrowCheck.BC.TransPortCasesProm.bundle_mutLoanSame
#print axioms BorrowCheck.BC.TransPortCasesProm.bundle_shrLoanRight
#print axioms BorrowCheck.BC.TransPortCasesProm.bundle_cons

end Audit
