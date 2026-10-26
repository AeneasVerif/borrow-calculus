/-
  The crate of `Crate.lean` is well formed and borrow-checks.
-/
import BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex18_CopySharedLoan.Proofs

namespace BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex18_CopySharedLoan

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex18_CopySharedLoan.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex18_CopySharedLoan.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex18_CopySharedLoan
