/-
  The crate of `Crate.lean` is well formed and borrow-checks.
-/
import BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex17_MoveReborrowed.Proofs

namespace BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex17_MoveReborrowed

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex17_MoveReborrowed.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex17_MoveReborrowed.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex17_MoveReborrowed
