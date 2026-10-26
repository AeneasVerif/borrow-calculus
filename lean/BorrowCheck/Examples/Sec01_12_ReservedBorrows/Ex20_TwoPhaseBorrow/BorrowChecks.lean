/-
  The crate of `Crate.lean` is well formed and borrow-checks.
-/
import BorrowCheck.Examples.Sec01_12_ReservedBorrows.Ex20_TwoPhaseBorrow.Proofs

namespace BorrowCheck.Examples.Sec01_12_ReservedBorrows.Ex20_TwoPhaseBorrow

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Examples.Sec01_12_ReservedBorrows.Ex20_TwoPhaseBorrow.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Examples.Sec01_12_ReservedBorrows.Ex20_TwoPhaseBorrow.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Examples.Sec01_12_ReservedBorrows.Ex20_TwoPhaseBorrow
