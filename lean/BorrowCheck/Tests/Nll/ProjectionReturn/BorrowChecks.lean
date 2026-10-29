/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/projection-return.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.ProjectionReturn.Proofs

namespace BorrowCheck.Tests.Nll.ProjectionReturn

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Tests.Nll.ProjectionReturn.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.ProjectionReturn.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.ProjectionReturn
