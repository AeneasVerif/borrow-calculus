/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/issue-55344.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.Issue55344.Proofs

namespace BorrowCheck.Tests.Nll.Issue55344

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Tests.Nll.Issue55344.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.Issue55344.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.Issue55344
