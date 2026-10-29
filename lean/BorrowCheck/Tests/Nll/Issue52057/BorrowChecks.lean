/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/issue-52057.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.Issue52057.Proofs

namespace BorrowCheck.Tests.Nll.Issue52057

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Tests.Nll.Issue52057.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.Issue52057.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.Issue52057
