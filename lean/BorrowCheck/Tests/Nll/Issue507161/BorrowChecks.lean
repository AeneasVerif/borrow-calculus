/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/issue-50716-1.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.Issue507161.Proofs

namespace BorrowCheck.Tests.Nll.Issue507161

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Tests.Nll.Issue507161.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.Issue507161.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.Issue507161
