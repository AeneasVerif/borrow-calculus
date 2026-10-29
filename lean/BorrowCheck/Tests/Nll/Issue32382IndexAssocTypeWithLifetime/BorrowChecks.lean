/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/issue-32382-index-assoc-type-with-lifetime.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.Issue32382IndexAssocTypeWithLifetime.Proofs

namespace BorrowCheck.Tests.Nll.Issue32382IndexAssocTypeWithLifetime

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Tests.Nll.Issue32382IndexAssocTypeWithLifetime.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.Issue32382IndexAssocTypeWithLifetime.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.Issue32382IndexAssocTypeWithLifetime
