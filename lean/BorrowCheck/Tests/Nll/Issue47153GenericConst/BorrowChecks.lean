/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/issue-47153-generic-const.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.Issue47153GenericConst.Proofs

namespace BorrowCheck.Tests.Nll.Issue47153GenericConst

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Tests.Nll.Issue47153GenericConst.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.Issue47153GenericConst.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.Issue47153GenericConst
