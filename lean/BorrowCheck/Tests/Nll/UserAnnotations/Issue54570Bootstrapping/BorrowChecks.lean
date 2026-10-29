/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/user-annotations/issue-54570-bootstrapping.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.UserAnnotations.Issue54570Bootstrapping.Proofs

namespace BorrowCheck.Tests.Nll.UserAnnotations.Issue54570Bootstrapping

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Tests.Nll.UserAnnotations.Issue54570Bootstrapping.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.UserAnnotations.Issue54570Bootstrapping.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.UserAnnotations.Issue54570Bootstrapping
