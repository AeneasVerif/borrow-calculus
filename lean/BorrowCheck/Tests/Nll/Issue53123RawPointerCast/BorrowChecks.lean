/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/issue-53123-raw-pointer-cast.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.Issue53123RawPointerCast.Proofs

namespace BorrowCheck.Tests.Nll.Issue53123RawPointerCast

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Tests.Nll.Issue53123RawPointerCast.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.Issue53123RawPointerCast.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.Issue53123RawPointerCast
