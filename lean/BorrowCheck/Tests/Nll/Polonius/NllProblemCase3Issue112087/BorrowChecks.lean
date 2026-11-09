/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/polonius/nll-problem-case-3-issue-112087.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue112087.Proofs

namespace BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue112087

theorem wellFormed (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed :=
  wellFormed' ext h

theorem borrowChecks (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks :=
  borrowChecks' ext h_wf h

/--
info: 'BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue112087.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue112087.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue112087
