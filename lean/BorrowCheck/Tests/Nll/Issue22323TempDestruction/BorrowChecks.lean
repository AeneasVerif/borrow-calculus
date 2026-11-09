/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/issue-22323-temp-destruction.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.Issue22323TempDestruction.Proofs

namespace BorrowCheck.Tests.Nll.Issue22323TempDestruction

theorem wellFormed (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed :=
  wellFormed' ext h

theorem borrowChecks (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks :=
  borrowChecks' ext h_wf h

/--
info: 'BorrowCheck.Tests.Nll.Issue22323TempDestruction.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.Issue22323TempDestruction.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.Issue22323TempDestruction
