/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/assign-while-to-immutable.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.AssignWhileToImmutable.Proofs

namespace BorrowCheck.Tests.Nll.AssignWhileToImmutable

theorem wellFormed (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed :=
  wellFormed' ext h

theorem borrowChecks (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks :=
  borrowChecks' ext h_wf h

/--
info: 'BorrowCheck.Tests.Nll.AssignWhileToImmutable.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.AssignWhileToImmutable.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.AssignWhileToImmutable
