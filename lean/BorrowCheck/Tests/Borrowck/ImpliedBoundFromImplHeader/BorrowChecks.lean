/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/borrowck/implied-bound-from-impl-header.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Borrowck.ImpliedBoundFromImplHeader.Proofs

namespace BorrowCheck.Tests.Borrowck.ImpliedBoundFromImplHeader

theorem wellFormed (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed :=
  wellFormed' ext h

theorem borrowChecks (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks :=
  borrowChecks' ext h_wf h

/--
info: 'BorrowCheck.Tests.Borrowck.ImpliedBoundFromImplHeader.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Borrowck.ImpliedBoundFromImplHeader.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Borrowck.ImpliedBoundFromImplHeader
