/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/borrowck/two-phase-method-receivers.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Borrowck.TwoPhaseMethodReceivers.Proofs

namespace BorrowCheck.Tests.Borrowck.TwoPhaseMethodReceivers

theorem wellFormed (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed :=
  wellFormed' ext h

theorem borrowChecks (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks :=
  borrowChecks' ext h_wf h

/--
info: 'BorrowCheck.Tests.Borrowck.TwoPhaseMethodReceivers.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Borrowck.TwoPhaseMethodReceivers.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Borrowck.TwoPhaseMethodReceivers
