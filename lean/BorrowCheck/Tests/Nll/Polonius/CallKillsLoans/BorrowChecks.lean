/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/nll/polonius/call-kills-loans.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Nll.Polonius.CallKillsLoans.Proofs

namespace BorrowCheck.Tests.Nll.Polonius.CallKillsLoans

theorem wellFormed (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed :=
  wellFormed' ext h

theorem borrowChecks (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks :=
  borrowChecks' ext h_wf h

/--
info: 'BorrowCheck.Tests.Nll.Polonius.CallKillsLoans.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Nll.Polonius.CallKillsLoans.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Nll.Polonius.CallKillsLoans
