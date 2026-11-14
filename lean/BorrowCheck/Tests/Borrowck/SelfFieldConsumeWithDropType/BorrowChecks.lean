/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/borrowck/self-field-consume-with-drop-type.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Borrowck.SelfFieldConsumeWithDropType.Proofs

namespace BorrowCheck.Tests.Borrowck.SelfFieldConsumeWithDropType

theorem wellFormed (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed :=
  wellFormed' ext h

theorem borrowChecks (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks :=
  borrowChecks' ext h_wf h

/--
info: 'BorrowCheck.Tests.Borrowck.SelfFieldConsumeWithDropType.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Borrowck.SelfFieldConsumeWithDropType.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Borrowck.SelfFieldConsumeWithDropType
