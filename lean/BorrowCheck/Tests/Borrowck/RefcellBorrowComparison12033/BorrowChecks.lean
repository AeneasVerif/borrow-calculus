/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/borrowck/refcell-borrow-comparison-12033.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Borrowck.RefcellBorrowComparison12033.Proofs

namespace BorrowCheck.Tests.Borrowck.RefcellBorrowComparison12033

theorem wellFormed (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed :=
  wellFormed' ext h

theorem borrowChecks (ext : Externals) (h : ext.BorrowChecks) : (decls ext).BorrowChecks :=
  borrowChecks' ext h

/--
info: 'BorrowCheck.Tests.Borrowck.RefcellBorrowComparison12033.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Borrowck.RefcellBorrowComparison12033.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Borrowck.RefcellBorrowComparison12033
