/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/borrowck/borrowck-borrow-of-mut-base-ptr-safe.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Borrowck.BorrowckBorrowOfMutBasePtrSafe.Proofs

namespace BorrowCheck.Tests.Borrowck.BorrowckBorrowOfMutBasePtrSafe

theorem wellFormed (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed :=
  wellFormed' ext h

theorem borrowChecks (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks :=
  borrowChecks' ext h_wf h

/--
info: 'BorrowCheck.Tests.Borrowck.BorrowckBorrowOfMutBasePtrSafe.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Borrowck.BorrowckBorrowOfMutBasePtrSafe.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Borrowck.BorrowckBorrowOfMutBasePtrSafe
