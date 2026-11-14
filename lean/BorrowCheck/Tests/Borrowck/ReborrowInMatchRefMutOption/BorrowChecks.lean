/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/borrowck/reborrow-in-match-ref-mut-option.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Borrowck.ReborrowInMatchRefMutOption.Proofs

namespace BorrowCheck.Tests.Borrowck.ReborrowInMatchRefMutOption

theorem wellFormed (ext : Externals) (h : ext.WellFormed) : (decls ext).WellFormed :=
  wellFormed' ext h

theorem borrowChecks (ext : Externals) (h_wf : ext.WellFormed) (h : ext.BorrowChecks) :
    (decls ext).BorrowChecks :=
  borrowChecks' ext h_wf h

/--
info: 'BorrowCheck.Tests.Borrowck.ReborrowInMatchRefMutOption.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Borrowck.ReborrowInMatchRefMutOption.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Borrowck.ReborrowInMatchRefMutOption
