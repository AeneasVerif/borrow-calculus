/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/borrowck/borrowck-static-item-in-fn.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Borrowck.BorrowckStaticItemInFn.Proofs

namespace BorrowCheck.Tests.Borrowck.BorrowckStaticItemInFn

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Tests.Borrowck.BorrowckStaticItemInFn.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Borrowck.BorrowckStaticItemInFn.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Borrowck.BorrowckStaticItemInFn
