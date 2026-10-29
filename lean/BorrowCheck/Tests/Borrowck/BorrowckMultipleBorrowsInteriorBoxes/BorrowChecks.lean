/-
  The crate of `Crate.lean`, extracted from the rustc test `tests/ui/borrowck/borrowck-multiple-borrows-interior-boxes.rs`, is well
  formed and borrow-checks.
-/
import BorrowCheck.Tests.Borrowck.BorrowckMultipleBorrowsInteriorBoxes.Proofs

namespace BorrowCheck.Tests.Borrowck.BorrowckMultipleBorrowsInteriorBoxes

theorem wellFormed : decls.WellFormed := wellFormed'

theorem borrowChecks : decls.BorrowChecks := borrowChecks'

/--
info: 'BorrowCheck.Tests.Borrowck.BorrowckMultipleBorrowsInteriorBoxes.wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wellFormed

/--
info: 'BorrowCheck.Tests.Borrowck.BorrowckMultipleBorrowsInteriorBoxes.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.Tests.Borrowck.BorrowckMultipleBorrowsInteriorBoxes
