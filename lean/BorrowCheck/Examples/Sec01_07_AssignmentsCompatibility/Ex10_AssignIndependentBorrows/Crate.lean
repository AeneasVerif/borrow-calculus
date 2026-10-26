/-
  Assignments and compatibility (`doc/BC/00-examples.typ`, § Assignments and
  compatibility, independent borrows): overwriting `p` with a borrow of `y` only
  requires the two borrows to be compatible; no lifetime constraint is
  needed, and the borrows are ended independently: reading `x` ends `'a`, while
  `p` is still usable.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_07_AssignmentsCompatibility.Ex10_AssignIndependentBorrows begin
  fn main() {
    let x: u32;
    let y: u32;
    let p: &'a mut u32;
    let b: bool;

    x = 0u32;
    y = 1u32;
    p = &mut x;
    p = &mut y;
    b = copy x == 0u32;
    assert_abort!(b);
    *p = 2u32;
    b = copy y == 2u32;
    assert_abort!(b);
    @out = ();
    return;
  }
end
