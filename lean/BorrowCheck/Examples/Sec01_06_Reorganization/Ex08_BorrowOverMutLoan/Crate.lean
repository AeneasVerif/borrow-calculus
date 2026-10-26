/-
  Empty lifetime (`doc/BC/00-examples.typ`, § Empty lifetime, borrowing a
  value that contains loans): `x` is shared-borrowed while its first field is
  mutably borrowed; ending `'a` makes the update through `p1` visible through
  `p2`.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_06_Reorganization.Ex08_BorrowOverMutLoan begin
  fn main() {
    let x: (u32, u32);
    let p1: &'a mut u32;
    let p2: &'a (u32, u32);
    let b: bool;

    x = (0u32, 1u32);
    p1 = &mut x.0;
    p2 = &x;
    *p1 = 2u32;
    b = copy x.0 == 2u32;
    assert_abort!(b);
    b = copy (*p2).0 == 2u32;
    assert_abort!(b);
    @out = ();
    return;
  }
end
