/-
  Moves, copies and shared borrows (`doc/BC/00-examples.typ`, § Moves, copies
  and shared borrows, moving a reborrowed value): `p0`, whose content is
  reborrowed by `p1`, can be moved.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex17_MoveReborrowed begin
  fn main() {
    let x: u32;
    let p0: &'a mut u32;
    let p1: &'a mut u32;
    let p2: &'a mut u32;

    x = 0u32;
    p0 = &mut x;
    p1 = &mut *p0;
    p2 = move p0;
    *p1 = 1u32;
    @out = ();
    return;
  }
end
