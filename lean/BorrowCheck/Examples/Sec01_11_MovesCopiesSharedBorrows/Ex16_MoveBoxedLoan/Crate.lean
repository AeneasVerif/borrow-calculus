/-
  Moves, copies and shared borrows (`doc/BC/00-examples.typ`, § Moves, copies
  and shared borrows, moving a loan): a box containing a loan can be
  moved.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex16_MoveBoxedLoan begin
  fn main() -> u32 {
    let x: Box<u32>;
    let p: &'a mut u32;
    let y: Box<u32>;

    x = Box::new(0u32);
    p = &mut *x;
    y = move x;
    *p = 1u32;
    @out = move *y;
    return;
  }
end
