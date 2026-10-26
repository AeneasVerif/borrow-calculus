/-
  Moves, copies and shared borrows (`doc/BC/00-examples.typ`, § Moves, copies
  and shared borrows, self-referential types): a shared borrow whose content
  contains a shared loan can be copied.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex19_CopyBorrowWithLoan begin
  fn main() {
    let x: (u32, u32);
    let p: &'a u32;
    let pp: &'a (u32, u32);
    let pp1: &'a (u32, u32);

    x = (0u32, 1u32);
    p = &x.0;
    pp = &x;
    pp1 = copy pp;
    @out = ();
    return;
  }
end
