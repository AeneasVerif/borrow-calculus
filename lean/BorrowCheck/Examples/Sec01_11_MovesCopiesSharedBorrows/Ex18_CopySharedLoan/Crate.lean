/-
  Moves, copies and shared borrows (`doc/BC/00-examples.typ`, § Moves, copies
  and shared borrows, copying a shared loan): copying `x` ignores its shared
  loan, and the borrow `p` is still usable afterwards.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_11_MovesCopiesSharedBorrows.Ex18_CopySharedLoan begin
  fn main() {
    let x: u32;
    let p: &'a u32;
    let y: u32;
    let b: bool;

    x = 0u32;
    p = &x;
    y = copy x;
    b = copy *p == copy y;
    assert_abort!(b);
    @out = ();
    return;
  }
end
