/-
  Borrow/loan lifetimes (`doc/BC/00-examples.typ`, § Borrow/loan lifetimes,
  mutable borrow): the loan in `x` has lifetime `'a` and the borrow `p` a shorter
  lifetime `'b`.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_05_BorrowLoanLifetimes.Ex04_BorrowLoanLifetimeMut begin
  fn main() {
    let x: u32;
    let p: &'a mut u32;

    x = 0u32;
    p = &mut x;
    *p = 1u32;
    @out = ();
    return;
  }
end
