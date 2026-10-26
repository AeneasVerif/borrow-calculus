/-
  Borrow/loan lifetimes (`doc/BC/00-examples.typ`, § Borrow/loan lifetimes,
  shared borrows): two shared borrows of `x`, with distinct lifetimes `'b` and `'c`
  both shorter than the lifetime `'a` of the shared loan.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_05_BorrowLoanLifetimes.Ex05_TwoSharedBorrows begin
  fn main() {
    let x: u32;
    let p0: &'a u32;
    let p1: &'a u32;

    x = 0u32;
    p0 = &x;
    p1 = &x;
    @out = ();
    return;
  }
end
