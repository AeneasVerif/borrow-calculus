/-
  Move under a borrow (`doc/BC/00-examples.typ`, § Move under a borrow, drops
  and unwinding): a value is moved out of a mutable borrow, which is then
  refilled.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_14_MoveUnderBorrow.Ex21_MoveUnderBorrow begin
  fn main() {
    let x: u32;
    let p: &'a mut u32;
    let y: u32;

    x = 0u32;
    p = &mut x;
    y = move *p;
    *p = 1u32;
    @out = ();
    return;
  }
end
