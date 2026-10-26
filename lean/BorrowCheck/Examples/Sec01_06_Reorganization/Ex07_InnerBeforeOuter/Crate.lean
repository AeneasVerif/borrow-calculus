/-
  Empty lifetime (`doc/BC/00-examples.typ`, § Empty lifetime, "Do we have to
  end outer borrows before inner borrows?"): the lifetime `'a` of the inner
  borrow `p = &mut x` is ended while the outer borrow `pp = &mut p` (lifetime
  `'b`) is still alive; `*pp` is then refilled with a new borrow of `x`, and
  `pp` is fully defined again.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_06_Reorganization.Ex07_InnerBeforeOuter begin
  fn consume_nested_borrow<'b, 'c>(pp: &'b mut &'c mut u32) {
    @out = ();
    return;
  }

  fn main() {
    let x: u32;
    let p: &'a mut u32;
    let pp: &'a mut &'a mut u32;
    let b: bool;

    x = 0u32;
    p = &mut x;
    pp = &mut p;
    b = copy x == 0u32;
    assert_abort!(b);
    *pp = &mut x;
    @out = consume_nested_borrow::<'b, 'c>(move pp);
    return;
  }
end
