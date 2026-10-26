/-
  Polymorphism (`doc/BC/00-examples.typ`, § Polymorphism, retag): `b` is
  mutably borrowed and given to `f` while its content is shared-borrowed by
  `pb`, which is read after the call. Accepted by BC (the content of `b` is
  shared-loaned, and `f` only reads it), but not compatible with stacked/tree
  borrows.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_15_Polymorphism.Ex22_Retag begin
  fn f<'a, 'b>(x: &'a mut (shared_loan 'b u32)) {
    let px: &'c u32;

    px = &*x;
    @out = ();
    return;
  }

  fn main() {
    let b: Box<u32>;
    let pb: &'a u32;
    let q: &'c mut (shared_loan 'a u32);
    let c: bool;

    b = Box::new(42u32);
    pb = &*b;
    q = &mut *b;
    @out = f::<'c, 'a>(move q);
    c = copy *pb == 42u32;
    assert_abort!(c);
    return;
  }
end
