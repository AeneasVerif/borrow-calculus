/-
  Polymorphism (`doc/BC/00-examples.typ`, § Polymorphism, ADTs): rejected by
  rustc, accepted by BC; overwriting `x` ends the lifetime `'a` of the borrow
  stored in `w`, which is later refilled with a new borrow of `x`.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_15_Polymorphism.Ex24_WrapperResurrect begin
  struct Wrapper<+T: Forget + Call>(T) has Move if T: Move;

  fn main() {
    let x: u32;
    let r: &'a u32;
    let w: Wrapper<(&'a u32, u32)>;
    let b: bool;

    x = 0u32;
    r = &x;
    w = Wrapper::<(&'a u32, u32)>((move r, 0u32));
    x = 0u32;
    b = copy (w as Wrapper).0.1 == 0u32;
    assert_abort!(b);
    r = &x;
    (w as Wrapper).0.0 = move r;
    @out = ();
    return;
  }
end
