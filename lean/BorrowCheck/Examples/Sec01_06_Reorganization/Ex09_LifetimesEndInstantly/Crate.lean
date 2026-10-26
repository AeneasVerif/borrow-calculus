/-
  Empty lifetime (`doc/BC/00-examples.typ`, § Empty lifetime, lifetimes end
  instantly): rejected by rustc, accepted by BC; when forgetting `x` at the
  return, its promised lifetime `'a` is dead, hence shorter than `'b`.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_06_Reorganization.Ex09_LifetimesEndInstantly begin
  fn foo<'a, 'b>(x: &'a mut &'a u32, y: &'b u32) {
    *x = copy y;
    @out = ();
    return;
  }
end
