/-
  Lifetime resurrection (`doc/BC/00-examples.typ`, § End in one branch): the
  loan of `x` is ended and `x` is borrowed again (lifetime `'b`) in one branch
  only. The two branches are joined into the state before the `if`
  (`x ↦ mut_loan 'a u32`, `p ↦ &'a mut u32`): in the first branch, the dead
  lifetime `'a` is created again and `'b` is fused with it (`'b = 'a`, as in the
  document). `p` stays usable after the `if`.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex31_EndInOneBranch begin
  fn main(b: bool) {
    let x: u32;
    let p: &'a mut u32;

    x = 0u32;
    p = &mut x;
    if b {
      x = 1u32;
      p = &mut x;
    } else {
    }
    *p = 2u32;
    @out = ();
    return;
  }
end
