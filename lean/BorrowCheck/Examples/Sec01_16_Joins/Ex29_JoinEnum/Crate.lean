/-
  Joins (`doc/BC/00-examples.typ`, § Joins (enumerations)): `e` is built with
  a different variant in each branch. The two branches are joined into the
  state of the document (`'a = 'a1 = 'a0`, `'b = 'b1 = 'b0`,
  `x ↦ mut_loan 'a u32`, `y ↦ mut_loan 'b u32`, `e ↦ E<'a1, 'b1, u32>`), from
  which the rest of the function is evaluated once. The lifetime arguments of
  the constructors are the "meta-variables" of the document (`'b0`, resp. `'a0`).
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_16_Joins.Ex29_JoinEnum begin
  enum E<+'a, +'b, =T: Forget + Call> has Move if T: Move {
    Left(&'a mut T),
    Right(&'b mut T),
  }

  fn main(b: bool) {
    let x: u32;
    let y: u32;
    let r: &'a mut u32;
    let e: E<'a1, 'b1, u32>;

    x = 0u32;
    y = 1u32;
    if b {
      r = &mut x;
      e = E::<'a, 'b0, u32>::Left(move r);
    } else {
      r = &mut y;
      e = E::<'a0, 'b, u32>::Right(move r);
    }
    match e {
      E::Left => {
        *e.0 = 2u32;
      }
      E::Right => {
        *e.0 = 3u32;
      }
    }
    @out = ();
    return;
  }
end
