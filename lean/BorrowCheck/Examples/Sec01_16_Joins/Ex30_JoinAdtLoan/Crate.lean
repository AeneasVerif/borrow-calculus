/-
  Joins (`doc/BC/00-examples.typ`, § Joins (ADTs with loans)): `x` is `None` in
  one branch and `Some(0)`, whose field is mutably borrowed by `p`, in the other.
  The two branches are joined into `x ↦ mut_loan 'a Option<u32>` (the join
  `join None Some(mut_loan 'a u32) = mut_loan 'a Option<u32>` of the document,
  by Subtype-MutableLoan-RightForget) and `p ↦ Option<&'a mut u32>`, from which the
  rest of the function is evaluated once.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_16_Joins.Ex30_JoinAdtLoan begin
  enum Option<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn main(b: bool) -> Option<u32> {
    let x: Option<u32>;
    let r: &'a mut u32;
    let p: Option<&'a mut u32>;

    if b {
      x = Option::<u32>::None;
      p = Option::<&'a mut u32>::None;
    } else {
      x = Option::<u32>::Some(0u32);
      r = &mut (x as Option::Some).0;
      p = Option::<&'a mut u32>::Some(move r);
    }
    match p {
      Option::None => {
      }
      Option::Some => {
        *(p as Option::Some).0 = 1u32;
      }
    }
    @out = move x;
    return;
  }
end
