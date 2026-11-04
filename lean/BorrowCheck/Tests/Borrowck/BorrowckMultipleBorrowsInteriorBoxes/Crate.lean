/-
  Extracted by `bc-extract` from `borrowck-multiple-borrows-interior-boxes.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/borrowck-multiple-borrows-interior-boxes.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass
#![allow(dead_code)]
#![allow(unused_variables)]
// Test case from #39963.

#[derive(Clone)]
struct Foo(Option<Box<Foo>>, Option<Box<Foo>>);

fn test(f: &mut Foo) {
  match *f {
    Foo(Some(ref mut left), Some(ref mut right)) => match **left {
      Foo(Some(ref mut left), Some(ref mut right)) => panic!(),
      _ => panic!(),
    },
    _ => panic!(),
  }
}

fn main() {
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.BorrowckMultipleBorrowsInteriorBoxes begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  struct Foo(Option<Box<Foo>>, Option<Box<Foo>>) has Move;

  enum Option<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn test<'static, '_s0>(f: &'_s0 mut Foo) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let left_2: &'_3 mut Box<Foo>;
    let right_3: &'_4 mut Box<Foo>;
    let left_4: &'_5 mut Box<Foo>;
    let right_5: &'_6 mut Box<Foo>;

    _0 = ();
    match (*f as Foo).0 {
      Option::None => {
      },
      Option::Some => {
        match (*f as Foo).1 {
          Option::None => {
          },
          Option::Some => {
            left_2 = &mut ((*f as Foo).0 as Option::Some).0;
            right_3 = &mut ((*f as Foo).1 as Option::Some).0;
            match (*(*left_2) as Foo).0 {
              Option::None => {
              },
              Option::Some => {
                match (*(*left_2) as Foo).1 {
                  Option::None => {
                  },
                  Option::Some => {
                    left_4 = &mut ((*(*left_2) as Foo).0 as Option::Some).0;
                    right_5 = &mut ((*(*left_2) as Foo).1 as Option::Some).0;
                    @out = Result::<()>::Panic;
                    return;
                  },
                }
              },
            }
            @out = Result::<()>::Panic;
            return;
          },
        }
      },
    }
    @out = Result::<()>::Panic;
    return;
  }

  fn main<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  -- Not extracted (unused): borrowck_multiple_borrows_interior_boxes::{impl}::clone
end
