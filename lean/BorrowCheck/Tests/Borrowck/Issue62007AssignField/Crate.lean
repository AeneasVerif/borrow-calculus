/-
  Extracted by `bc-extract` from `issue-62007-assign-field.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/issue-62007-assign-field.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass

// Issue #62007: assigning over a field projection (`list.0 = n;` in
// this case) should be able to kill all borrows of `list.0`, so that
// `list.0` can be borrowed on the next iteration through the loop.

#![allow(dead_code)]

struct List<T> {
    value: T,
    next: Option<Box<List<T>>>,
}

fn to_refs<T>(mut list: (&mut List<T>,)) -> Vec<&mut T> {
    let mut result = vec![];
    loop {
        result.push(&mut (list.0).value);
        if let Some(n) = (list.0).next.as_mut() {
            list.0 = n;
        } else {
            return result;
        }
    }
}

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.Issue62007AssignField begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  struct List<+T: Forget + Call> has Move if T: Move { value: T, next: Option<Box<List<T>>> }

  enum Option<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  struct Global has Move;

  external type Vec<+T: Forget + Call> has Move if T: Move;

  fn to_refs<'static, '_s0, T: Move + Forget>(list: (&'_s0 mut List<T>,)) -> Result<Vec<&'_s0 mut T>> where '_s0 <= 'static {
    let _0: Vec<&'_4 mut T>;
    let result: Vec<&'_9 mut T>;
    let _3: ();
    let _4: &'_14 mut Vec<&'_15 mut T>;
    let _5: &'_17 mut T;
    let _6: Option<&'_22 mut Box<List<T>>>;
    let _7: &'_25 mut Option<Box<List<T>>>;
    let n: &'_26 mut Box<List<T>>;
    let _9: &'_27 mut List<T>;
    let _r0: Result<Vec<&'_9 mut T>>;
    let _r1: Result<()>;
    let _d2: &'_d2 mut Vec<&'_9 mut T>;
    let _r3: Result<()>;
    let _r4: Result<Option<&'_22 mut Box<List<T>>>>;
    let _d5: &'_d5 mut Vec<&'_9 mut T>;
    let _r6: Result<()>;

    _r0 = new::<'static, &'_31 mut T>();
    match _r0 {
      Result::Ok => {
        result = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<Vec<&'_s0 mut T>>::Panic;
        return;
      },
    }
    loop {
      _4 = &two_phase result;
      _5 = &mut (*list.0 as List).0;
      _r1 = push::<'static, '_40, &'_36 mut T, Global>(move _4, move _5);
      match _r1 {
        Result::Ok => {
          _3 = move (_r1 as Result::Ok).0;
        },
        Result::Panic => {
          _d2 = &mut result;
          _r3 = drop_glue::<'static, '_d2, Vec<&'_9 mut T>>(move _d2);
          match _r3 {
            Result::Ok => {
            },
            Result::Panic => {
              abort;
            },
          }
          @out = Result::<Vec<&'_s0 mut T>>::Panic;
          return;
        },
      }
      _7 = &two_phase (*list.0 as List).1;
      _r4 = as_mut::<'static, '_53, Box<List<T>>>(move _7);
      match _r4 {
        Result::Ok => {
          _6 = move (_r4 as Result::Ok).0;
        },
        Result::Panic => {
          _d5 = &mut result;
          _r6 = drop_glue::<'static, '_d5, Vec<&'_9 mut T>>(move _d5);
          match _r6 {
            Result::Ok => {
            },
            Result::Panic => {
              abort;
            },
          }
          @out = Result::<Vec<&'_s0 mut T>>::Panic;
          return;
        },
      }
      match _6 {
        Option::None => {
          break;
        },
        Option::Some => {
        },
      }
      n = move (_6 as Option::Some).0;
      _9 = &mut *(*n);
      list.0 = move _9;
      continue;
    }
    _0 = move result;
    @out = Result::<Vec<&'_s0 mut T>>::Ok(move _0);
    return;
  }

  fn main<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  external fn new<'static, T: Move + Forget>() -> Result<Vec<T>>;

  external fn push<'static, '_s0, T: Move + Forget, A: Move + Forget>(x0: &'_s0 mut Vec<T>, x1: T) -> Result<()> where '_s0 <= 'static;

  external fn as_mut<'static, '_s0, T: Move + Forget>(x0: &'_s0 mut Option<T>) -> Result<Option<&'_s0 mut T>> where '_s0 <= 'static;
end
