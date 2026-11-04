/-
  Extracted by `bc-extract` from `refcell-borrow-comparison-12033.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/refcell-borrow-comparison-12033.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//! Regression test for https://github.com/rust-lang/rust/issues/12033

//@ run-pass
use std::cell::RefCell;

fn main() {
    let x = RefCell::new(0);
    if *x.borrow() == 0 {} else {}
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.RefcellBorrowComparison12033 begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  external type RefCell<=T: Forget + Call> has Move if T: Move;

  external type Ref<+'b, +T: Forget + Call> has Move if T: Move;

  fn main<'static>() -> Result<()> {
    let _0: ();
    let x: RefCell<i32>;
    let _2: bool;
    let _3: i32;
    let _4: &'_1 i32;
    let _5: &'_5 Ref<'_6, i32>;
    let _6: Ref<'_7, i32>;
    let _7: &'_9 RefCell<i32>;
    let _r0: Result<RefCell<i32>>;
    let _r1: Result<Ref<'_7, i32>>;
    let _r2: Result<&'_1 i32>;
    let _d3: &'_d3 mut Ref<'_7, i32>;
    let _r4: Result<()>;
    let _c5: bool;
    let _d6: &'_d6 mut Ref<'_7, i32>;
    let _r7: Result<()>;
    let _d8: &'_d8 mut Ref<'_7, i32>;
    let _r9: Result<()>;

    _0 = ();
    _r0 = new::<'static, i32>(0i32);
    match _r0 {
      Result::Ok => {
        x = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _7 = &x;
    _r1 = borrow::<'static, '_11, i32>(move _7);
    match _r1 {
      Result::Ok => {
        _6 = move (_r1 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _5 = &_6;
    _r2 = deref::<'static, '_12, '_14, i32>(move _5);
    match _r2 {
      Result::Ok => {
        _4 = move (_r2 as Result::Ok).0;
      },
      Result::Panic => {
        _d3 = &mut _6;
        _r4 = drop_glue::<'static, '_d3, Ref<'_7, i32>>(move _d3);
        match _r4 {
          Result::Ok => {
          },
          Result::Panic => {
            abort;
          },
        }
        @out = Result::<()>::Panic;
        return;
      },
    }
    _3 = copy *_4;
    _2 = move _3 == 0i32;
    _c5 = move _2;
    if _c5 {
    } else {
      _d6 = &mut _6;
      _r7 = drop_glue::<'static, '_d6, Ref<'_7, i32>>(move _d6);
      match _r7 {
        Result::Ok => {
        },
        Result::Panic => {
          @out = Result::<()>::Panic;
          return;
        },
      }
      _0 = ();
      @out = Result::<()>::Ok(move _0);
      return;
    }
    _d8 = &mut _6;
    _r9 = drop_glue::<'static, '_d8, Ref<'_7, i32>>(move _d8);
    match _r9 {
      Result::Ok => {
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  external fn new<'static, T: Move + Forget>(x0: T) -> Result<RefCell<T>>;

  external fn borrow<'static, '_s0, T: Move + Forget>(x0: &'_s0 RefCell<T>) -> Result<Ref<'_s0, T>> where '_s0 <= 'static;

  external fn deref<'static, '_s0, '_s1, T: Move + Forget>(x0: &'_s1 Ref<'_s0, T>) -> Result<&'_s1 T> where '_s1 <= '_s0, '_s0 <= 'static, '_s1 <= 'static;
end
