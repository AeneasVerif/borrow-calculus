/-
  Extracted by `bc-extract` from `reborrow-in-match-ref-mut-option.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/reborrow-in-match-ref-mut-option.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//! Regression test for https://github.com/rust-lang/rust/issues/28839
//@ run-pass

pub struct Foo;

pub fn get_foo2<'a>(foo: &'a mut Option<&'a mut Foo>) -> &'a mut Foo {
    match foo {
        // Ensure that this is not considered a move, but rather a reborrow.
        &mut Some(ref mut x) => *x,
        &mut None => panic!(),
    }
}

fn main() {
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.ReborrowInMatchRefMutOption begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct Foo has Move;

  enum Option<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn get_foo2<'static, 'a>(foo: &'a mut Option<&'a mut Foo>) -> Result<&'a mut Foo> where 'a <= 'static {
    let _0: &'_1 mut Foo;
    let _2: &'_11 mut Foo;
    let _3: &'_12 mut Foo;
    let x: &'_15 mut &'_16 mut Foo;
    let _x0: &'_x0 mut &'_15 mut &'_16 mut Foo;
    let _u1: ();
    let _x2: &'_x2 mut &'_12 mut Foo;
    let _x3: &'_x3 mut &'_11 mut Foo;
    let _x4: &'_x4 mut &'a mut Option<&'a mut Foo>;
    let _x5: &'_x5 mut &'a mut Option<&'a mut Foo>;

    match *foo {
      Option::None => {
      },
      Option::Some => {
        x = &mut (*foo as Option::Some).0;
        _3 = &mut *(*x);
        _x0 = &mut x;
        _u1 = storage_dead::<'static, '_x0, &'_15 mut &'_16 mut Foo>(move _x0);
        _2 = &mut *_3;
        _0 = &mut *_2;
        _x2 = &mut _3;
        _u1 = storage_dead::<'static, '_x2, &'_12 mut Foo>(move _x2);
        _x3 = &mut _2;
        _u1 = storage_dead::<'static, '_x3, &'_11 mut Foo>(move _x3);
        _x4 = &mut foo;
        _u1 = storage_dead::<'static, '_x4, &'a mut Option<&'a mut Foo>>(move _x4);
        @out = Result::<&'a mut Foo>::Ok(move _0);
        return;
      },
    }
    _x5 = &mut foo;
    _u1 = storage_dead::<'static, '_x5, &'a mut Option<&'a mut Foo>>(move _x5);
    @out = Result::<&'a mut Foo>::Panic;
    return;
  }

  fn main<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }
end
