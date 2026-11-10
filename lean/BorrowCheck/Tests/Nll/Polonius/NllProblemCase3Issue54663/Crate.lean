/-
  Extracted by `bc-extract` from `nll-problem-case-3-issue-54663.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/polonius/nll-problem-case-3-issue-54663.rs
  rustc arguments: -Z polonius=next --cfg polonius --edition=2015

  Rust source:

```rust
#![crate_type = "lib"]

// This is part of a collection of regression tests related to the NLL problem case 3 that was
// deferred from the implementation of the NLL RFC, and left to be implemented by polonius. They are
// from open issues, e.g. tagged fixed-by-polonius, to ensure that the polonius alpha analysis does
// handle them, as does the datalog implementation.

//@ ignore-compare-mode-polonius (explicit revisions)
//@ revisions: nll polonius legacy
//@ [nll] known-bug: #54663
//@ [nll] compile-flags: -Z polonius=off
//@ [polonius] check-pass
//@ [polonius] compile-flags: -Z polonius=next
//@ [legacy] check-pass
//@ [legacy] compile-flags: -Z polonius=legacy

fn foo(x: &mut u8) -> Option<&u8> {
    if let Some(y) = bar(x) {
        return Some(y);
    }
    bar(x)
}

fn bar(x: &mut u8) -> Option<&u8> {
    Some(x)
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue54663 begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  enum Option<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn foo<'static, '_s0>(x: &'_s0 mut u8) -> Result<Option<&'_s0 u8>> where '_s0 <= 'static {
    let _0: Option<&'_4 u8>;
    let _2: Option<&'_8 u8>;
    let _3: &'_10 mut u8;
    let y: &'_11 u8;
    let _5: &'_12 u8;
    let _6: &'_13 mut u8;
    let _r0: Result<Option<&'_8 u8>>;
    let _x1: &'_x1 mut &'_s0 mut u8;
    let _u2: ();
    let _x3: &'_x3 mut &'_10 mut u8;
    let _x4: &'_x4 mut Option<&'_8 u8>;
    let _r5: Result<Option<&'_4 u8>>;
    let _x6: &'_x6 mut &'_s0 mut u8;
    let _x7: &'_x7 mut &'_13 mut u8;
    let _x8: &'_x8 mut &'_s0 mut u8;
    let _x9: &'_x9 mut &'_12 u8;
    let _x10: &'_x10 mut &'_11 u8;
    let _x11: &'_x11 mut Option<&'_8 u8>;
    let _x12: &'_x12 mut &'_s0 mut u8;

    _3 = &two_phase *x;
    _r0 = bar::<'static, '_15>(move _3);
    match _r0 {
      Result::Ok => {
        _2 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        _x1 = &mut x;
        _u2 = storage_dead::<'static, '_x1, &'_s0 mut u8>(move _x1);
        @out = Result::<Option<&'_s0 u8>>::Panic;
        return;
      },
    }
    _x3 = &mut _3;
    _u2 = storage_dead::<'static, '_x3, &'_10 mut u8>(move _x3);
    match _2 {
      Option::None => {
        _x4 = &mut _2;
        _u2 = storage_dead::<'static, '_x4, Option<&'_8 u8>>(move _x4);
        _6 = &two_phase *x;
        _r5 = bar::<'static, '_23>(move _6);
        match _r5 {
          Result::Ok => {
            _0 = move (_r5 as Result::Ok).0;
          },
          Result::Panic => {
            _x6 = &mut x;
            _u2 = storage_dead::<'static, '_x6, &'_s0 mut u8>(move _x6);
            @out = Result::<Option<&'_s0 u8>>::Panic;
            return;
          },
        }
        _x7 = &mut _6;
        _u2 = storage_dead::<'static, '_x7, &'_13 mut u8>(move _x7);
        _x8 = &mut x;
        _u2 = storage_dead::<'static, '_x8, &'_s0 mut u8>(move _x8);
        @out = Result::<Option<&'_s0 u8>>::Ok(move _0);
        return;
      },
      Option::Some => {
      },
    }
    y = copy (_2 as Option::Some).0;
    _5 = &*y;
    _0 = Option::<&'_19 u8>::Some(move _5);
    _x9 = &mut _5;
    _u2 = storage_dead::<'static, '_x9, &'_12 u8>(move _x9);
    _x10 = &mut y;
    _u2 = storage_dead::<'static, '_x10, &'_11 u8>(move _x10);
    _x11 = &mut _2;
    _u2 = storage_dead::<'static, '_x11, Option<&'_8 u8>>(move _x11);
    _x12 = &mut x;
    _u2 = storage_dead::<'static, '_x12, &'_s0 mut u8>(move _x12);
    @out = Result::<Option<&'_s0 u8>>::Ok(move _0);
    return;
  }

  fn bar<'static, '_s0>(x: &'_s0 mut u8) -> Result<Option<&'_s0 u8>> where '_s0 <= 'static {
    let _0: Option<&'_4 u8>;
    let _2: &'_8 u8;
    let _x0: &'_x0 mut &'_8 u8;
    let _u1: ();
    let _x2: &'_x2 mut &'_s0 mut u8;

    _2 = &*x;
    _0 = Option::<&'_9 u8>::Some(move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, &'_8 u8>(move _x0);
    _x2 = &mut x;
    _u1 = storage_dead::<'static, '_x2, &'_s0 mut u8>(move _x2);
    @out = Result::<Option<&'_s0 u8>>::Ok(move _0);
    return;
  }
end
