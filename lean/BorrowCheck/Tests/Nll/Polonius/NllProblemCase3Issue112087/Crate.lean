/-
  Extracted by `bc-extract` from `nll-problem-case-3-issue-112087.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/polonius/nll-problem-case-3-issue-112087.rs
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
//@ [nll] known-bug: #112087
//@ [nll] compile-flags: -Z polonius=off
//@ [polonius] check-pass
//@ [polonius] compile-flags: -Z polonius=next
//@ [legacy] check-pass
//@ [legacy] compile-flags: -Z polonius=legacy

fn issue_112087<'a>(opt: &'a mut Option<i32>, b: bool) -> Result<&'a mut Option<i32>, &'a mut i32> {
    if let Some(v) = opt {
        if b {
            return Err(v);
        }
    }

    *opt = None;
    return Ok(opt);
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.Polonius.NllProblemCase3Issue112087 begin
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

  enum Result_<+T: Forget + Call, +E: Forget + Call> has Move if T: Move and E: Move {
    Ok(T),
    Err(E),
  }

  fn issue_112087<'static, 'a>(opt: &'a mut Option<i32>, b: bool) -> Result<Result_<&'a mut Option<i32>, &'a mut i32>> where 'a <= 'static {
    let _0: Result_<&'_8 mut Option<i32>, &'_9 mut i32>;
    let v: &'_13 mut i32;
    let _4: bool;
    let _5: &'_14 mut i32;
    let _6: Option<i32>;
    let _7: &'_15 mut Option<i32>;
    let _c0: bool;
    let _x1: &'_x1 mut bool;
    let _u2: ();
    let _x3: &'_x3 mut &'_13 mut i32;
    let _x4: &'_x4 mut &'_14 mut i32;
    let _x5: &'_x5 mut bool;
    let _x6: &'_x6 mut &'_13 mut i32;
    let _x7: &'_x7 mut bool;
    let _x8: &'_x8 mut &'a mut Option<i32>;
    let _x9: &'_x9 mut Option<i32>;
    let _x10: &'_x10 mut &'_15 mut Option<i32>;
    let _x11: &'_x11 mut bool;
    let _x12: &'_x12 mut &'a mut Option<i32>;

    match *opt {
      Option::None => {
      },
      Option::Some => {
        v = &mut (*opt as Option::Some).0;
        _4 = copy b;
        _c0 = move _4;
        if _c0 {
          _5 = &two_phase *v;
          _0 = Result_::<&'_16 mut Option<i32>, &'_17 mut i32>::Err(move _5);
          _x4 = &mut _5;
          _u2 = storage_dead::<'static, '_x4, &'_14 mut i32>(move _x4);
          _x5 = &mut _4;
          _u2 = storage_dead::<'static, '_x5, bool>(move _x5);
          _x6 = &mut v;
          _u2 = storage_dead::<'static, '_x6, &'_13 mut i32>(move _x6);
          _x7 = &mut b;
          _u2 = storage_dead::<'static, '_x7, bool>(move _x7);
          _x8 = &mut opt;
          _u2 = storage_dead::<'static, '_x8, &'a mut Option<i32>>(move _x8);
          @out = Result::<Result_<&'a mut Option<i32>, &'a mut i32>>::Ok(move _0);
          return;
        } else {
          _x1 = &mut _4;
          _u2 = storage_dead::<'static, '_x1, bool>(move _x1);
          _x3 = &mut v;
          _u2 = storage_dead::<'static, '_x3, &'_13 mut i32>(move _x3);
        }
      },
    }
    _6 = Option::<i32>::None;
    *opt = move _6;
    _x9 = &mut _6;
    _u2 = storage_dead::<'static, '_x9, Option<i32>>(move _x9);
    _7 = &two_phase *opt;
    _0 = Result_::<&'_22 mut Option<i32>, &'_23 mut i32>::Ok(move _7);
    _x10 = &mut _7;
    _u2 = storage_dead::<'static, '_x10, &'_15 mut Option<i32>>(move _x10);
    _x11 = &mut b;
    _u2 = storage_dead::<'static, '_x11, bool>(move _x11);
    _x12 = &mut opt;
    _u2 = storage_dead::<'static, '_x12, &'a mut Option<i32>>(move _x12);
    @out = Result::<Result_<&'a mut Option<i32>, &'a mut i32>>::Ok(move _0);
    return;
  }
end
