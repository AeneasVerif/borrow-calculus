/-
  Extracted by `bc-extract` from `two-phase-control-flow-split-before-activation.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/two-phase-control-flow-split-before-activation.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass

fn main() {
    let mut a = 0;
    let mut b = 0;
    let p = if maybe() {
        &mut a
    } else {
        &mut b
    };
    use_(p);
}

fn maybe() -> bool { false }
fn use_<T>(_: T) { }
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.TwoPhaseControlFlowSplitBeforeActivation begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn main<'static>() -> Result<()> {
    let _0: ();
    let a: i32;
    let b: i32;
    let p: &'_1 mut i32;
    let _4: bool;
    let _5: &'_2 mut i32;
    let _6: ();
    let _7: &'_3 mut i32;
    let _r0: Result<bool>;
    let _c1: bool;
    let _x2: &'_x2 mut &'_2 mut i32;
    let _u3: ();
    let _x4: &'_x4 mut bool;
    let _r5: Result<()>;
    let _x6: &'_x6 mut &'_3 mut i32;
    let _x7: &'_x7 mut ();
    let _x8: &'_x8 mut &'_1 mut i32;
    let _x9: &'_x9 mut i32;
    let _x10: &'_x10 mut i32;

    _0 = ();
    a = 0i32;
    b = 0i32;
    _r0 = maybe::<'static>();
    match _r0 {
      Result::Ok => {
        _4 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _c1 = move _4;
    if _c1 {
      p = &mut a;
    } else {
      _5 = &mut b;
      p = &mut *_5;
      _x2 = &mut _5;
      _u3 = storage_dead::<'static, '_x2, &'_2 mut i32>(move _x2);
    }
    _x4 = &mut _4;
    _u3 = storage_dead::<'static, '_x4, bool>(move _x4);
    _7 = move p;
    _r5 = use_::<'static, &'_5 mut i32>(move _7);
    match _r5 {
      Result::Ok => {
        _6 = move (_r5 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x6 = &mut _7;
    _u3 = storage_dead::<'static, '_x6, &'_3 mut i32>(move _x6);
    _x7 = &mut _6;
    _u3 = storage_dead::<'static, '_x7, ()>(move _x7);
    _0 = ();
    _x8 = &mut p;
    _u3 = storage_dead::<'static, '_x8, &'_1 mut i32>(move _x8);
    _x9 = &mut b;
    _u3 = storage_dead::<'static, '_x9, i32>(move _x9);
    _x10 = &mut a;
    _u3 = storage_dead::<'static, '_x10, i32>(move _x10);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn maybe<'static>() -> Result<bool> {
    let _0: bool;

    _0 = false;
    @out = Result::<bool>::Ok(move _0);
    return;
  }

  fn use_<'static, T: Move + Forget>(_1: T) -> Result<()> {
    let _0: ();
    let _d0: &'_d0 mut T;
    let _r1: Result<()>;
    let _x2: &'_x2 mut T;
    let _u3: ();
    let _x4: &'_x4 mut T;

    _0 = ();
    _0 = ();
    _d0 = &mut _1;
    _r1 = drop_glue::<'static, '_d0, T>(move _d0);
    match _r1 {
      Result::Ok => {
      },
      Result::Panic => {
        _x2 = &mut _1;
        _u3 = storage_dead::<'static, '_x2, T>(move _x2);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x4 = &mut _1;
    _u3 = storage_dead::<'static, '_x4, T>(move _x4);
    @out = Result::<()>::Ok(move _0);
    return;
  }
end
