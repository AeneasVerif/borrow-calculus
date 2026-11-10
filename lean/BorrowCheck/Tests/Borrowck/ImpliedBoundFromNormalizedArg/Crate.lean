/-
  Extracted by `bc-extract` from `implied-bound-from-normalized-arg.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/implied-bound-from-normalized-arg.rs
  rustc arguments: --cfg current --edition=2015

  Rust source:

```rust
//@ check-pass
//@ revisions: current next
//@ ignore-compare-mode-next-solver (explicit revisions)
//@[next] compile-flags: -Znext-solver

// Make sure that we can normalize `<T as Ref<'a>>::Assoc` to `&'a T` and get
// its implied bounds.

trait Ref<'a> {
    type Assoc;
}
impl<'a, T> Ref<'a> for T where T: 'a {
    type Assoc = &'a T;
}

fn outlives<'a, T: 'a>() {}

fn test<'a, T>(_: <T as Ref<'a>>::Assoc) {
    outlives::<'a, T>();
}

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.ImpliedBoundFromNormalizedArg begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn outlives<'static, 'a, T: Move + Forget>() -> Result<()> where 'a <= 'static {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn test<'static, 'a, T: Move + Forget>(_1: &'a T) -> Result<()> where 'a <= 'static {
    let _0: ();
    let _2: ();
    let _r0: Result<()>;
    let _x1: &'_x1 mut &'a T;
    let _u2: ();
    let _x3: &'_x3 mut ();
    let _x4: &'_x4 mut &'a T;

    _0 = ();
    _r0 = outlives::<'static, '_2, T>();
    match _r0 {
      Result::Ok => {
        _2 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        _x1 = &mut _1;
        _u2 = storage_dead::<'static, '_x1, &'a T>(move _x1);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x3 = &mut _2;
    _u2 = storage_dead::<'static, '_x3, ()>(move _x3);
    _0 = ();
    _x4 = &mut _1;
    _u2 = storage_dead::<'static, '_x4, &'a T>(move _x4);
    @out = Result::<()>::Ok(move _0);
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
