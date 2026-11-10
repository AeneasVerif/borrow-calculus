/-
  Extracted by `bc-extract` from `implied-bound-from-impl-header.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/implied-bound-from-impl-header.rs
  rustc arguments: --cfg current --edition=2015

  Rust source:

```rust
//@ check-pass
//@ revisions: current next
//@ ignore-compare-mode-next-solver (explicit revisions)
//@[next] compile-flags: -Znext-solver

// Make sure that we can normalize `<T as Ref<'a>>::Assoc` to `&'a T` and get
// its implied bounds in impl header.

trait Ref<'a> {
    type Assoc;
}
impl<'a, T> Ref<'a> for T where T: 'a {
    type Assoc = &'a T;
}

fn outlives<'a, T: 'a>() {}

trait Trait<'a, T> {
    fn test();
}

impl<'a, T> Trait<'a, T> for <T as Ref<'a>>::Assoc {
    fn test() {
        outlives::<'a, T>();
    }
}

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.ImpliedBoundFromImplHeader begin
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

  fn main<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn test<'static, 'a, T: Move + Forget>() -> Result<()> where 'a <= 'static {
    let _0: ();
    let _1: ();
    let _r0: Result<()>;
    let _x1: &'_x1 mut ();
    let _u2: ();

    _0 = ();
    _r0 = outlives::<'static, '_0, T>();
    match _r0 {
      Result::Ok => {
        _1 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x1 = &mut _1;
    _u2 = storage_dead::<'static, '_x1, ()>(move _x1);
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }
end
