/-
  Extracted by `bc-extract` from `borrowck-local-borrow.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/borrowck-local-borrow.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-fail
//@ error-pattern:panic 1
//@ needs-subprocess

fn main() {
    let x = 2;
    let y = &x;
    panic!("panic 1");
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.BorrowckLocalBorrow begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn main<'static>() -> Result<()> {
    let _0: ();
    let x: i32;
    let y: &'_1 i32;
    let _x0: &'_x0 mut &'_1 i32;
    let _u1: ();
    let _x2: &'_x2 mut i32;

    _0 = ();
    x = 2i32;
    y = &x;
    _x0 = &mut y;
    _u1 = storage_dead::<'static, '_x0, &'_1 i32>(move _x0);
    _x2 = &mut x;
    _u1 = storage_dead::<'static, '_x2, i32>(move _x2);
    @out = Result::<()>::Panic;
    return;
  }
end
