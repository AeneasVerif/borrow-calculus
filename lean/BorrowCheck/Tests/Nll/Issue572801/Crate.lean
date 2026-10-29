/-
  Extracted by `bc-extract` from `issue-57280-1.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/issue-57280-1.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ check-pass

trait Foo<'a> {
    const C: &'a u32;
}

impl<'a, T> Foo<'a> for T {
    const C: &'a u32 = &22;
}

fn foo() {
    let a = 22;
    match &a {
        <() as Foo<'static>>::C => { }
        &_ => { }
    }
}

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.Issue572801 begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn foo<'static>() -> Result<()> {
    let _0: ();
    let a: u32;
    let _2: &'_1 u32;
    let _c0: u32;
    let _x1: &'_x1 mut u32;
    let _u2: ();
    let _x3: &'_x3 mut &'_1 u32;
    let _x4: &'_x4 mut u32;
    let _x5: &'_x5 mut &'_1 u32;

    _0 = ();
    a = 22u32;
    _2 = &a;
    _c0 = copy *_2;
    switch _c0 {
      22u32 => {
      },
      _ => {
        _0 = ();
        _x1 = &mut a;
        _u2 = storage_dead::<'static, '_x1, u32>(move _x1);
        _x3 = &mut _2;
        _u2 = storage_dead::<'static, '_x3, &'_1 u32>(move _x3);
        @out = Result::<()>::Ok(move _0);
        return;
      },
    }
    _0 = ();
    _x4 = &mut a;
    _u2 = storage_dead::<'static, '_x4, u32>(move _x4);
    _x5 = &mut _2;
    _u2 = storage_dead::<'static, '_x5, &'_1 u32>(move _x5);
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

  -- Not extracted nor checked (initializers of globals): issue_57280_1::{impl}::C, issue_57280_1::{impl}::C::{PromotedConst}
end
