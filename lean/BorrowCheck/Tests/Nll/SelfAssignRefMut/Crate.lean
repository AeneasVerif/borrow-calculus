/-
  Extracted by `bc-extract` from `self-assign-ref-mut.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/self-assign-ref-mut.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
// Check that `*y` isn't borrowed after `y = y`.

//@ check-pass

fn main() {
    let mut x = 1;
    {
        let mut y = &mut x;
        y = y;
        y;
    }
    x;
    {
        let mut y = &mut x;
        y = y;
        y = y;
        y;
    }
    x;
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.SelfAssignRefMut begin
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
    let y_2: &'_1 mut i32;
    let _3: &'_2 mut i32;
    let _4: &'_3 mut i32;
    let _5: i32;
    let y_6: &'_4 mut i32;
    let _7: &'_5 mut i32;
    let _8: &'_6 mut i32;
    let _9: &'_7 mut i32;
    let _10: i32;
    let _x0: &'_x0 mut &'_2 mut i32;
    let _u1: ();
    let _x2: &'_x2 mut &'_3 mut i32;
    let _x3: &'_x3 mut &'_1 mut i32;
    let _x4: &'_x4 mut i32;
    let _x5: &'_x5 mut &'_5 mut i32;
    let _x6: &'_x6 mut &'_6 mut i32;
    let _x7: &'_x7 mut &'_7 mut i32;
    let _x8: &'_x8 mut &'_4 mut i32;
    let _x9: &'_x9 mut i32;
    let _x10: &'_x10 mut i32;

    _0 = ();
    x = 1i32;
    y_2 = &mut x;
    _3 = &mut *y_2;
    y_2 = move _3;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, &'_2 mut i32>(move _x0);
    _4 = move y_2;
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, &'_3 mut i32>(move _x2);
    _x3 = &mut y_2;
    _u1 = storage_dead::<'static, '_x3, &'_1 mut i32>(move _x3);
    _5 = copy x;
    _x4 = &mut _5;
    _u1 = storage_dead::<'static, '_x4, i32>(move _x4);
    y_6 = &mut x;
    _7 = &mut *y_6;
    y_6 = move _7;
    _x5 = &mut _7;
    _u1 = storage_dead::<'static, '_x5, &'_5 mut i32>(move _x5);
    _8 = &mut *y_6;
    y_6 = move _8;
    _x6 = &mut _8;
    _u1 = storage_dead::<'static, '_x6, &'_6 mut i32>(move _x6);
    _9 = move y_6;
    _x7 = &mut _9;
    _u1 = storage_dead::<'static, '_x7, &'_7 mut i32>(move _x7);
    _x8 = &mut y_6;
    _u1 = storage_dead::<'static, '_x8, &'_4 mut i32>(move _x8);
    _10 = copy x;
    _x9 = &mut _10;
    _u1 = storage_dead::<'static, '_x9, i32>(move _x9);
    _0 = ();
    _x10 = &mut x;
    _u1 = storage_dead::<'static, '_x10, i32>(move _x10);
    @out = Result::<()>::Ok(move _0);
    return;
  }
end
