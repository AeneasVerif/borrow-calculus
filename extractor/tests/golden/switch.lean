/-
  Extracted by `bc-extract` from `switch.rs` (Charon 0.1.299).
  rustc arguments: --edition=2015

  Rust source:

```rust
// an integer `switch`
pub fn classify(n: u32) -> u32 {
    match n {
        0 => 10,
        1 | 2 => 20,
        _ => 30,
    }
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate Golden.Switch begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn classify<'static>(n: u32) -> Result<u32> {
    let _0: u32;
    let _c0: u32;
    let _x1: &'_x1 mut u32;
    let _u2: ();
    let _x3: &'_x3 mut u32;
    let _x4: &'_x4 mut u32;
    let _x5: &'_x5 mut u32;

    _c0 = copy n;
    switch _c0 {
      0u32 => {
      },
      1u32 => {
        _0 = 20u32;
        _x1 = &mut n;
        _u2 = storage_dead::<'static, '_x1, u32>(move _x1);
        @out = Result::<u32>::Ok(move _0);
        return;
      },
      2u32 => {
        _0 = 20u32;
        _x3 = &mut n;
        _u2 = storage_dead::<'static, '_x3, u32>(move _x3);
        @out = Result::<u32>::Ok(move _0);
        return;
      },
      _ => {
        _0 = 30u32;
        _x4 = &mut n;
        _u2 = storage_dead::<'static, '_x4, u32>(move _x4);
        @out = Result::<u32>::Ok(move _0);
        return;
      },
    }
    _0 = 10u32;
    _x5 = &mut n;
    _u2 = storage_dead::<'static, '_x5, u32>(move _x5);
    @out = Result::<u32>::Ok(move _0);
    return;
  }
end
