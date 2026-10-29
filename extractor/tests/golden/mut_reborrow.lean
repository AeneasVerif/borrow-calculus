/-
  Extracted by `bc-extract` from `mut_reborrow.rs` (Charon 0.1.299).
  rustc arguments: --edition=2015

  Rust source:

```rust
pub fn main() {
    let mut x = 0u32;
    let p = &mut x;
    *p = 1;
    let _y = x;
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate Golden.MutReborrow begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn main<'static>() -> Result<()> {
    let _0: ();
    let x: u32;
    let p: &'_1 mut u32;
    let _y_3: u32;
    let _x0: &'_x0 mut u32;
    let _u1: ();
    let _x2: &'_x2 mut &'_1 mut u32;
    let _x3: &'_x3 mut u32;

    _0 = ();
    x = 0u32;
    p = &mut x;
    *p = 1u32;
    _y_3 = copy x;
    _0 = ();
    _x0 = &mut _y_3;
    _u1 = storage_dead::<'static, '_x0, u32>(move _x0);
    _x2 = &mut p;
    _u1 = storage_dead::<'static, '_x2, &'_1 mut u32>(move _x2);
    _x3 = &mut x;
    _u1 = storage_dead::<'static, '_x3, u32>(move _x3);
    @out = Result::<()>::Ok(move _0);
    return;
  }
end
