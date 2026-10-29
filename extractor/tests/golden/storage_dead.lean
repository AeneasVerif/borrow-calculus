/-
  Extracted by `bc-extract` from `storage_dead.rs` (Charon 0.1.299).
  rustc arguments: --edition=2015

  Rust source:

```rust
// `StorageDead(x)` ends the storage of `x`: `_xk = &mut x; _uk =
// storage_dead::<'static, '_xk, τ>(move _xk);`, whether `x` is initialized
// or moved out. (Rejected by rustc, E0597, and by BC:
// `let r: &u32; { let x = 5u32; r = &x; } *r`.)

// a block-scoped local whose borrow ends inside the block
pub fn block_scoped(b: bool) -> u32 {
    let mut n = 0u32;
    {
        let x = 5u32;
        let r = &x;
        if b {
            n = *r;
        }
    }
    n
}

// a local moved out before the end of its scope
pub fn moved_out(b: Box<u32>) -> Box<u32> {
    let x = b;
    let y = x;
    y
}

// the deallocation of an argument reborrowed by the result
pub fn reborrow<'a>(x: &'a mut u32) -> &'a mut u32 {
    &mut *x
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate Golden.StorageDead begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn block_scoped<'static>(b: bool) -> Result<u32> {
    let _0: u32;
    let n: u32;
    let x: u32;
    let r: &'_1 u32;
    let _5: bool;
    let _6: u32;
    let _c0: bool;
    let _x1: &'_x1 mut u32;
    let _u2: ();
    let _x3: &'_x3 mut bool;
    let _x4: &'_x4 mut &'_1 u32;
    let _x5: &'_x5 mut u32;
    let _x6: &'_x6 mut u32;
    let _x7: &'_x7 mut bool;

    n = 0u32;
    x = 5u32;
    r = &x;
    _5 = copy b;
    _c0 = move _5;
    if _c0 {
      _6 = copy *r;
      n = move _6;
      _x1 = &mut _6;
      _u2 = storage_dead::<'static, '_x1, u32>(move _x1);
    } else {
    }
    _x3 = &mut _5;
    _u2 = storage_dead::<'static, '_x3, bool>(move _x3);
    _x4 = &mut r;
    _u2 = storage_dead::<'static, '_x4, &'_1 u32>(move _x4);
    _x5 = &mut x;
    _u2 = storage_dead::<'static, '_x5, u32>(move _x5);
    _0 = copy n;
    _x6 = &mut n;
    _u2 = storage_dead::<'static, '_x6, u32>(move _x6);
    _x7 = &mut b;
    _u2 = storage_dead::<'static, '_x7, bool>(move _x7);
    @out = Result::<u32>::Ok(move _0);
    return;
  }

  fn moved_out<'static>(b: Box<u32>) -> Result<Box<u32>> {
    let _0: Box<u32>;
    let x: Box<u32>;
    let y: Box<u32>;
    let _x0: &'_x0 mut Box<u32>;
    let _u1: ();
    let _x2: &'_x2 mut Box<u32>;
    let _x3: &'_x3 mut Box<u32>;

    x = move b;
    y = move x;
    _0 = move y;
    _x0 = &mut y;
    _u1 = storage_dead::<'static, '_x0, Box<u32>>(move _x0);
    _x2 = &mut x;
    _u1 = storage_dead::<'static, '_x2, Box<u32>>(move _x2);
    _x3 = &mut b;
    _u1 = storage_dead::<'static, '_x3, Box<u32>>(move _x3);
    @out = Result::<Box<u32>>::Ok(move _0);
    return;
  }

  fn reborrow<'static, 'a>(x: &'a mut u32) -> Result<&'a mut u32> where 'a <= 'static {
    let _0: &'_1 mut u32;
    let _2: &'_3 mut u32;
    let _3: &'_4 mut u32;
    let _x0: &'_x0 mut &'_4 mut u32;
    let _u1: ();
    let _x2: &'_x2 mut &'_3 mut u32;
    let _x3: &'_x3 mut &'a mut u32;

    _3 = &mut *x;
    _2 = &mut *_3;
    _0 = &mut *_2;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, &'_4 mut u32>(move _x0);
    _x2 = &mut _2;
    _u1 = storage_dead::<'static, '_x2, &'_3 mut u32>(move _x2);
    _x3 = &mut x;
    _u1 = storage_dead::<'static, '_x3, &'a mut u32>(move _x3);
    @out = Result::<&'a mut u32>::Ok(move _0);
    return;
  }
end
