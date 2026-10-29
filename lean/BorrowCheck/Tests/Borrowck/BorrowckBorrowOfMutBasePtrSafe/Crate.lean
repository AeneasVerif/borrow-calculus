/-
  Extracted by `bc-extract` from `borrowck-borrow-of-mut-base-ptr-safe.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/borrowck-borrow-of-mut-base-ptr-safe.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass
#![allow(dead_code)]
#![allow(unused_mut)]
#![allow(unused_variables)]
// Test that freezing an `&mut` pointer while referent is
// frozen is legal.
//
// Example from compiler/rustc_borrowck/borrowck/README.md


fn foo<'a>(mut t0: &'a mut isize,
           mut t1: &'a mut isize) {
    let p: &isize = &*t0; // Freezes `*t0`
    let mut t2 = &t0;
    let q: &isize = &**t2; // Freezes `*t0`, but that's ok...
    let r: &isize = &*t0; // ...after all, could do same thing directly.
}

pub fn main() {
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.BorrowckBorrowOfMutBasePtrSafe begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn foo<'static, 'a>(t0: &'a mut isize, t1: &'a mut isize) -> Result<()> where 'a <= 'static {
    let _0: ();
    let p: &'_4 isize;
    let _4: &'_5 isize;
    let t2: &'_8 &'_9 mut isize;
    let q: &'_10 isize;
    let _7: &'_11 isize;
    let r: &'_12 isize;
    let _9: &'_13 isize;
    let _x0: &'_x0 mut &'_5 isize;
    let _u1: ();
    let _x2: &'_x2 mut &'_11 isize;
    let _x3: &'_x3 mut &'_13 isize;
    let _x4: &'_x4 mut &'_12 isize;
    let _x5: &'_x5 mut &'_10 isize;
    let _x6: &'_x6 mut &'_8 &'_9 mut isize;
    let _x7: &'_x7 mut &'_4 isize;
    let _x8: &'_x8 mut &'a mut isize;
    let _x9: &'_x9 mut &'a mut isize;

    _0 = ();
    _4 = &*t0;
    p = &*_4;
    _x0 = &mut _4;
    _u1 = storage_dead::<'static, '_x0, &'_5 isize>(move _x0);
    t2 = &t0;
    _7 = &*(*t2);
    q = &*_7;
    _x2 = &mut _7;
    _u1 = storage_dead::<'static, '_x2, &'_11 isize>(move _x2);
    _9 = &*t0;
    r = &*_9;
    _x3 = &mut _9;
    _u1 = storage_dead::<'static, '_x3, &'_13 isize>(move _x3);
    _0 = ();
    _x4 = &mut r;
    _u1 = storage_dead::<'static, '_x4, &'_12 isize>(move _x4);
    _x5 = &mut q;
    _u1 = storage_dead::<'static, '_x5, &'_10 isize>(move _x5);
    _x6 = &mut t2;
    _u1 = storage_dead::<'static, '_x6, &'_8 &'_9 mut isize>(move _x6);
    _x7 = &mut p;
    _u1 = storage_dead::<'static, '_x7, &'_4 isize>(move _x7);
    _x8 = &mut t1;
    _u1 = storage_dead::<'static, '_x8, &'a mut isize>(move _x8);
    _x9 = &mut t0;
    _u1 = storage_dead::<'static, '_x9, &'a mut isize>(move _x9);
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
