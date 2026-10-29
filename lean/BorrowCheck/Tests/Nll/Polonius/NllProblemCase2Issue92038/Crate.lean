/-
  Extracted by `bc-extract` from `nll-problem-case-2-issue-92038.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/polonius/nll-problem-case-2-issue-92038.rs
  rustc arguments: -Z polonius=next --cfg polonius --edition=2015

  Rust source:

```rust
#![crate_type = "lib"]

// This test demonstrates a shortcoming of NLL known as problem case #2
// https://rust-lang.github.io/rfcs/2094-nll.html#problem-case-2-conditional-control-flow
// This MCVE is copied from https://github.com/rust-lang/rust/issues/92038.

//@ ignore-compare-mode-polonius (explicit revisions)
//@ revisions: nll polonius legacy
//@ [nll] compile-flags: -Z polonius=off
//@ [polonius] check-pass
//@ [polonius] compile-flags: -Z polonius=next
//@ [legacy] check-pass
//@ [legacy] compile-flags: -Z polonius=legacy

fn reborrow(a: &mut u8) -> &mut u8 {
    let b = &mut *a;
    if true { b } else { a } //[nll]~ ERROR: cannot borrow `*a` as mutable more than once at a time
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.Polonius.NllProblemCase2Issue92038 begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn reborrow<'static, '_s0>(a: &'_s0 mut u8) -> Result<&'_s0 mut u8> where '_s0 <= 'static {
    let _0: &'_1 mut u8;
    let _2: &'_3 mut u8;
    let b: &'_4 mut u8;
    let _4: &'_5 mut u8;
    let _5: bool;
    let _6: &'_6 mut u8;
    let _c0: bool;
    let _x1: &'_x1 mut &'_6 mut u8;
    let _u2: ();
    let _x3: &'_x3 mut bool;
    let _x4: &'_x4 mut &'_4 mut u8;
    let _x5: &'_x5 mut &'_5 mut u8;
    let _x6: &'_x6 mut &'_3 mut u8;
    let _x7: &'_x7 mut &'_s0 mut u8;

    b = &mut *a;
    _5 = true;
    _c0 = move _5;
    if _c0 {
      _6 = &mut *b;
      _4 = &mut *_6;
      _x1 = &mut _6;
      _u2 = storage_dead::<'static, '_x1, &'_6 mut u8>(move _x1);
    } else {
      _4 = &mut *a;
    }
    _2 = &mut *_4;
    _x3 = &mut _5;
    _u2 = storage_dead::<'static, '_x3, bool>(move _x3);
    _x4 = &mut b;
    _u2 = storage_dead::<'static, '_x4, &'_4 mut u8>(move _x4);
    _0 = &mut *_2;
    _x5 = &mut _4;
    _u2 = storage_dead::<'static, '_x5, &'_5 mut u8>(move _x5);
    _x6 = &mut _2;
    _u2 = storage_dead::<'static, '_x6, &'_3 mut u8>(move _x6);
    _x7 = &mut a;
    _u2 = storage_dead::<'static, '_x7, &'_s0 mut u8>(move _x7);
    @out = Result::<&'_s0 mut u8>::Ok(move _0);
    return;
  }
end
