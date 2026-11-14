/-
  Extracted by `bc-extract` from `lint-no-err.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/lint-no-err.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ check-pass

// mir borrowck previously incorrectly set `tainted_by_errors`
// when buffering lints, which resulted in ICE later on,
// see #94502.

struct Repro;
impl Repro {
    fn get(&self) -> &i32 {
        &3
    }

    fn insert(&mut self, _: i32) {}
}

fn main() {
    let x = &0;
    let mut conflict = Repro;
    let prev = conflict.get();
    conflict.insert(*prev + *x);
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.LintNoErr begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  -- `add` on `i32`, with the overflow flag.
  external fn checked_add_i32<'static>(x: i32, y: i32) -> (i32, bool);

  external fn main__PromotedConst<'static>() -> &'static i32;

  external fn impl_Repro__get__PromotedConst<'static>() -> &'static i32;

  struct Repro has Move;

  fn main<'static>() -> Result<()> {
    let _0: ();
    let x: &'_1 i32;
    let conflict: Repro;
    let prev: &'_2 i32;
    let _4: &'_4 Repro;
    let _5: ();
    let _6: &'_6 mut Repro;
    let _7: i32;
    let _8: i32;
    let _9: i32;
    let _10: (i32, bool);
    let _11: &'_7 i32;
    let _g0: &'static i32;
    let _r1: Result<&'_2 i32>;
    let _x2: &'_x2 mut &'_7 i32;
    let _u3: ();
    let _x4: &'_x4 mut (i32, bool);
    let _x5: &'_x5 mut &'_4 Repro;
    let _c6: bool;
    let _x7: &'_x7 mut &'_7 i32;
    let _x8: &'_x8 mut (i32, bool);
    let _x9: &'_x9 mut i32;
    let _x10: &'_x10 mut i32;
    let _r11: Result<()>;
    let _x12: &'_x12 mut &'_7 i32;
    let _x13: &'_x13 mut (i32, bool);
    let _x14: &'_x14 mut i32;
    let _x15: &'_x15 mut &'_6 mut Repro;
    let _x16: &'_x16 mut ();
    let _x17: &'_x17 mut &'_2 i32;
    let _x18: &'_x18 mut Repro;
    let _x19: &'_x19 mut &'_1 i32;
    let _x20: &'_x20 mut &'_7 i32;
    let _x21: &'_x21 mut (i32, bool);

    _0 = ();
    _g0 = main__PromotedConst::<'static>();
    _11 = copy _g0;
    x = &*_11;
    conflict = Repro;
    _4 = &conflict;
    _r1 = impl_Repro__get::<'static, '_10>(move _4);
    match _r1 {
      Result::Ok => {
        prev = move (_r1 as Result::Ok).0;
      },
      Result::Panic => {
        _x2 = &mut _11;
        _u3 = storage_dead::<'static, '_x2, &'_7 i32>(move _x2);
        _x4 = &mut _10;
        _u3 = storage_dead::<'static, '_x4, (i32, bool)>(move _x4);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x5 = &mut _4;
    _u3 = storage_dead::<'static, '_x5, &'_4 Repro>(move _x5);
    _6 = &two_phase conflict;
    _8 = copy *prev;
    _9 = copy *x;
    _10 = checked_add_i32::<'static>(copy _8, copy _9);
    _c6 = move _10.1;
    if _c6 {
      _x7 = &mut _11;
      _u3 = storage_dead::<'static, '_x7, &'_7 i32>(move _x7);
      _x8 = &mut _10;
      _u3 = storage_dead::<'static, '_x8, (i32, bool)>(move _x8);
      @out = Result::<()>::Panic;
      return;
    } else {
    }
    _7 = move _10.0;
    _x9 = &mut _9;
    _u3 = storage_dead::<'static, '_x9, i32>(move _x9);
    _x10 = &mut _8;
    _u3 = storage_dead::<'static, '_x10, i32>(move _x10);
    _r11 = insert::<'static, '_12>(move _6, move _7);
    match _r11 {
      Result::Ok => {
        _5 = move (_r11 as Result::Ok).0;
      },
      Result::Panic => {
        _x12 = &mut _11;
        _u3 = storage_dead::<'static, '_x12, &'_7 i32>(move _x12);
        _x13 = &mut _10;
        _u3 = storage_dead::<'static, '_x13, (i32, bool)>(move _x13);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x14 = &mut _7;
    _u3 = storage_dead::<'static, '_x14, i32>(move _x14);
    _x15 = &mut _6;
    _u3 = storage_dead::<'static, '_x15, &'_6 mut Repro>(move _x15);
    _x16 = &mut _5;
    _u3 = storage_dead::<'static, '_x16, ()>(move _x16);
    _0 = ();
    _x17 = &mut prev;
    _u3 = storage_dead::<'static, '_x17, &'_2 i32>(move _x17);
    _x18 = &mut conflict;
    _u3 = storage_dead::<'static, '_x18, Repro>(move _x18);
    _x19 = &mut x;
    _u3 = storage_dead::<'static, '_x19, &'_1 i32>(move _x19);
    _x20 = &mut _11;
    _u3 = storage_dead::<'static, '_x20, &'_7 i32>(move _x20);
    _x21 = &mut _10;
    _u3 = storage_dead::<'static, '_x21, (i32, bool)>(move _x21);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn impl_Repro__get<'static, '_s0>(self: &'_s0 Repro) -> Result<&'_s0 i32> where '_s0 <= 'static {
    let _0: &'_1 i32;
    let _2: &'_4 i32;
    let _3: &'_5 i32;
    let _g0: &'static i32;
    let _x1: &'_x1 mut &'_4 i32;
    let _u2: ();
    let _x3: &'_x3 mut &'_5 i32;
    let _x4: &'_x4 mut &'_s0 Repro;

    _g0 = impl_Repro__get__PromotedConst::<'static>();
    _3 = copy _g0;
    _2 = &*_3;
    _0 = &*_2;
    _x1 = &mut _2;
    _u2 = storage_dead::<'static, '_x1, &'_4 i32>(move _x1);
    _x3 = &mut _3;
    _u2 = storage_dead::<'static, '_x3, &'_5 i32>(move _x3);
    _x4 = &mut self;
    _u2 = storage_dead::<'static, '_x4, &'_s0 Repro>(move _x4);
    @out = Result::<&'_s0 i32>::Ok(move _0);
    return;
  }

  fn insert<'static, '_s0>(self: &'_s0 mut Repro, _2: i32) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let _x0: &'_x0 mut i32;
    let _u1: ();
    let _x2: &'_x2 mut &'_s0 mut Repro;

    _0 = ();
    _0 = ();
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, i32>(move _x0);
    _x2 = &mut self;
    _u1 = storage_dead::<'static, '_x2, &'_s0 mut Repro>(move _x2);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  -- Not extracted nor checked (initializers of globals): lint_no_err::main::{PromotedConst}, lint_no_err::{impl}::get::{PromotedConst}
end
