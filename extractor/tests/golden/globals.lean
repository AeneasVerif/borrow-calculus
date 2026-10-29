/-
  Extracted by `bc-extract` from `globals.rs` (Charon 0.1.299).
  rustc arguments: --edition=2015

  Rust source:

```rust
pub struct Foo<'a> {
    x: &'a i32,
}

pub const ONE: u32 = 1;

pub static ZERO: u32 = 0;

pub fn promoted() -> &'static i32 {
    // `&3` is a promoted constant
    &3
}

pub fn consts() -> u32 {
    ONE + ZERO
}

pub fn borrow_promoted() {
    let _f = Foo { x: &5 };
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate Golden.Globals begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  -- `add` on `u32`, with the overflow flag.
  external fn checked_add_u32<'static>(x: u32, y: u32) -> (u32, bool);

  external fn ONE<'static>() -> u32;

  external fn ZERO<'static>() -> &'static u32;

  external fn promoted__PromotedConst<'static>() -> &'static i32;

  external fn borrow_promoted__PromotedConst<'static>() -> &'static i32;

  struct Foo<+'a> has Move { x: &'a i32 }

  fn promoted<'static>() -> Result<&'static i32> {
    let _0: &'_1 i32;
    let _1: &'_2 i32;
    let _2: &'_3 i32;
    let _g0: &'static i32;
    let _x1: &'_x1 mut &'_2 i32;
    let _u2: ();
    let _x3: &'_x3 mut &'_3 i32;

    _g0 = promoted__PromotedConst::<'static>();
    _2 = copy _g0;
    _1 = &*_2;
    _0 = &*_1;
    _x1 = &mut _1;
    _u2 = storage_dead::<'static, '_x1, &'_2 i32>(move _x1);
    _x3 = &mut _2;
    _u2 = storage_dead::<'static, '_x3, &'_3 i32>(move _x3);
    @out = Result::<&'static i32>::Ok(move _0);
    return;
  }

  fn consts<'static>() -> Result<u32> {
    let _0: u32;
    let _1: u32;
    let _2: (u32, bool);
    let _g0: &'static u32;
    let _g1: u32;
    let _c2: bool;
    let _x3: &'_x3 mut (u32, bool);
    let _u4: ();
    let _x5: &'_x5 mut u32;
    let _x6: &'_x6 mut (u32, bool);

    _g0 = ZERO::<'static>();
    _1 = copy *_g0;
    _g1 = ONE::<'static>();
    _2 = checked_add_u32::<'static>(copy _g1, copy _1);
    _c2 = move _2.1;
    if _c2 {
      _x3 = &mut _2;
      _u4 = storage_dead::<'static, '_x3, (u32, bool)>(move _x3);
      @out = Result::<u32>::Panic;
      return;
    } else {
    }
    _0 = move _2.0;
    _x5 = &mut _1;
    _u4 = storage_dead::<'static, '_x5, u32>(move _x5);
    _x6 = &mut _2;
    _u4 = storage_dead::<'static, '_x6, (u32, bool)>(move _x6);
    @out = Result::<u32>::Ok(move _0);
    return;
  }

  fn borrow_promoted<'static>() -> Result<()> {
    let _0: ();
    let _f_1: Foo<'_1>;
    let _2: &'_3 i32;
    let _3: &'_4 i32;
    let _4: &'_5 i32;
    let _g0: &'static i32;
    let _x1: &'_x1 mut &'_3 i32;
    let _u2: ();
    let _x3: &'_x3 mut &'_4 i32;
    let _x4: &'_x4 mut Foo<'_1>;
    let _x5: &'_x5 mut &'_5 i32;

    _0 = ();
    _g0 = borrow_promoted__PromotedConst::<'static>();
    _4 = copy _g0;
    _3 = &*_4;
    _2 = &*_3;
    _f_1 = Foo::<'_7>(move _2);
    _x1 = &mut _2;
    _u2 = storage_dead::<'static, '_x1, &'_3 i32>(move _x1);
    _x3 = &mut _3;
    _u2 = storage_dead::<'static, '_x3, &'_4 i32>(move _x3);
    _0 = ();
    _x4 = &mut _f_1;
    _u2 = storage_dead::<'static, '_x4, Foo<'_1>>(move _x4);
    _x5 = &mut _4;
    _u2 = storage_dead::<'static, '_x5, &'_5 i32>(move _x5);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  -- Not extracted nor checked (initializers of globals): globals::ONE, globals::ZERO, globals::promoted::{PromotedConst}, globals::borrow_promoted::{PromotedConst}
end
