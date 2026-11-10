/-
  Extracted by `bc-extract` from `issue-70919-drop-in-loop.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/issue-70919-drop-in-loop.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
// Regression test for issue #70919
// Tests that we don't emit a spurious "borrow might be used" error
// when we have an explicit `drop` in a loop

//@ check-pass

struct WrapperWithDrop<'a>(&'a mut bool);
impl<'a> Drop for WrapperWithDrop<'a> {
    fn drop(&mut self) {
    }
}

fn drop_in_loop() {
    let mut base = true;
    let mut wrapper = WrapperWithDrop(&mut base);
    loop {
        drop(wrapper);

        base = false;
        wrapper = WrapperWithDrop(&mut base);
    }
}

fn main() {
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.Issue70919DropInLoop begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct WrapperWithDrop<+'a>(&'a mut bool) has Move;

  fn drop_in_loop<'static>() -> Result<()> {
    let _0: ();
    let base: bool;
    let wrapper: WrapperWithDrop<'_1>;
    let _3: &'_3 mut bool;
    let _4: &'_4 mut bool;
    let _5: ();
    let _6: WrapperWithDrop<'_5>;
    let _7: WrapperWithDrop<'_6>;
    let _8: &'_7 mut bool;
    let _9: &'_8 mut bool;
    let _x0: &'_x0 mut &'_3 mut bool;
    let _u1: ();
    let _x2: &'_x2 mut &'_4 mut bool;
    let _r3: Result<()>;
    let _x4: &'_x4 mut WrapperWithDrop<'_1>;
    let _x5: &'_x5 mut bool;
    let _x6: &'_x6 mut WrapperWithDrop<'_5>;
    let _x7: &'_x7 mut ();
    let _x8: &'_x8 mut &'_7 mut bool;
    let _x9: &'_x9 mut WrapperWithDrop<'_6>;
    let _x10: &'_x10 mut &'_8 mut bool;
    let _x11: &'_x11 mut WrapperWithDrop<'_1>;
    let _x12: &'_x12 mut bool;

    _0 = ();
    base = true;
    _4 = &mut base;
    _3 = &two_phase *_4;
    wrapper = WrapperWithDrop(move _3);
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, &'_3 mut bool>(move _x0);
    _x2 = &mut _4;
    _u1 = storage_dead::<'static, '_x2, &'_4 mut bool>(move _x2);
    loop {
      _6 = move wrapper;
      _r3 = core__mem__drop::<'static, WrapperWithDrop<'_11>>(move _6);
      match _r3 {
        Result::Ok => {
          _5 = move (_r3 as Result::Ok).0;
        },
        Result::Panic => {
          _x4 = &mut wrapper;
          _u1 = storage_dead::<'static, '_x4, WrapperWithDrop<'_1>>(move _x4);
          _x5 = &mut base;
          _u1 = storage_dead::<'static, '_x5, bool>(move _x5);
          @out = Result::<()>::Panic;
          return;
        },
      }
      _x6 = &mut _6;
      _u1 = storage_dead::<'static, '_x6, WrapperWithDrop<'_5>>(move _x6);
      _x7 = &mut _5;
      _u1 = storage_dead::<'static, '_x7, ()>(move _x7);
      base = false;
      _9 = &mut base;
      _8 = &two_phase *_9;
      _7 = WrapperWithDrop(move _8);
      _x8 = &mut _8;
      _u1 = storage_dead::<'static, '_x8, &'_7 mut bool>(move _x8);
      wrapper = move _7;
      _x9 = &mut _7;
      _u1 = storage_dead::<'static, '_x9, WrapperWithDrop<'_6>>(move _x9);
      _x10 = &mut _9;
      _u1 = storage_dead::<'static, '_x10, &'_8 mut bool>(move _x10);
      continue;
    }
    _x11 = &mut wrapper;
    _u1 = storage_dead::<'static, '_x11, WrapperWithDrop<'_1>>(move _x11);
    _x12 = &mut base;
    _u1 = storage_dead::<'static, '_x12, bool>(move _x12);
    @out = Result::<()>::Panic;
    return;
  }

  fn main<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn impl_Drop_for_WrapperWithDrop__drop<'static, 'a, '_s1>(self: &'_s1 mut WrapperWithDrop<'a>) -> Result<()> where '_s1 <= 'a, 'a <= 'static, '_s1 <= 'static {
    let _0: ();
    let _x0: &'_x0 mut &'_s1 mut WrapperWithDrop<'a>;
    let _u1: ();

    _0 = ();
    _0 = ();
    _x0 = &mut self;
    _u1 = storage_dead::<'static, '_x0, &'_s1 mut WrapperWithDrop<'a>>(move _x0);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  external fn core__mem__drop<'static, T: Move + Forget>(x0: T) -> Result<()>;

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): issue_70919_drop_in_loop::WrapperWithDrop::{impl}::{DropGlue}
end
