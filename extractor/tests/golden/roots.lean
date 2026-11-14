/-
  Extracted by `bc-extract` from `roots.rs` (Charon 0.1.299).
  rustc arguments: --edition=2015

  Rust source:

```rust
// Every local function with a body is extracted, used or not, except the
// initializers of globals (listed, never checked). (An unused closure, whose
// body is extracted too, is unsupported: `unsupported.rs`.)

pub struct S(pub u32);

impl S {
    // never called
    fn get(&self) -> u32 {
        self.0
    }
}

pub trait Tr {
    // a default method that no impl inherits
    fn twice(&self) -> u32 {
        2
    }
}

pub const C: u32 = 3;

pub trait Show {
    fn show(&self) -> u32;
}

impl Show for S {
    // a method of an impl, never called
    fn show(&self) -> u32 {
        self.0
    }
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate Golden.Roots begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct S(u32) has Move;

  fn impl_S__get<'static, '_s0>(self: &'_s0 S) -> Result<u32> where '_s0 <= 'static {
    let _0: u32;
    let _x0: &'_x0 mut &'_s0 S;
    let _u1: ();

    _0 = copy (*self as S).0;
    _x0 = &mut self;
    _u1 = storage_dead::<'static, '_x0, &'_s0 S>(move _x0);
    @out = Result::<u32>::Ok(move _0);
    return;
  }

  fn twice<'static, '_s0, Self: Move + Forget>(self: &'_s0 Self) -> Result<u32> where '_s0 <= 'static {
    let _0: u32;
    let _x0: &'_x0 mut &'_s0 Self;
    let _u1: ();

    _0 = 2u32;
    _x0 = &mut self;
    _u1 = storage_dead::<'static, '_x0, &'_s0 Self>(move _x0);
    @out = Result::<u32>::Ok(move _0);
    return;
  }

  fn show_<'static, '_s0>(self: &'_s0 S) -> Result<u32> where '_s0 <= 'static {
    let _0: u32;
    let _x0: &'_x0 mut &'_s0 S;
    let _u1: ();

    _0 = copy (*self as S).0;
    _x0 = &mut self;
    _u1 = storage_dead::<'static, '_x0, &'_s0 S>(move _x0);
    @out = Result::<u32>::Ok(move _0);
    return;
  }

  -- Not extracted nor checked (initializers of globals): roots::C
end
