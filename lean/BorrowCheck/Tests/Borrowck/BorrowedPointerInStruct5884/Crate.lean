/-
  Extracted by `bc-extract` from `borrowed-pointer-in-struct-5884.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/borrowed-pointer-in-struct-5884.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
// https://github.com/rust-lang/rust/issues/5884
//@ build-pass
#![allow(dead_code)]

pub struct Foo {
    a: isize,
}

struct Bar<'a> {
    a: Box<Option<isize>>,
    b: &'a Foo,
}

fn check(a: Box<Foo>) {
    let _ic = Bar{ b: &*a, a: Box::new(None) };
}

pub fn main(){}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.BorrowedPointerInStruct5884 begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct Foo has Move { a: isize }

  struct Bar<+'a> has Move { a: Box<Option<isize>>, b: &'a Foo }

  enum Option<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn check<'static>(a: Box<Foo>) -> Result<()> {
    let _0: ();
    let _ic_2: Bar<'_1>;
    let _3: &'_3 Foo;
    let _4: &'_4 Foo;
    let _5: Box<Option<isize>>;
    let _6: Option<isize>;
    let _x0: &'_x0 mut Option<isize>;
    let _u1: ();
    let _x2: &'_x2 mut Box<Option<isize>>;
    let _x3: &'_x3 mut &'_3 Foo;
    let _x4: &'_x4 mut &'_4 Foo;
    let _d5: &'_d5 mut Box<Option<isize>>;
    let _r6: Result<()>;
    let _d7: &'_d7 mut Box<Foo>;
    let _r8: Result<()>;
    let _x9: &'_x9 mut Box<Foo>;
    let _x10: &'_x10 mut Box<Foo>;
    let _x11: &'_x11 mut Bar<'_1>;
    let _d12: &'_d12 mut Box<Foo>;
    let _r13: Result<()>;
    let _x14: &'_x14 mut Box<Foo>;
    let _x15: &'_x15 mut Box<Foo>;

    _0 = ();
    _4 = &*a;
    _3 = &*_4;
    _6 = Option::<isize>::None;
    _5 = Box::new(move _6);
    _x0 = &mut _6;
    _u1 = storage_dead::<'static, '_x0, Option<isize>>(move _x0);
    _ic_2 = Bar(move _5, move _3);
    _x2 = &mut _5;
    _u1 = storage_dead::<'static, '_x2, Box<Option<isize>>>(move _x2);
    _x3 = &mut _3;
    _u1 = storage_dead::<'static, '_x3, &'_3 Foo>(move _x3);
    _x4 = &mut _4;
    _u1 = storage_dead::<'static, '_x4, &'_4 Foo>(move _x4);
    _0 = ();
    _d5 = &mut (_ic_2 as Bar).0;
    _r6 = drop_glue::<'static, '_d5, Box<Option<isize>>>(move _d5);
    match _r6 {
      Result::Ok => {
      },
      Result::Panic => {
        _d7 = &mut a;
        _r8 = drop_glue::<'static, '_d7, Box<Foo>>(move _d7);
        match _r8 {
          Result::Ok => {
          },
          Result::Panic => {
            _x9 = &mut a;
            _u1 = storage_dead::<'static, '_x9, Box<Foo>>(move _x9);
            abort;
          },
        }
        _x10 = &mut a;
        _u1 = storage_dead::<'static, '_x10, Box<Foo>>(move _x10);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x11 = &mut _ic_2;
    _u1 = storage_dead::<'static, '_x11, Bar<'_1>>(move _x11);
    _d12 = &mut a;
    _r13 = drop_glue::<'static, '_d12, Box<Foo>>(move _d12);
    match _r13 {
      Result::Ok => {
      },
      Result::Panic => {
        _x14 = &mut a;
        _u1 = storage_dead::<'static, '_x14, Box<Foo>>(move _x14);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x15 = &mut a;
    _u1 = storage_dead::<'static, '_x15, Box<Foo>>(move _x15);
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

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): borrowed_pointer_in_struct_5884::Bar::{impl}::{DropGlue}
end
