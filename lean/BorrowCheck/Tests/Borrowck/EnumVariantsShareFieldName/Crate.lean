/-
  Extracted by `bc-extract` from `enum-variants-share-field-name.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/enum-variants-share-field-name.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//! Regression test for <https://github.com/rust-lang/rust/issues/27889>.
//! Test that a field can have the same name in different variants
//! of an enum, and borrowck won't treat them as the same value.
//@ check-pass
#![allow(unused_assignments)]
#![allow(unused_variables)]

pub enum Foo {
    X { foo: u32 },
    Y { foo: u32 }
}

pub fn foo(mut x: Foo) {
    let mut y = None;
    let mut z = None;
    if let Foo::X { ref foo } = x {
        z = Some(foo);
    }
    if let Foo::Y { ref mut foo } = x {
        y = Some(foo);
    }
}

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.EnumVariantsShareFieldName begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  enum Foo has Move {
    X { foo: u32 },
    Y { foo: u32 },
  }

  enum Option<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn foo<'static>(x: Foo) -> Result<()> {
    let _0: ();
    let y: Option<&'_4 mut u32>;
    let z: Option<&'_10 u32>;
    let foo_4: &'_12 u32;
    let _5: Option<&'_13 u32>;
    let _6: &'_15 u32;
    let foo_7: &'_16 mut u32;
    let _8: Option<&'_17 mut u32>;
    let _9: &'_19 mut u32;
    let _x0: &'_x0 mut &'_15 u32;
    let _u1: ();
    let _x2: &'_x2 mut Option<&'_13 u32>;
    let _x3: &'_x3 mut &'_12 u32;
    let _x4: &'_x4 mut Option<&'_10 u32>;
    let _x5: &'_x5 mut Option<&'_4 mut u32>;
    let _x6: &'_x6 mut Foo;
    let _x7: &'_x7 mut &'_19 mut u32;
    let _x8: &'_x8 mut Option<&'_17 mut u32>;
    let _x9: &'_x9 mut &'_16 mut u32;
    let _x10: &'_x10 mut Option<&'_10 u32>;
    let _x11: &'_x11 mut Option<&'_4 mut u32>;
    let _x12: &'_x12 mut Foo;

    _0 = ();
    y = Option::<&'_20 mut u32>::None;
    z = Option::<&'_23 u32>::None;
    match x {
      Foo::X => {
        foo_4 = &(x as Foo::X).0;
        _6 = copy foo_4;
        _5 = Option::<&'_26 u32>::Some(move _6);
        _x0 = &mut _6;
        _u1 = storage_dead::<'static, '_x0, &'_15 u32>(move _x0);
        z = move _5;
        _x2 = &mut _5;
        _u1 = storage_dead::<'static, '_x2, Option<&'_13 u32>>(move _x2);
        _x3 = &mut foo_4;
        _u1 = storage_dead::<'static, '_x3, &'_12 u32>(move _x3);
      },
      Foo::Y => {
      },
    }
    match x {
      Foo::X => {
        _0 = ();
        _x4 = &mut z;
        _u1 = storage_dead::<'static, '_x4, Option<&'_10 u32>>(move _x4);
        _x5 = &mut y;
        _u1 = storage_dead::<'static, '_x5, Option<&'_4 mut u32>>(move _x5);
        _x6 = &mut x;
        _u1 = storage_dead::<'static, '_x6, Foo>(move _x6);
        @out = Result::<()>::Ok(move _0);
        return;
      },
      Foo::Y => {
      },
    }
    foo_7 = &mut (x as Foo::Y).0;
    _9 = move foo_7;
    _8 = Option::<&'_29 mut u32>::Some(move _9);
    _x7 = &mut _9;
    _u1 = storage_dead::<'static, '_x7, &'_19 mut u32>(move _x7);
    y = move _8;
    _x8 = &mut _8;
    _u1 = storage_dead::<'static, '_x8, Option<&'_17 mut u32>>(move _x8);
    _0 = ();
    _x9 = &mut foo_7;
    _u1 = storage_dead::<'static, '_x9, &'_16 mut u32>(move _x9);
    _x10 = &mut z;
    _u1 = storage_dead::<'static, '_x10, Option<&'_10 u32>>(move _x10);
    _x11 = &mut y;
    _u1 = storage_dead::<'static, '_x11, Option<&'_4 mut u32>>(move _x11);
    _x12 = &mut x;
    _u1 = storage_dead::<'static, '_x12, Foo>(move _x12);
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
