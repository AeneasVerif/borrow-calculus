/-
  Extracted by `bc-extract` from `normalize-self-ty.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/user-annotations/normalize-self-ty.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
// Regression test for #55183: check a case where the self type from
// the inherent impl requires normalization to be equal to the
// user-provided type.
//
//@ check-pass

trait Mirror {
    type Me;
}

impl<T> Mirror for T {
    type Me = T;
}

struct Foo<A, B>(A, B);

impl<A> Foo<A, <A as Mirror>::Me> {
    fn m(_: A) { }
}

fn main() {
    <Foo<&'static u32, &u32>>::m(&22);
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.UserAnnotations.NormalizeSelfTy begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The drop glue of a type.
  external fn drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()> where 'a <= 'static;

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  external fn main__PromotedConst<'static>() -> &'static u32;

  struct Foo<+A: Forget + Call, +B: Forget + Call>(A, B) has Move if A: Move and B: Move;

  fn main<'static>() -> Result<()> {
    let _0: ();
    let _1: ();
    let _2: &'_1 u32;
    let _3: &'_2 u32;
    let _4: &'_3 u32;
    let _g0: &'static u32;
    let _r1: Result<()>;
    let _x2: &'_x2 mut &'_3 u32;
    let _u3: ();
    let _x4: &'_x4 mut &'_1 u32;
    let _x5: &'_x5 mut &'_2 u32;
    let _x6: &'_x6 mut ();
    let _x7: &'_x7 mut &'_3 u32;

    _0 = ();
    _g0 = main__PromotedConst::<'static>();
    _4 = copy _g0;
    _3 = &*_4;
    _2 = &*_3;
    _r1 = m::<'static, &'_6 u32>(move _2);
    match _r1 {
      Result::Ok => {
        _1 = move (_r1 as Result::Ok).0;
      },
      Result::Panic => {
        _x2 = &mut _4;
        _u3 = storage_dead::<'static, '_x2, &'_3 u32>(move _x2);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x4 = &mut _2;
    _u3 = storage_dead::<'static, '_x4, &'_1 u32>(move _x4);
    _x5 = &mut _3;
    _u3 = storage_dead::<'static, '_x5, &'_2 u32>(move _x5);
    _x6 = &mut _1;
    _u3 = storage_dead::<'static, '_x6, ()>(move _x6);
    _0 = ();
    _x7 = &mut _4;
    _u3 = storage_dead::<'static, '_x7, &'_3 u32>(move _x7);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn m<'static, A: Move + Forget>(_1: A) -> Result<()> {
    let _0: ();
    let _d0: &'_d0 mut A;
    let _r1: Result<()>;
    let _x2: &'_x2 mut A;
    let _u3: ();
    let _x4: &'_x4 mut A;

    _0 = ();
    _0 = ();
    _d0 = &mut _1;
    _r1 = drop_glue::<'static, '_d0, A>(move _d0);
    match _r1 {
      Result::Ok => {
      },
      Result::Panic => {
        _x2 = &mut _1;
        _u3 = storage_dead::<'static, '_x2, A>(move _x2);
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x4 = &mut _1;
    _u3 = storage_dead::<'static, '_x4, A>(move _x4);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  -- Not extracted nor checked (initializers of globals): normalize_self_ty::main::{PromotedConst}
end
