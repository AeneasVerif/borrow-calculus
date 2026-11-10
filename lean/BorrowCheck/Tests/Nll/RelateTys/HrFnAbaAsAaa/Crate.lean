/-
  Extracted by `bc-extract` from `hr-fn-aba-as-aaa.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/relate_tys/hr-fn-aba-as-aaa.rs
  rustc arguments: -Zno-leak-check --edition=2015

  Rust source:

```rust
// Test that the NLL `relate_tys` code correctly deduces that a
// function returning always its first argument can be upcast to one
// that returns either first or second argument.
//
//@ check-pass
//@ compile-flags:-Zno-leak-check

#![allow(dropping_copy_types)]

fn make_it() -> for<'a, 'b> fn(&'a u32, &'b u32) -> &'a u32 {
    panic!()
}

fn main() {
    let a: for<'a> fn(&'a u32, &'a u32) -> &'a u32 = make_it();
    drop(a);
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.RelateTys.HrFnAbaAsAaa begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn make_it<'static>() -> Result<(for<'_b0_0, '_b0_1> fn(&'_b0_0 u32, &'_b0_1 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static, '_b0_1 <= 'static)> {
    let _0: (for<'_b0_0, '_b0_1> fn(&'_b0_0 u32, &'_b0_1 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static, '_b0_1 <= 'static);

    @out = Result::<(for<'_b0_0, '_b0_1> fn(&'_b0_0 u32, &'_b0_1 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static, '_b0_1 <= 'static)>::Panic;
    return;
  }

  fn main<'static>() -> Result<()> {
    let _0: ();
    let a: (for<'_b0_0> fn(&'_b0_0 u32, &'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static);
    let _2: ();
    let _3: (for<'_b0_0> fn(&'_b0_0 u32, &'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static);
    let _r0: Result<(for<'_b0_0> fn(&'_b0_0 u32, &'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static)>;
    let _r1: Result<()>;
    let _x2: &'_x2 mut (for<'_b0_0> fn(&'_b0_0 u32, &'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static);
    let _u3: ();
    let _x4: &'_x4 mut ();
    let _x5: &'_x5 mut (for<'_b0_0> fn(&'_b0_0 u32, &'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static);

    _0 = ();
    _r0 = make_it::<'static>();
    match _r0 {
      Result::Ok => {
        a = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _3 = copy a;
    _r1 = drop::<'static, (for<'_b0_0> fn(&'_b0_0 u32, &'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static)>(move _3);
    match _r1 {
      Result::Ok => {
        _2 = move (_r1 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x2 = &mut _3;
    _u3 = storage_dead::<'static, '_x2, (for<'_b0_0> fn(&'_b0_0 u32, &'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static)>(move _x2);
    _x4 = &mut _2;
    _u3 = storage_dead::<'static, '_x4, ()>(move _x4);
    _0 = ();
    _x5 = &mut a;
    _u3 = storage_dead::<'static, '_x5, (for<'_b0_0> fn(&'_b0_0 u32, &'_b0_0 u32) -> Result<&'_b0_0 u32> where '_b0_0 <= 'static)>(move _x5);
    @out = Result::<()>::Ok(move _0);
    return;
  }

  external fn drop<'static, T: Move + Forget>(x0: T) -> Result<()>;
end
