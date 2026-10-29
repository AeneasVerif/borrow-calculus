/-
  Extracted by `bc-extract` from `region-lbr1-does-outlive-lbr2-because-implied-bound.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/closure-requirements/region-lbr1-does-outlive-lbr2-because-implied-bound.rs
  rustc arguments: -Zverbose-internals --edition=2015

  Rust source:

```rust
// Basic test for free regions in the NLL code. This test does not
// report an error because of the (implied) bound that `'b: 'a`.

//@ check-pass
//@ compile-flags:-Zverbose-internals

fn foo<'a, 'b>(x: &'a &'b u32) -> &'a u32 {
    &**x
}

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.ClosureRequirements.RegionLbr1DoesOutliveLbr2BecauseImpliedBound begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn foo<'static, 'a, 'b>(x: &'a &'b u32) -> Result<&'a u32> where 'a <= 'b, 'a <= 'static, 'b <= 'static {
    let _0: &'_1 u32;
    let _2: &'_6 u32;
    let _x0: &'_x0 mut &'_6 u32;
    let _u1: ();
    let _x2: &'_x2 mut &'a &'b u32;

    _2 = &*(*x);
    _0 = &*_2;
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, &'_6 u32>(move _x0);
    _x2 = &mut x;
    _u1 = storage_dead::<'static, '_x2, &'a &'b u32>(move _x2);
    @out = Result::<&'a u32>::Ok(move _0);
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
