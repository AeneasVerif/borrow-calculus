/-
  Extracted by `bc-extract` from `empty-type-predicate.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/empty-type-predicate.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
// Regression test for #61315
//
// `dyn T:` is lowered to `dyn T: ReEmpty` - check that we don't ICE in NLL for
// the unexpected region.

//@ check-pass

trait T {}
fn f() where dyn T: {}

fn main() { f(); }
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.EmptyTypePredicate begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn f<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  fn main<'static>() -> Result<()> {
    let _0: ();
    let _1: ();
    let _r0: Result<()>;
    let _x1: &'_x1 mut ();
    let _u2: ();

    _0 = ();
    _r0 = f::<'static>();
    match _r0 {
      Result::Ok => {
        _1 = move (_r0 as Result::Ok).0;
      },
      Result::Panic => {
        @out = Result::<()>::Panic;
        return;
      },
    }
    _x1 = &mut _1;
    _u2 = storage_dead::<'static, '_x1, ()>(move _x1);
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }
end
