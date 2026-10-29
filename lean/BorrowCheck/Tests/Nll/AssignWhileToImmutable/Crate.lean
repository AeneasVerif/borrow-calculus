/-
  Extracted by `bc-extract` from `assign-while-to-immutable.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/assign-while-to-immutable.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
// We used to incorrectly assign to `x` twice when generating MIR for this
// function, preventing this from compiling.

//@ check-pass

fn main() {
    let x: () = while false {
        break;
    };
    let y: () = 'l: while break 'l {};
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.AssignWhileToImmutable begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  fn main<'static>() -> Result<()> {
    let _0: ();
    let _1: bool;
    let _c0: bool;
    let _x1: &'_x1 mut bool;
    let _u2: ();

    _0 = ();
    _1 = false;
    _c0 = move _1;
    if _c0 {
    } else {
    }
    _x1 = &mut _1;
    _u2 = storage_dead::<'static, '_x1, bool>(move _x1);
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }
end
