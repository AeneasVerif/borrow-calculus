/-
  Extracted by `bc-extract` from `allow-backward-incompatible-drop-hint.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/polonius/allow-backward-incompatible-drop-hint.rs
  rustc arguments: -Zpolonius --edition=2015

  Rust source:

```rust
// Test for issue #157568
//@ compile-flags: -Zpolonius
//@ check-pass

#![warn(rust_2024_compatibility)]
pub struct F;
impl std::fmt::Debug for F {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("F").finish_non_exhaustive()
    }
}

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.Polonius.AllowBackwardIncompatibleDropHint begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  struct F has Move;

  fn main<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  -- Not extracted (unused): allow_backward_incompatible_drop_hint::{impl}::fmt
end
