/-
  Extracted by `bc-extract` from `gat-outlives.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/alias-liveness/gat-outlives.rs
  rustc arguments: --cfg edition2024 --edition=2015

  Rust source:

```rust
//@ revisions: edition2024 polonius_alpha
//@ ignore-compare-mode-polonius (explicit revisions)
//@ check-pass

// Tests that liveness for regions in associated types considers outlives bounds.


trait Updater {
    // Because `'b` isn't known to outlive `'a`, then we know that
    // `Self::Changes<'a, 'b>` should not need to consider `'b` to be live.
    type Changes<'a, 'b>: 'a
    where
        Self: 'a;
    fn changes<'a, 'b>(&'a self, _value: &'b u8) -> Self::Changes<'a, 'b>;
    fn run(&self) {
        let mut cluster = 0u8;
        let changes = self.changes(&cluster);
        cluster = 1;
        let _ = changes;
    }
}

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.AliasLiveness.GatOutlives begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  fn main<'static>() -> Result<()> {
    let _0: ();

    _0 = ();
    _0 = ();
    @out = Result::<()>::Ok(move _0);
    return;
  }

  -- Not extracted (unused): gat_outlives::Updater::run
end
