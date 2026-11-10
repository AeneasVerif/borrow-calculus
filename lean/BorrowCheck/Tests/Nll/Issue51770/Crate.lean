/-
  Extracted by `bc-extract` from `issue-51770.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/nll/issue-51770.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ check-pass

#![crate_type = "lib"]

// In an older version, when NLL was still a feature, the following previously did not compile

use std::ops::Index;

pub struct Test<T> {
    a: T,
}

impl<T> Index<usize> for Test<T> {
    type Output = T;

    fn index(&self, _index: usize) -> &Self::Output {
        &self.a
    }
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Nll.Issue51770 begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct Test<+T: Forget + Call> has Move if T: Move { a: T }

  fn impl_Index_for_Test__index<'static, '_s0, T: Move + Forget>(self: &'_s0 Test<T>, _index_2: usize) -> Result<&'_s0 T> where '_s0 <= 'static {
    let _0: &'_1 T;
    let _3: &'_4 T;
    let _x0: &'_x0 mut &'_4 T;
    let _u1: ();
    let _x2: &'_x2 mut usize;
    let _x3: &'_x3 mut &'_s0 Test<T>;

    _3 = &(*self as Test).0;
    _0 = &*_3;
    _x0 = &mut _3;
    _u1 = storage_dead::<'static, '_x0, &'_4 T>(move _x0);
    _x2 = &mut _index_2;
    _u1 = storage_dead::<'static, '_x2, usize>(move _x2);
    _x3 = &mut self;
    _u1 = storage_dead::<'static, '_x3, &'_s0 Test<T>>(move _x3);
    @out = Result::<&'_s0 T>::Ok(move _0);
    return;
  }

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): issue_51770::Test::{impl}::{DropGlue}
end
