/-
  Extracted by `bc-extract` from `borrowck-assign-to-subfield.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/borrowck-assign-to-subfield.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ run-pass

#[allow(unused)]
pub fn main() {
    struct A {
        a: isize,
        w: B,
    }
    struct B {
        a: isize
    }
    let mut p = A {
        a: 1,
        w: B {a: 1},
    };

    // even though `x` is not declared as a mutable field,
    // `p` as a whole is mutable, so it can be modified.
    p.a = 2;

    // this is true for an interior field too
    p.w.a = 2;
}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.BorrowckAssignToSubfield begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  struct A has Move { a: isize, w: B }

  struct B has Move { a: isize }

  fn main<'static>() -> Result<()> {
    let _0: ();
    let p: A;
    let _2: B;
    let _x0: &'_x0 mut B;
    let _u1: ();
    let _x2: &'_x2 mut A;

    _0 = ();
    _2 = B(1isize);
    p = A(1isize, move _2);
    _x0 = &mut _2;
    _u1 = storage_dead::<'static, '_x0, B>(move _x0);
    (p as A).0 = 2isize;
    ((p as A).1 as B).0 = 2isize;
    _0 = ();
    _x2 = &mut p;
    _u1 = storage_dead::<'static, '_x2, A>(move _x2);
    @out = Result::<()>::Ok(move _0);
    return;
  }
end
