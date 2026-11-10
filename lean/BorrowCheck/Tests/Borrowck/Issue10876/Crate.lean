/-
  Extracted by `bc-extract` from `issue-10876.rs` (Charon 0.1.299).
  Source: https://github.com/rust-lang/rust/blob/923c95cdf5ba65cea505aa2ea829f578e1506ed8/tests/ui/borrowck/issue-10876.rs
  rustc arguments: --edition=2015

  Rust source:

```rust
//@ check-pass

enum Nat {
    S(Box<Nat>),
    Z
}
fn test(x: &mut Nat) {
    let mut p = &mut *x;
    loop {
        match p {
            &mut Nat::Z => break,
            &mut Nat::S(ref mut n) => p = &mut *n
        }
    }
}

fn main() {}
```
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Tests.Borrowck.Issue10876 begin
  -- The panic result of every function.
  enum Result<+T: Forget + Call> has Move if T: Move {
    Ok(T),
    Panic,
  }

  -- The end of the storage of a local (`StorageDead`), initialized or moved out.
  external fn storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> () where 'a <= 'static;

  enum Nat has Move {
    S(Box<Nat>),
    Z,
  }

  fn test<'static, '_s0>(x: &'_s0 mut Nat) -> Result<()> where '_s0 <= 'static {
    let _0: ();
    let p: &'_2 mut Nat;
    let n: &'_4 mut Box<Nat>;
    let _4: &'_5 mut Nat;
    let _5: &'_6 mut Box<Nat>;
    let _x0: &'_x0 mut &'_5 mut Nat;
    let _u1: ();
    let _x2: &'_x2 mut &'_6 mut Box<Nat>;
    let _x3: &'_x3 mut &'_4 mut Box<Nat>;
    let _x4: &'_x4 mut &'_2 mut Nat;
    let _x5: &'_x5 mut &'_s0 mut Nat;

    _0 = ();
    p = &mut *x;
    loop {
      match *p {
        Nat::S => {
          n = &mut (*p as Nat::S).0;
          _5 = &mut *n;
          _4 = &mut *(*_5);
          p = move _4;
          _x0 = &mut _4;
          _u1 = storage_dead::<'static, '_x0, &'_5 mut Nat>(move _x0);
          _x2 = &mut _5;
          _u1 = storage_dead::<'static, '_x2, &'_6 mut Box<Nat>>(move _x2);
          _x3 = &mut n;
          _u1 = storage_dead::<'static, '_x3, &'_4 mut Box<Nat>>(move _x3);
          continue;
        },
        Nat::Z => {
          break;
        },
      }
    }
    _0 = ();
    _x4 = &mut p;
    _u1 = storage_dead::<'static, '_x4, &'_2 mut Nat>(move _x4);
    _x5 = &mut x;
    _u1 = storage_dead::<'static, '_x5, &'_s0 mut Nat>(move _x5);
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

  -- Not extracted (Charon's drop glue, replaced by `drop_glue`): issue_10876::Nat::{impl}::{DropGlue}
end
