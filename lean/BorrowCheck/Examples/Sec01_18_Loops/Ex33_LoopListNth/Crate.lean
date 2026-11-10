/-
  Loops (`doc/BC/00-examples.typ`, § Loops): the `i`-th element of a list,
  found by advancing a mutable borrow `l` in a loop. The loop invariant is the
  fixed point (1) of the document, with a fresh lifetime `'d` for the borrow `l`
  (`l ↦ &'d mut List<T>`, `hd`, `tl ↦ ⊥`), but with the constraint `'d ≤ 'a`
  instead of the document's `'d >= 'a` (borrows are contravariant in their
  lifetime: `&'a mut List<T>` is a subtype of `&'d mut List<T>` only if
  `'d ≤ 'a`). At the `continue`, the lifetime `'c` of the reborrow of the tail
  is unified with `'d`. As in the document, the recursive occurrence of `List`
  is not boxed, and `panic!()` becomes `abort`.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_18_Loops.Ex33_LoopListNth begin
  enum List<+T: Forget + Call> has Move if T: Move {
    Nil,
    Cons(T, List<T>),
  }

  fn nth<'a, T: Move + Forget>(l: &'a mut List<T>, i: usize) -> &'a mut T {
    let hd: &'a mut T;
    let tl: &'a mut List<T>;
    let c: bool;

    loop {
      match *l {
        List::Nil => {
          abort;
        }
        List::Cons => {
          hd = &mut (*l as List::Cons).0;
          tl = &mut (*l as List::Cons).1;
          c = copy i == 0usize;
          if c {
            @out = move hd;
            break;
          } else {
            i = copy i - 1usize;
            l = move tl;
            continue;
          }
        }
      }
    }
    return;
  }
end
