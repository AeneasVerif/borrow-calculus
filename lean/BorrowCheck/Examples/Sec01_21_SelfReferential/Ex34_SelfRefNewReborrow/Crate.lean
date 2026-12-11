/-
  Self-referential types (`doc/BC/00-examples.typ`, § Self-referential types):
  `new` builds a value of the self-referential structure `S` and folds it,
  hiding its existential lifetime; `reborrow` reborrows a field of `*s` and
  forgets `s`. Unlike in the document, the slices `[u32]` are `u32`,
  `split_at_mut` is an external function returning two borrows of its
  argument, and the fields are accessed by index.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_21_SelfReferential.Ex34_SelfRefNewReborrow begin
  struct S has Move { exists 'a, alloc: Box<mut_loan 'a u32>, s1: &'a mut u32, s2: &'a mut u32 }

  external fn split_at_mut<'a>(x: &'a mut u32) -> (&'a mut u32, &'a mut u32);

  fn new() -> S {
    let alloc: Box<u32>;
    let r: &'a mut u32;
    let p: (&'a mut u32, &'a mut u32);
    let s: S;

    alloc = Box::new(0u32);
    r = &mut *alloc;
    p = split_at_mut::<'a>(move r);
    s = S(move alloc, move p.0, move p.1);
    @out = move s;
    return;
  }

  fn reborrow<'b>(s: &'b mut S) -> &'b mut u32 {
    @out = &mut *(*s as S).1;
    return;
  }
end
