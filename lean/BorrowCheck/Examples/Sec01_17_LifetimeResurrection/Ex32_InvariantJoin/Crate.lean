/-
  Invariant join (`doc/BC/00-examples.typ`, § Invariant join (Polonius legacy)):
  `value` has an invariant lifetime `'c`, equal to `'a` in one branch and to
  `'b` in the other; Reorg-CollapseLifetimes replaces `'c` accordingly. The two
  branches are then joined into the state of the document (`'a`, `'b`,
  `value ↦ ⊥`, `@out ↦ Result<Invariant<'a>, Invariant<'b>>`), from which the
  return is evaluated once. The
  `Cell<&'a ()>` of the document is modelled by a struct invariant in `'a`
  (whose field is irrelevant), so `create` needs no borrow.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex32_InvariantJoin begin
  struct Invariant<='a>(u32) has Move;

  enum Result<+T: Forget + Call, +E: Forget + Call> has Move if T: Move and E: Move {
    Ok(T),
    Err(E),
  }

  fn create<'a>() -> Invariant<'a> {
    @out = Invariant::<'a>(0u32);
    return;
  }

  fn choose<'a, 'b>(choice: bool) -> Result<Invariant<'a>, Invariant<'b>> {
    let value: Invariant<'a>;

    value = create::<'c>();
    if choice {
      @out = Result::<Invariant<'a>, Invariant<'b>>::Ok(move value);
    } else {
      @out = Result::<Invariant<'a>, Invariant<'b>>::Err(move value);
    }
    return;
  }
end
