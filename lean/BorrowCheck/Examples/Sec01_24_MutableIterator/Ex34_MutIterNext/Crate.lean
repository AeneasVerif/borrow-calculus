/-
  Mutable iterator example (`doc/BC/00-examples.typ`, § Mutable iterator
  example): `next` advances the iterator `it` to the tail of the list and returns
  a borrow of its head. Unlike in the document, the recursive occurrence of
  `List` is boxed, as in Rust.
-/
import BorrowCheck.BC.Syntax.Elab

crate BorrowCheck.Examples.Sec01_24_MutableIterator.Ex34_MutIterNext begin
  enum List<+T: Forget + Call> has Move if T: Move {
    Nil,
    Cons(T, Box<List<T>>),
  }

  enum Option<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn next<'a, 'b, T: Move + Forget>(it: &'a mut &'b mut List<T>) -> Option<&'b mut T> where 'a <= 'b {
    let hd: &'b mut T;
    let tl: &'b mut List<T>;

    match **it {
      List::Nil => {
        @out = Option::<&'b mut T>::None;
      }
      List::Cons => {
        hd = &mut (**it as List::Cons).0;
        tl = &mut *(**it as List::Cons).1;
        *it = move tl;
        @out = Option::<&'b mut T>::Some(move hd);
      }
    }
    return;
  }
end
