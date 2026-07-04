TODO:
  LLBC talks about values, not types.
  The grammar is:
v ::=
  true | false | 0u32 | 1u32 | ... | 0u64 | 1u64 | ... | 0usize | 1usize | ... -- literal values
  x, y, ... -- symbolic values
  (v, v, ...) -- tuple values (use the arrow notation like with BC)
  ML l -- mutable loan (l is a unique loan identifier - you should use ell)
  MB l v -- mutable borrow (l is a unique loan identifier)
  RB l -- reserved borrow (l is a unique loan identifier)
  SL l v -- shared loan (l is a unique loan identifier)
  SB l v -- shared borrow (l is a unique loan identifier)
  Box v -- box
  Cons (v, v, ...) -- ADT constructor (use the arrow notation like with BC)
  bottom -- bottom


TODO: define read and write judgements for LLBC similarly to the way it is defined for BC.
TODO: evaluation of operands and rvalues in LLBC (it's very similar to what BC does)
TODO: evaluation of assignment